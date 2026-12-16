#!/bin/sh
set -eu
checker=$1
tmp=$2
lib=$3
mkdir -p "$tmp/imports"
cat > "$tmp/imports/Parents.lean" <<'EOF'
module
prelude
public import Init.Meta
public structure Origin (α : Type) where
  x : α
  y : α := x
public structure LeftPart (α : Type) extends Origin α where
  left : Nat := 3
public structure RightPart (α : Type) extends Origin α where
  right : Nat := 4
public structure BothParts (α : Type) extends LeftPart α, RightPart α where
  tag : Nat
  total : Nat := left + right + tag
EOF
cat > "$tmp/src/Inherited.lean" <<'EOF'
module
prelude
public import Parents
@[expose] public def point : BothParts Nat := { x := 5, tag := 8 }
@[expose] public def moved : BothParts Nat := { point with x := 7 }
@[expose] public def givenParent : BothParts Nat := { toLeftPart := { x := 9 }, tag := 2 }
public theorem fieldsOK : point.toLeftPart.toOrigin.y = 5 := rfl
public theorem movedOK : moved.toLeftPart.toOrigin.x = 7 := rfl
public theorem preserved : moved.toLeftPart.toOrigin.y = 5 := rfl
public theorem totalOK : point.total = 15 := rfl
public theorem otherOK : moved.right = 4 := rfl
public theorem explicitOK : givenParent.toLeftPart.left = 3 := rfl
EOF
lean -R "$tmp/imports" -o "$tmp/Parents.olean" "$tmp/imports/Parents.lean"
LEAN_PATH="$tmp" lean -R "$tmp/src" -o "$tmp/Inherited.olean" "$tmp/src/Inherited.lean"
"$checker" build -j 4 --oracle -R "$tmp/src" -I "$tmp" -I "$lib" -o "$tmp/nested" "$tmp/src/Inherited.lean"
lean --run Stock.lean "$tmp/nested/Inherited.olean" "$tmp/Inherited.olean" --all --bodies point
cat > "$tmp/src/Conflict.lean" <<'EOF'
module
prelude
public import Parents
public def clash : BothParts Nat := { toLeftPart := { x := 9 }, x := 3, tag := 2 }
EOF
if "$checker" build -R "$tmp/src" -I "$tmp" -I "$lib" -o "$tmp/nested" "$tmp/src/Conflict.lean" >"$tmp/clash" 2>&1; then
  echo "accepted conflicting inherited fields" >&2
  exit 1
fi
grep 'field x conflicts' "$tmp/clash"
