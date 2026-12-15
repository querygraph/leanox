#!/bin/sh
# Update the two reference checkouts without switching branches or
# disturbing local work. One unavailable repository must not block the other.
set -u
export GIT_TERMINAL_PROMPT=0

update_reference() (
    name=$1
    cd "$HOME/src/lean/$name" || exit 1
    [ "$(git rev-parse --show-toplevel)" = "$(pwd -P)" ] || exit 1
    branch=$(git symbolic-ref --quiet --short HEAD) || branch=detached
    changes=$(git status --porcelain) || exit 1
    if [ "$branch" != main ] || [ -n "$changes" ]; then
        echo "$name skipped (requires a clean main branch)"
        exit 0
    fi
    for state in MERGE_HEAD CHERRY_PICK_HEAD REVERT_HEAD rebase-apply rebase-merge sequencer BISECT_LOG; do
        marker=$(git rev-parse --git-path "$state") || exit 1
        if [ -e "$marker" ]; then
            echo "$name skipped ($state present)"
            exit 0
        fi
    done
    before=$(git rev-parse --short HEAD) || exit 1
    git -c http.lowSpeedLimit=1 -c http.lowSpeedTime=60 pull --quiet \
        --no-rebase --ff-only --no-autostash --no-recurse-submodules origin main || exit 1
    after=$(git rev-parse --short HEAD) || exit 1
    echo "$name $before -> $after"
)

date '+%Y-%m-%d %H:%M:%S %Z'
result=0
for name in slean gruszka; do
    if ! update_reference "$name"; then
        echo "$name update failed" >&2
        result=1
    fi
done
exit "$result"
