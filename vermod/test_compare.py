import unittest

from compare import cases, compare


class CompareTest(unittest.TestCase):
    def test_calls(self):
        data, expected = cases(['["f",["0"],false]', '["g",[],["none"]]'])
        self.assertEqual(data, '["f",["0"]]\n["g",[]]\n')
        compare(expected, ['false', '[ "none" ]'])
        for lines in [[], ['false'], ['false', '["none"]', 'null'],
                      ['0', '["none"]'], ['["none"]', 'false']]:
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                compare(expected, lines)

    def test_bad_cases(self):
        for rows in [[], ['{}'], ['["f",1,true]']]:
            with self.assertRaises(ValueError):
                cases(rows)


if __name__ == '__main__':
    unittest.main()
