import Std
theorem JoinR7 (f : Nat → Prop)
    (p0 : (f 45 → f 109 → False))
    (p1 : (f 15 → f 16 → f 48 → False))
    (p2 : (f 14 → f 16 → f 48 → False))
    (p3 : (f 16 → f 32 → f 48 → False))
    (p4 : (f 20 → f 24 → f 56 → False))
    (p5 : (f 26 → f 27 → f 28 → f 60 → False))
    (p6 : (f 20 → f 27 → f 28 → f 60 → False))
    (p7 : (f 23 → f 27 → f 31 → f 63 → False))
    (p8 : (f 2 → f 34 → f 38 → f 42 → False))
    (p9 : (f 38 → f 40 → f 48 → False))
    (p10 : (f 41 → f 42 → f 43 → f 57 → False))
    (p11 : (¬f 11 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False))
    (p12 : (f 38 → f 42 → f 46 → f 48 → False))
    (p13 : (f 38 → f 46 → f 48 → f 62 → False))
    (p14 : (f 43 → f 47 → f 48 → f 63 → False))
    (p15 : (f 51 → f 52 → f 56 → f 60 → False))
    (p16 : (f 20 → f 51 → f 52 → f 60 → False))
    (p17 : (f 50 → f 52 → f 56 → f 60 → False))
    (p18 : (f 20 → f 50 → f 52 → f 60 → False))
    (p19 : (f 38 → f 50 → f 54 → f 56 → False))
    (p20 : (f 22 → f 38 → f 54 → f 56 → False))
    (p21 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False))
    (p22 : (f 25 → f 41 → f 57 → False))
    (p23 : (f 26 → f 42 → f 58 → f 60 → False))
    (p24 : (f 27 → f 59 → f 60 → f 63 → False))
    (p25 : (f 27 → f 43 → f 59 → f 60 → False))
    (p26 : (f 155 → f 188 → False))
    (p27 : (f 170 → f 188 → False))
    (p28 : (f 171 → f 188 → False))
    (p29 : (f 176 → f 188 → False))
    (p30 : (f 176 → f 191 → False))
    (p31 : (f 188 → f 191 → False))
    (p32 : (f 48 → f 60 → f 63 → f 64 → False))
    (p33 : (f 48 → f 60 → f 62 → f 64 → False))
    (p34 : (f 48 → f 56 → f 60 → f 64 → False))
    (p35 : (f 67 → f 75 → f 83 → False))
    (p36 : (f 70 → f 104 → False))
    (p37 : (f 67 → f 75 → f 76 → f 79 → False))
    (p38 : (f 67 → f 75 → f 76 → f 107 → False))
    (p39 : (f 11 → f 67 → f 75 → f 76 → False))
    (p40 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → False))
    (p41 : (f 82 → f 84 → f 86 → f 90 → False))
    (p42 : (f 86 → f 94 → f 96 → f 126 → False))
    (p43 : (f 103 → f 104 → f 120 → False))
    (p44 : (f 96 → f 126 → f 127 → f 128 → False))
    (p45 : (¬f 22 → ¬f 36 → ¬f 86 → ¬f 100 → False))
    (p46 : (¬f 23 → ¬f 36 → ¬f 87 → ¬f 100 → False))
    (p47 : (¬f 26 → ¬f 36 → ¬f 90 → ¬f 100 → False))
    (p48 : (¬f 36 → ¬f 38 → ¬f 100 → ¬f 102 → False))
    (p49 : (¬f 36 → ¬f 39 → ¬f 100 → ¬f 103 → False))
    (p50 : (¬f 36 → ¬f 42 → ¬f 100 → ¬f 106 → False))
    (p51 : (¬f 36 → ¬f 56 → ¬f 100 → ¬f 120 → False))
    (p52 : (¬f 36 → ¬f 62 → ¬f 100 → ¬f 126 → False))
    (p53 : (f 887 → ¬f 897 → False))
    (p54 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → f 106 → False))
    (p55 : (¬f 56 → f 96 → f 103 → ¬f 116 → f 120 → f 127 → False))
    (p56 : (¬f 62 → ¬f 94 → f 106 → ¬f 118 → ¬f 125 → f 126 → ¬f 128 → False))
    (p57 : (¬f 40 → f 43 → ¬f 44 → ¬f 46 → f 48 → f 62 → f 63 → ¬f 112 → ¬f 176 → False))
    (p58 : (¬f 11 → f 26 → f 27 → ¬f 28 → f 29 → ¬f 59 → f 63 → ¬f 91 → ¬f 155 → False))
    (p59 : (f 897 → ¬f 949 → False))
    (p60 : (¬f 12 → ¬f 44 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 124 → False))
    (p61 : (¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → f 897 → False))
    (p62 : (¬f 25 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → f 67 → f 75 → f 76 → ¬f 155 → False))
    (p63 : (f 22 → f 38 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False))
    (p64 : (f 20 → f 38 → ¬f 52 → f 56 → f 62 → ¬f 64 → ¬f 120 → ¬f 184 → False))
    (p65 : (¬f 50 → f 55 → f 56 → ¬f 57 → f 63 → f 897 → False))
    (p66 : (¬f 50 → ¬f 51 → f 61 → f 62 → f 63 → f 897 → False))
    (p67 : (f 42 → f 43 → ¬f 46 → f 48 → f 63 → ¬f 64 → ¬f 112 → ¬f 176 → False))
    (p68 : (f 2 → ¬f 10 → f 38 → f 42 → ¬f 44 → f 60 → f 62 → ¬f 106 → ¬f 170 → False))
    (p69 : (f 31 → f 95 → f 96 → False))
    (p70 : (¬f 73 → ¬f 78 → f 87 → f 95 → f 96 → ¬f 109 → False))
    (p71 : (¬f 73 → ¬f 78 → ¬f 79 → f 125 → f 126 → f 127 → False))
    (p72 : (¬f 24 → ¬f 39 → ¬f 40 → ¬f 52 → f 56 → ¬f 64 → ¬f 71 → ¬f 99 → f 103 → ¬f 104 → f 107 → ¬f 120 → f 127 → ¬f 184 → False))
    (p73 : (f 23 → f 27 → f 43 → ¬f 47 → f 63 → ¬f 64 → f 119 → ¬f 127 → ¬f 191 → False))
    (p74 : (¬f 66 → f 74 → f 94 → f 96 → ¬f 106 → f 126 → False))
    (p75 : (f 67 → ¬f 75 → f 84 → f 87 → ¬f 99 → False))
    (p76 : (f 22 → ¬f 34 → f 38 → ¬f 46 → ¬f 52 → f 56 → ¬f 64 → ¬f 102 → ¬f 120 → False))
    (p77 : (f 76 → f 78 → f 86 → f 106 → f 126 → False))
    (p78 : (¬f 14 → ¬f 15 → ¬f 29 → ¬f 36 → ¬f 45 → ¬f 100 → False))
    (p79 : (f 67 → ¬f 68 → ¬f 80 → f 86 → f 96 → f 102 → f 103 → False))
    (p80 : (¬f 12 → ¬f 44 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 112 → ¬f 124 → False))
    (p81 : (¬f 39 → f 67 → f 103 → f 107 → f 120 → f 127 → False))
    (p82 : (f 22 → f 48 → ¬f 52 → f 56 → f 62 → ¬f 120 → ¬f 184 → False))
    (p83 : (¬f 10 → ¬f 16 → ¬f 34 → f 38 → ¬f 41 → f 42 → ¬f 44 → f 48 → ¬f 64 → ¬f 106 → ¬f 112 → False))
    (p84 : (¬f 32 → f 76 → f 84 → ¬f 94 → f 96 → f 127 → False))
    (p85 : (f 76 → ¬f 83 → f 84 → f 86 → f 90 → ¬f 116 → False))
    (p86 : (f 23 → f 48 → ¬f 54 → f 56 → f 63 → ¬f 120 → ¬f 184 → False))
    (p87 : (f 23 → f 38 → f 53 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False))
    (p88 : (¬f 10 → ¬f 34 → f 42 → ¬f 47 → f 48 → f 60 → f 62 → ¬f 106 → ¬f 112 → False))
    (p89 : (f 52 → f 116 → False))
    (p90 : (f 20 → f 52 → f 60 → ¬f 100 → ¬f 120 → False))
    (p91 : (¬f 24 → ¬f 40 → ¬f 52 → f 56 → f 60 → ¬f 64 → f 118 → ¬f 120 → ¬f 184 → False))
    (p92 : (¬f 16 → f 22 → ¬f 34 → f 38 → f 42 → ¬f 44 → f 48 → f 56 → ¬f 64 → ¬f 102 → ¬f 112 → False))
    (p93 : (¬f 71 → ¬f 73 → ¬f 78 → ¬f 80 → f 82 → f 84 → ¬f 88 → f 90 → ¬f 102 → ¬f 104 → False))
    (p94 : (f 10 → f 74 → f 76 → False))
    (p95 : (f 67 → ¬f 70 → f 76 → f 96 → f 103 → f 120 → False))
    (p96 : (¬f 36 → f 48 → ¬f 52 → ¬f 87 → ¬f 100 → ¬f 120 → ¬f 127 → ¬f 184 → False))
    (p97 : (f 48 → f 60 → f 64 → f 76 → f 84 → ¬f 94 → f 96 → False))
    (p98 : (¬f 2 → ¬f 36 → ¬f 100 → False))
    (p99 : (f 26 → ¬f 44 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 124 → ¬f 188 → False))
    (p100 : (¬f 12 → ¬f 43 → ¬f 107 → False))
    (p101 : (¬f 12 → f 26 → ¬f 43 → ¬f 120 → False))
    (p102 : (¬f 23 → f 176 → False))
    (p103 : (¬f 20 → ¬f 73 → f 86 → f 90 → ¬f 92 → ¬f 116 → False))
    (p104 : (f 27 → f 43 → ¬f 47 → f 56 → f 63 → ¬f 64 → ¬f 127 → f 176 → False))
    (p105 : (f 84 → f 96 → f 120 → f 126 → False))
    (p106 : (f 48 → ¬f 52 → f 56 → f 63 → ¬f 120 → f 176 → False))
    (p107 : (f 24 → ¬f 36 → f 56 → ¬f 100 → f 126 → f 127 → False))
    (p108 : (¬f 16 → ¬f 36 → f 43 → ¬f 44 → f 48 → ¬f 64 → ¬f 91 → ¬f 100 → ¬f 112 → ¬f 120 → ¬f 127 → False))
    (p109 : (¬f 12 → ¬f 40 → f 43 → ¬f 44 → f 63 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → f 126 → ¬f 176 → False))
    (p110 : (¬f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 64 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → ¬f 80 → f 84 → ¬f 92 → f 96 → ¬f 99 → f 103 → f 120 → f 127 → False))
    (p111 : (¬f 36 → f 48 → ¬f 52 → f 62 → f 67 → f 84 → ¬f 100 → f 103 → ¬f 120 → ¬f 126 → f 176 → False))
    (p112 : (f 48 → f 84 → f 96 → ¬f 100 → f 116 → f 127 → False))
    (p113 : (¬f 20 → f 67 → f 76 → f 87 → f 96 → ¬f 116 → False))
    (p114 : (¬f 24 → ¬f 28 → ¬f 40 → ¬f 44 → ¬f 52 → f 56 → ¬f 59 → f 60 → ¬f 64 → f 118 → ¬f 120 → ¬f 124 → False))
    (p115 : (¬f 20 → f 76 → ¬f 83 → f 86 → f 90 → False))
    (p116 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 64 → ¬f 106 → ¬f 124 → False))
    (p117 : (¬f 24 → ¬f 28 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 55 → f 56 → ¬f 59 → ¬f 64 → ¬f 120 → ¬f 124 → False))
    (p118 : (¬f 12 → ¬f 63 → ¬f 127 → False))
    (p119 : (¬f 20 → f 76 → ¬f 82 → f 96 → ¬f 116 → False))
    (p120 : (¬f 20 → ¬f 68 → ¬f 83 → ¬f 88 → ¬f 92 → ¬f 116 → False))
    (p121 : (f 27 → f 42 → f 48 → ¬f 52 → f 62 → ¬f 124 → ¬f 188 → False))
    (p122 : (¬f 12 → ¬f 66 → f 70 → ¬f 75 → f 76 → ¬f 90 → ¬f 92 → False))
    (p123 : (f 20 → f 27 → f 43 → f 48 → ¬f 52 → ¬f 64 → ¬f 124 → ¬f 188 → False))
    (p124 : (¬f 12 → f 67 → f 76 → f 78 → f 83 → ¬f 88 → ¬f 92 → ¬f 104 → False))
    (p125 : (¬f 12 → ¬f 20 → ¬f 66 → f 76 → ¬f 88 → f 94 → f 96 → ¬f 116 → False))
    (p126 : (¬f 36 → ¬f 100 → f 184 → False))
    (p127 : (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 64 → ¬f 127 → ¬f 191 → f 949 → False))
    (p128 : (f 12 → False))
    (p129 : (¬f 67 → False))
    (p130 : (f 73 → False))
    (p131 : (f 66 → False))
    (p132 : (f 20 → f 32 → ¬f 70 → f 84 → f 86 → f 90 → ¬f 94 → f 96 → ¬f 118 → False))
    (p133 : (f 112 → False))
    (p134 : (f 32 → ¬f 43 → ¬f 52 → False))
    (p135 : (¬f 36 → ¬f 100 → ¬f 887 → False))
    (p136 : (f 23 → f 27 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 92 → ¬f 100 → ¬f 106 → ¬f 116 → ¬f 120 → False))
    (p137 : (f 124 → False))
    (p138 : (¬f 60 → False))
    (p139 : (¬f 76 → False))
    (p140 : (f 44 → False))
    (p141 : (f 68 → False))
    (p142 : (¬f 96 → False))
    (p143 : (f 80 → False))
    (p144 : (¬f 48 → False))
    (p145 : (f 20 → f 27 → ¬f 36 → ¬f 52 → f 62 → ¬f 100 → ¬f 188 → False))
    (p146 : (f 39 → False))
    (p147 : (f 20 → ¬f 23 → f 52 → f 63 → False))
    (p148 : (f 20 → f 23 → f 27 → ¬f 50 → f 55 → f 62 → ¬f 99 → f 103 → f 120 → ¬f 127 → f 897 → False))
    (p149 : (f 20 → f 23 → f 27 → ¬f 36 → f 62 → ¬f 100 → ¬f 126 → ¬f 127 → ¬f 188 → False))
    (p150 : (¬f 36 → ¬f 43 → ¬f 90 → f 127 → False))
    (p151 : (¬f 84 → False))
    (p152 : (f 92 → False))
    (p153 : (f 88 → False))
    (p154 : (¬f 79 → ¬f 99 → f 103 → ¬f 104 → ¬f 107 → ¬f 119 → ¬f 127 → False))
    (p155 : (f 102 → False))
    (p156 : (¬f 103 → False))
    (p157 : (f 71 → False))
    (p158 : (f 91 → False))
    (p159 : (f 36 → False))
    (p160 : (f 100 → False))
    (p161 : (¬f 38 → False))
    (p162 : (¬f 27 → False))
    (p163 : (f 99 → False))
    : (f 23 → f 27 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 92 → ¬f 100 → ¬f 106 → ¬f 116 → ¬f 120 → False) ∧ (f 20 → ¬f 28 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 78 → ¬f 79 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) ∧ (f 43 → ¬f 47 → ¬f 52 → f 62 → f 63 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → f 176 → False) ∧ (f 20 → f 23 → f 27 → ¬f 36 → f 62 → ¬f 100 → ¬f 126 → ¬f 127 → ¬f 188 → False) ∧ (¬f 10 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 64 → ¬f 106 → False) ∧ (¬f 11 → ¬f 14 → ¬f 15 → f 26 → ¬f 28 → ¬f 59 → f 63 → f 109 → f 188 → False) ∧ (f 20 → f 23 → ¬f 50 → f 55 → f 62 → ¬f 99 → f 103 → f 120 → ¬f 127 → False) ∧ (¬f 24 → ¬f 52 → f 56 → ¬f 64 → ¬f 104 → f 107 → ¬f 120 → f 127 → False) ∧ (f 27 → f 43 → ¬f 47 → f 56 → f 63 → ¬f 64 → ¬f 127 → f 176 → False) ∧ (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 64 → ¬f 127 → f 188 → False) ∧ (f 20 → ¬f 36 → ¬f 52 → f 62 → ¬f 64 → ¬f 100 → ¬f 120 → False) ∧ (¬f 10 → ¬f 16 → ¬f 34 → ¬f 41 → f 42 → ¬f 64 → ¬f 106 → False) ∧ (f 20 → f 27 → ¬f 36 → ¬f 52 → f 62 → ¬f 100 → ¬f 188 → False) ∧ (¬f 103 → False) ∧ (f 22 → ¬f 34 → ¬f 46 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → False) ∧ (f 32 → f 86 → f 90 → ¬f 94 → f 104 → ¬f 116 → ¬f 118 → False) ∧ (¬f 24 → ¬f 52 → f 56 → ¬f 64 → f 118 → ¬f 120 → False) ∧ (¬f 10 → ¬f 34 → f 42 → ¬f 47 → f 62 → ¬f 106 → False) ∧ (f 43 → f 63 → ¬f 94 → ¬f 95 → f 126 → ¬f 176 → False) ∧ (f 48 → ¬f 52 → f 56 → f 63 → ¬f 120 → f 176 → False) ∧ (f 42 → f 43 → ¬f 46 → f 63 → ¬f 64 → ¬f 176 → False) ∧ (f 43 → ¬f 46 → f 62 → ¬f 64 → f 120 → f 188 → False) ∧ (¬f 16 → f 22 → ¬f 34 → f 42 → f 56 → ¬f 64 → False) ∧ (f 42 → f 43 → ¬f 46 → f 63 → ¬f 64 → f 188 → False) ∧ (f 41 → f 42 → f 43 → ¬f 50 → ¬f 51 → ¬f 53 → False) ∧ (¬f 16 → f 43 → ¬f 64 → ¬f 120 → ¬f 127 → False) ∧ (f 26 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 188 → False) ∧ (f 22 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → False) ∧ (f 20 → f 43 → ¬f 52 → ¬f 64 → ¬f 188 → False) ∧ (¬f 10 → f 42 → f 62 → ¬f 106 → f 188 → False) ∧ (f 43 → ¬f 46 → f 62 → f 63 → ¬f 176 → False) ∧ (f 23 → ¬f 54 → f 56 → f 63 → ¬f 120 → False) ∧ (f 23 → f 53 → f 56 → ¬f 64 → ¬f 120 → False) ∧ (¬f 50 → ¬f 51 → f 61 → f 62 → f 63 → False) ∧ (¬f 52 → ¬f 87 → ¬f 120 → ¬f 127 → False) ∧ (¬f 56 → ¬f 116 → f 120 → f 127 → False) ∧ (¬f 36 → ¬f 43 → ¬f 90 → f 127 → False) ∧ (¬f 78 → f 87 → f 95 → ¬f 109 → False) ∧ (¬f 78 → f 82 → f 90 → ¬f 104 → False) ∧ (¬f 83 → f 86 → f 90 → ¬f 116 → False) ∧ (f 74 → f 94 → ¬f 106 → f 126 → False) ∧ (f 42 → ¬f 52 → f 62 → ¬f 188 → False) ∧ (¬f 20 → ¬f 83 → f 86 → f 90 → False) ∧ (f 78 → f 86 → f 106 → f 126 → False) ∧ (f 24 → f 56 → f 126 → f 127 → False) ∧ (f 20 → ¬f 23 → f 52 → f 63 → False) ∧ (¬f 20 → ¬f 83 → ¬f 116 → False) ∧ (¬f 20 → ¬f 82 → ¬f 116 → False) ∧ (f 107 → f 120 → f 127 → False) ∧ (¬f 32 → ¬f 94 → f 127 → False) ∧ (f 26 → ¬f 43 → ¬f 120 → False) ∧ (¬f 20 → f 87 → ¬f 116 → False) ∧ (¬f 20 → f 94 → ¬f 116 → False) ∧ (¬f 64 → f 120 → f 127 → False) ∧ (f 32 → ¬f 43 → ¬f 52 → False) ∧ (f 20 → f 52 → ¬f 120 → False) ∧ (f 70 → ¬f 75 → ¬f 90 → False) ∧ (f 78 → f 83 → ¬f 104 → False) ∧ (f 86 → f 94 → f 126 → False) ∧ (f 82 → f 86 → f 90 → False) ∧ (f 20 → f 51 → f 52 → False) ∧ (f 20 → f 50 → f 52 → False) ∧ (f 23 → f 31 → f 63 → False) ∧ (f 26 → f 42 → f 58 → False) ∧ (f 43 → f 47 → f 63 → False) ∧ (f 50 → f 52 → f 56 → False) ∧ (f 44 → False) ∧ (f 51 → f 52 → f 56 → False) ∧ (f 22 → f 54 → f 56 → False) ∧ (¬f 56 → ¬f 120 → False) ∧ (¬f 42 → ¬f 106 → False) ∧ (¬f 63 → ¬f 127 → False) ∧ (¬f 62 → ¬f 126 → False) ∧ (¬f 74 → ¬f 106 → False) ∧ (¬f 75 → ¬f 107 → False) ∧ (¬f 43 → ¬f 107 → False) ∧ (¬f 74 → ¬f 75 → False) ∧ (¬f 22 → ¬f 86 → False) ∧ (¬f 23 → ¬f 87 → False) ∧ (¬f 26 → ¬f 90 → False) ∧ (f 104 → f 120 → False) ∧ (¬f 75 → f 106 → False) ∧ (¬f 70 → f 120 → False) ∧ (f 116 → f 127 → False) ∧ (f 120 → f 126 → False) ∧ (f 52 → f 116 → False) ∧ (f 75 → f 107 → False) ∧ (¬f 75 → f 87 → False) ∧ (f 64 → ¬f 94 → False) ∧ (f 20 → f 28 → False) ∧ (f 26 → f 28 → False) ∧ (f 59 → f 63 → False) ∧ (f 46 → f 62 → False) ∧ (f 34 → f 42 → False) ∧ (f 63 → f 64 → False) ∧ (f 62 → f 64 → False) ∧ (f 75 → f 83 → False) ∧ (f 75 → f 79 → False) ∧ (f 11 → f 75 → False) ∧ (f 56 → f 64 → False) ∧ (f 42 → f 46 → False) ∧ (f 16 → f 32 → False) ∧ (f 43 → f 59 → False) ∧ (f 14 → f 16 → False) ∧ (f 15 → f 16 → False) ∧ (f 10 → f 74 → False) ∧ (¬f 76 → False) ∧ (¬f 48 → False) ∧ (f 100 → False) ∧ (¬f 27 → False) ∧ (f 92 → False) ∧ (f 36 → False) ∧ (f 99 → False) := by
  have p164 := fun a b c d e u5 g h i => p45 a b (fun z => p79 c d e z u5 h i) g
  have p165 := fun a b c d e u5 g h i => p48 b c h (fun z => p164 a b d e u5 g h z i)
  have p166 := fun a b c d e u5 g h i j k l m n => p165 (fun z => p82 z c d e u5 m n) a b g h i j k l
  have p167 := fun a b c d e u5 g h i j k l m n o => p166 b (fun z => p64 a z d e u5 g n o) c d e u5 h i j k l m n o
  have p168 := fun a b c d e u5 g h i j k l m n => p167 a b c d e u5 g h i j k l m n (fun z => p126 b l z)
  have p169 := fun a b c d e u5 g h i j k l m n => p49 b c m (fun z => p168 a b d e u5 g h i j k l m z n)
  have p170 := fun a b c d e u5 g h i j k l m => p51 b (fun z => p169 a b c d e z u5 g h i j k l m) l m
  have p171 := fun a b c d e u5 g h i j k l => p170 a b c d e u5 g h i (fun z => p143 z) j k l
  have p172 := fun a b c d e u5 g h i j k => p171 a b c d e u5 g h (fun z => p141 z) i j k
  have p173 := fun a b c d e u5 g h i j => p142 (fun z => p172 a b c d e u5 g h z i j)
  have p174 := fun a b c d e u5 g h i => p129 (fun z => p173 a b c d e u5 g z h i)
  have p175 := fun a b c d e u5 g h => p144 (fun z => p174 a b c z d e u5 g h)
  have p176 := fun a b c d e u5 g => p175 a b (fun z => p146 z) c d e u5 g
  have p177 := fun a b => p126 (fun z => p159 z) a b
  have p178 := fun a => p177 (fun z => p160 z) a
  have p179 := fun a b => p135 (fun z => p159 z) a b
  have p180 := fun a => p179 (fun z => p160 z) a
  have p181 := fun a b => p98 a (fun z => p159 z) b
  have p182 := fun a => p181 a (fun z => p160 z)
  have p183 := fun a b => p144 (fun z => p9 a b z)
  have p184 := fun a => p161 (fun z => p183 z a)
  have p185 := fun a => p180 (fun z => p53 z a)
  have p186 := fun a => p185 (fun z => p59 z a)
  have p187 := fun a b c d e u5 => p40 a b c d e u5 (fun z => p152 z)
  have p188 := fun a b c d e => p187 a (fun z => p141 z) b c d e
  have p189 := fun a b c d => p139 (fun z => p188 a b c z d)
  have p190 := fun a b c => p189 a b c (fun z => p143 z)
  have p191 := fun a b => p190 (fun z => p128 z) a b
  have p192 := fun a b c d e u5 g => p11 a b c (fun z => p140 z) d e u5 g
  have p193 := fun a b c => p151 (fun z => p41 a z b c)
  have p194 := fun a b c => p45 a (fun z => p159 z) b c
  have p195 := fun a b => p194 a b (fun z => p160 z)
  have p196 := fun a b c => p46 a (fun z => p159 z) b c
  have p197 := fun a b => p196 a b (fun z => p160 z)
  have p198 := fun a b c => p47 a b c (fun z => p160 z)
  have p199 := fun a b => p198 a (fun z => p159 z) b
  have p200 := fun a b c => p51 (fun z => p159 z) a b c
  have p201 := fun a b => p200 a (fun z => p160 z) b
  have p202 := fun a b c => p50 a b (fun z => p160 z) c
  have p203 := fun a b => p202 (fun z => p159 z) a b
  have p204 := fun a b => p118 (fun z => p128 z) a b
  have p205 := fun a b c => p138 (fun z => p16 a b c z)
  have p206 := fun a b c => p138 (fun z => p18 a b c z)
  have p207 := fun a b c => p162 (fun z => p6 a z b c)
  have p208 := fun a b => p138 (fun z => p207 a b z)
  have p209 := fun a b c => p138 (fun z => p5 a b c z)
  have p210 := fun a b => p162 (fun z => p209 a z b)
  have p211 := fun a b c => p162 (fun z => p24 z a b c)
  have p212 := fun a b => p138 (fun z => p211 a z b)
  have p213 := fun a b c => p161 (fun z => p13 z a b c)
  have p214 := fun a b => p144 (fun z => p213 a z b)
  have p215 := fun a b c => p52 a b (fun z => p160 z) c
  have p216 := fun a b => p215 (fun z => p159 z) a b
  have p217 := fun a b c d e u5 g => p21 a (fun z => p184 z) b c d e u5 g
  have p218 := fun a b c d e u5 => p217 a b c d e u5 (fun z => p178 z)
  have p219 := fun a b c => p162 (fun z => p7 a z b c)
  have p220 := fun a b c => p182 (fun z => p8 z a b c)
  have p221 := fun a b => p161 (fun z => p220 a z b)
  have p222 := fun a b => p156 (fun z => p43 z a b)
  have p223 := fun a b c => p138 (fun z => p32 a z b c)
  have p224 := fun a b => p144 (fun z => p223 z a b)
  have p225 := fun a b c => p144 (fun z => p33 z a b c)
  have p226 := fun a b => p138 (fun z => p225 z a b)
  have p227 := fun a b c => p138 (fun z => p23 a b c z)
  have p228 := fun a b => p129 (fun z => p35 z a b)
  have p229 := fun a b c => p129 (fun z => p37 z a b c)
  have p230 := fun a b => p139 (fun z => p229 a z b)
  have p231 := fun a b c => p139 (fun z => p38 a b z c)
  have p232 := fun a b => p129 (fun z => p231 z a b)
  have p233 := fun a b c => p129 (fun z => p39 a z b c)
  have p234 := fun a b => p139 (fun z => p233 a b z)
  have p235 := fun a b c => p144 (fun z => p34 z a b c)
  have p236 := fun a b => p138 (fun z => p235 a z b)
  have p237 := fun a b c => p161 (fun z => p12 z a b c)
  have p238 := fun a b => p144 (fun z => p237 a b z)
  have p239 := fun a b c => p144 (fun z => p14 a b z c)
  have p240 := fun a b => p144 (fun z => p3 a b z)
  have p241 := fun a b c d e => p120 a (fun z => p141 z) b c d e
  have p242 := fun a b c d => p241 a b c (fun z => p152 z) d
  have p243 := fun a b c => p242 a b (fun z => p153 z) c
  have p244 := fun a b c => p162 (fun z => p25 z a b c)
  have p245 := fun a b => p138 (fun z => p244 a b z)
  have p246 := fun a b c => p138 (fun z => p17 a b c z)
  have p247 := fun a b c => p161 (fun z => p19 z a b c)
  have p248 := fun a b c => p138 (fun z => p15 a b c z)
  have p249 := fun a b => p144 (fun z => p2 a b z)
  have p250 := fun a b => p144 (fun z => p1 a b z)
  have p251 := fun a b c => p142 (fun z => p42 a b z c)
  have p252 := fun a b c => p142 (fun z => p44 z a b c)
  have p253 := fun a b c => p161 (fun z => p20 a z b c)
  have p254 := fun a b c d e u5 g h i j => p116 a b c (fun z => p140 z) d e u5 g h i j
  have p255 := fun a b c d e u5 g h i => p254 a b c d e u5 g h i (fun z => p137 z)
  have p256 := fun a b c d e => p70 (fun z => p130 z) a b c d e
  have p257 := fun a b c d => p142 (fun z => p256 a b c z d)
  have p258 := fun a b c d e => p156 (fun z => p55 a b z c d e)
  have p259 := fun a b c d => p142 (fun z => p258 a z b c d)
  have p260 := fun a b c d e => p71 (fun z => p130 z) a b c d e
  have p261 := fun a b c d e u5 g h => p144 (fun z => p57 a b c d z e u5 g h)
  have p262 := fun a b c d e u5 g => p261 (fun z => p184 z) a b c d e u5 g
  have p263 := fun a b c d e u5 => p262 a (fun z => p140 z) b c d e u5
  have p264 := fun a b c d e => p263 a b c d (fun z => p133 z) e
  have p265 := fun a b c d => p139 (fun z => p115 a z b c d)
  have p266 := fun a b c d e u5 => p144 (fun z => p86 a z b c d e u5)
  have p267 := fun a b c d e => p266 a b c d e (fun z => p178 z)
  have p268 := fun a b => p142 (fun z => p69 a b z)
  have p269 := fun a b c d e u5 g h => p162 (fun z => p58 a b z c d e u5 g h)
  have p270 := fun a b c d e u5 g => p269 a b c d e u5 (fun z => p158 z) g
  have p271 := fun a b c d e u5 => p54 a b c d (fun z => p143 z) e u5
  have p272 := fun a b c d e => p271 a b c d (fun z => p152 z) e
  have p273 := fun a b c d => p272 a (fun z => p141 z) b c d
  have p274 := fun a b c => p273 (fun z => p128 z) a b c
  have p275 := fun a b => p139 (fun z => p274 a z b)
  have p276 := fun a b c d e u5 => p161 (fun z => p63 a z b c d e u5)
  have p277 := fun a b c d e => p276 a b c d e (fun z => p178 z)
  have p278 := fun a b c d => p139 (fun z => p77 z a b c d)
  have p279 := fun a b c d => p129 (fun z => p75 z a b c d)
  have p280 := fun a b c => p279 a b c (fun z => p163 z)
  have p281 := fun a b => p151 (fun z => p280 a z b)
  have p282 := fun a b c d => p185 (fun z => p61 a b c d z)
  have p283 := fun a b c d e u5 => p87 a b c d e u5 (fun z => p178 z)
  have p284 := fun a b c d e => p161 (fun z => p283 a z b c d e)
  have p285 := fun a b c d e u5 g => p144 (fun z => p123 a b c z d e u5 g)
  have p286 := fun a b c d e u5 => p285 a b c d e (fun z => p137 z) u5
  have p287 := fun a b c d e => p162 (fun z => p286 a z b c d e)
  have p288 := fun a b c d => p139 (fun z => p119 a z b c d)
  have p289 := fun a b c => p142 (fun z => p288 a b z c)
  have p290 := fun a b c d e u5 g h => p138 (fun z => p88 a b c d e z u5 g h)
  have p291 := fun a b c d e u5 g => p144 (fun z => p290 a b c d z e u5 g)
  have p292 := fun a b c d e u5 => p291 a b c d e u5 (fun z => p133 z)
  have p293 := fun a b c d e u5 g h => p129 (fun z => p62 a b c d e z u5 g h)
  have p294 := fun a b c d e u5 g => p139 (fun z => p293 a b c d e u5 z g)
  have p295 := fun a b c d e u5 => p162 (fun z => p294 a z b c d e u5)
  have p296 := fun a b c d e u5 g h i j => p117 a b c (fun z => p140 z) d e u5 g h i j
  have p297 := fun a b c d e u5 g h i => p296 a b c d e u5 g h i (fun z => p137 z)
  have p298 := fun a b c d e u5 g h => p297 a b (fun z => p184 z) c d e u5 g h
  have p299 := fun a b c d e u5 g h => p76 a b c d e u5 g (fun z => p155 z) h
  have p300 := fun a b c d e u5 g => p161 (fun z => p299 a b z c d e u5 g)
  have p301 := fun a b c d e u5 g h i j => p139 (fun z => p60 a b c d z e u5 g h i j)
  have p302 := fun a b c d e u5 g h i => p301 a b c d e u5 (fun z => p160 z) g h i
  have p303 := fun a b c d e u5 g h => p302 a b c d (fun z => p143 z) e u5 g h
  have p304 := fun a b c d e u5 g => p303 a b c d (fun z => p152 z) e u5 g
  have p305 := fun a b c d e u5 => p304 a b c d e u5 (fun z => p137 z)
  have p306 := fun a b c d e => p305 a (fun z => p140 z) b c d e
  have p307 := fun a b c d => p306 (fun z => p128 z) a b c d
  have p308 := fun a b c => p307 a b c (fun z => p133 z)
  have p309 := fun a b => p308 (fun z => p141 z) a b
  have p310 := fun a b c d e u5 => p99 a (fun z => p140 z) b c d e u5
  have p311 := fun a b c d e => p310 a b c d (fun z => p137 z) e
  have p312 := fun a b c d e u5 g => p67 a b c d e u5 (fun z => p133 z) g
  have p313 := fun a b c d e u5 => p144 (fun z => p312 a b c z d e u5)
  have p314 := fun a b c d e u5 g h i j k l m => p72 a b c d e u5 g h i j k l m (fun z => p178 z)
  have p315 := fun a b c d e u5 g h i j k l => p314 a (fun z => p146 z) b c d e u5 g h i j k l
  have p316 := fun a b c d e u5 g h i j k => p315 a b c d e u5 (fun z => p163 z) g h i j k
  have p317 := fun a b c d e u5 g h i j => p316 a b c d e (fun z => p157 z) u5 g h i j
  have p318 := fun a b c d e u5 g h i => p317 a (fun z => p184 z) b c d e u5 g h i
  have p319 := fun a b c d e u5 g h => p156 (fun z => p318 a b c d z e u5 g h)
  have p320 := fun a b c d e => p129 (fun z => p81 a z b c d e)
  have p321 := fun a b c d => p320 (fun z => p146 z) a b c d
  have p322 := fun a b c => p156 (fun z => p321 z a b c)
  have p323 := fun a b c d e u5 g h i => p151 (fun z => p93 a b c d e z u5 g h i)
  have p324 := fun a b c d e u5 g h => p323 a (fun z => p130 z) b c d e u5 g h
  have p325 := fun a b c d e u5 g => p324 a b (fun z => p143 z) c d e u5 g
  have p326 := fun a b c d e u5 => p325 (fun z => p157 z) a b c d e u5
  have p327 := fun a b c d e => p326 a b c d (fun z => p155 z) e
  have p328 := fun a b c d => p327 a b (fun z => p153 z) c d
  have p329 := fun a b c d e u5 g h => p162 (fun z => p73 a z b c d e u5 g h)
  have p330 := fun a b c d e => p139 (fun z => p95 a b z c d e)
  have p331 := fun a b c d => p129 (fun z => p330 z a b c d)
  have p332 := fun a b c => p142 (fun z => p331 a z b c)
  have p333 := fun a b => p156 (fun z => p332 a z b)
  have p334 := fun a b c d e => p151 (fun z => p84 a b z c d e)
  have p335 := fun a b c d => p142 (fun z => p334 a b c z d)
  have p336 := fun a b c => p139 (fun z => p335 a z b c)
  have p337 := fun a b c d e => p151 (fun z => p85 a b z c d e)
  have p338 := fun a b c d => p139 (fun z => p337 z a b c d)
  have p339 := fun a b c d e => p78 a b c d e (fun z => p160 z)
  have p340 := fun a b c d => p339 a b c (fun z => p159 z) d
  have p341 := fun a b c d e => p74 (fun z => p131 z) a b c d e
  have p342 := fun a b c d => p142 (fun z => p341 a b z c d)
  have p343 := fun a b c d e u5 g h i j => p80 a b (fun z => p141 z) c d e u5 g h i j
  have p344 := fun a b c d e u5 g h i => p343 a b c d e u5 g h i (fun z => p137 z)
  have p345 := fun a b c d e u5 g h => p344 a b c d e (fun z => p152 z) u5 g h
  have p346 := fun a b c d e u5 g => p345 a (fun z => p140 z) b c d e u5 g
  have p347 := fun a b c d e u5 => p139 (fun z => p346 a b z c d e u5)
  have p348 := fun a b c d e => p347 (fun z => p128 z) a b c d e
  have p349 := fun a b c d => p348 a b (fun z => p160 z) c d
  have p350 := fun a b c => p349 a (fun z => p143 z) b c
  have p351 := fun a b => p350 a b (fun z => p133 z)
  have p352 := fun a b c d e u5 g h => p138 (fun z => p68 a b c d e z u5 g h)
  have p353 := fun a b c d e u5 g => p161 (fun z => p352 a b z c d e u5 g)
  have p354 := fun a b c d e u5 => p182 (fun z => p353 z a b c d e u5)
  have p355 := fun a b c d e => p354 a b (fun z => p140 z) c d e
  have p356 := fun a b => p139 (fun z => p94 a b z)
  have p357 := fun a b c d e u5 g h i j => p83 a b c d e u5 (fun z => p140 z) g h i j
  have p358 := fun a b c d e u5 g h i => p144 (fun z => p357 a b c d e u5 z g h i)
  have p359 := fun a b c d e u5 g h => p358 a b c d e u5 g h (fun z => p133 z)
  have p360 := fun a b c d e u5 g => p161 (fun z => p359 a b c z d e u5 g)
  have p361 := fun a b c d e => p185 (fun z => p66 a b c d e z)
  have p362 := fun a b c d e => p185 (fun z => p65 a b c d e z)
  have p363 := fun a b c d e u5 g => p96 (fun z => p159 z) a b c d e u5 g
  have p364 := fun a b c d e u5 => p363 a b c d e u5 (fun z => p178 z)
  have p365 := fun a b c d e => p144 (fun z => p364 z a b c d e)
  have p366 := fun a b c d => p365 a b (fun z => p160 z) c d
  have p367 := fun a b c d e u5 => p121 a b c d e (fun z => p137 z) u5
  have p368 := fun a b c d e => p162 (fun z => p367 z a b c d e)
  have p369 := fun a b c d => p144 (fun z => p368 a z b c d)
  have p370 := fun a b c d => p138 (fun z => p90 a b z c d)
  have p371 := fun a b c => p370 a b (fun z => p160 z) c
  have p372 := fun a b c d e u5 g h => p91 a b c d e u5 g h (fun z => p178 z)
  have p373 := fun a b c d e u5 g => p138 (fun z => p372 a b c d z e u5 g)
  have p374 := fun a b c d e u5 => p373 a (fun z => p184 z) b c d e u5
  have p375 := fun a b c d e => p107 a b c (fun z => p160 z) d e
  have p376 := fun a b c d => p375 a (fun z => p159 z) b c d
  have p377 := fun a b c d e u5 g h i j => p144 (fun z => p92 a b c d e u5 z g h i j)
  have p378 := fun a b c d e u5 g h i => p161 (fun z => p377 a b c z d e u5 g h i)
  have p379 := fun a b c d e u5 g h => p378 a b c d (fun z => p140 z) e u5 g h
  have p380 := fun a b c d e u5 g => p379 a b c d e u5 g (fun z => p133 z)
  have p381 := fun a b c d e u5 => p380 a b c d e u5 (fun z => p155 z)
  have p382 := fun a b c d e u5 => p138 (fun z => p97 a z b c d e u5)
  have p383 := fun a b c d e => p151 (fun z => p382 a b c z d e)
  have p384 := fun a b c d => p144 (fun z => p383 z a b c d)
  have p385 := fun a b c => p139 (fun z => p384 a z b c)
  have p386 := fun a b => p142 (fun z => p385 a b z)
  have p387 := fun a b c d e u5 => p122 (fun z => p128 z) a b c d e u5
  have p388 := fun a b c d e => p387 (fun z => p131 z) a b c d e
  have p389 := fun a b c d => p139 (fun z => p388 a b z c d)
  have p390 := fun a b c => p389 a b c (fun z => p152 z)
  have p391 := fun a b => p100 (fun z => p128 z) a b
  have p392 := fun a b c => p101 (fun z => p128 z) a b c
  have p393 := fun a b c d e u5 g => p124 a b c d e u5 (fun z => p152 z) g
  have p394 := fun a b c d e u5 => p129 (fun z => p393 a z b c d e u5)
  have p395 := fun a b c d e => p394 (fun z => p128 z) a b c d e
  have p396 := fun a b c d => p395 a b c (fun z => p153 z) d
  have p397 := fun a b c => p139 (fun z => p396 z a b c)
  have p398 := fun a b c d e u5 g h i j => p108 a b c d e u5 g (fun z => p160 z) h i j
  have p399 := fun a b c d e u5 g h i => p398 a b c d e u5 (fun z => p158 z) g h i
  have p400 := fun a b c d e u5 g h => p399 a (fun z => p159 z) b c d e u5 g h
  have p401 := fun a b c d e u5 g => p144 (fun z => p400 a b c z d e u5 g)
  have p402 := fun a b c d e u5 => p401 a b (fun z => p140 z) c d e u5
  have p403 := fun a b c d e => p402 a b c (fun z => p133 z) d e
  have p404 := fun a b c d e => p129 (fun z => p113 a z b c d e)
  have p405 := fun a b c d => p142 (fun z => p404 a b c z d)
  have p406 := fun a b c => p139 (fun z => p405 a z b c)
  have p407 := fun a b c d e => p103 a (fun z => p130 z) b c d e
  have p408 := fun a b c d => p407 a b c (fun z => p152 z) d
  have p409 := fun a b c d e u5 g => p125 a b c d (fun z => p153 z) e u5 g
  have p410 := fun a b c d e u5 => p409 (fun z => p128 z) a b c d e u5
  have p411 := fun a b c d e => p142 (fun z => p410 a b c d z e)
  have p412 := fun a b c d => p411 a (fun z => p131 z) b c d
  have p413 := fun a b c => p139 (fun z => p412 a z b c)
  have p414 := fun a b c d e u5 g h i j k l => p109 a b c d e u5 (fun z => p153 z) g h i j k l
  have p415 := fun a b c d e u5 g h i j k => p414 a (fun z => p184 z) b c d e u5 g h i j k
  have p416 := fun a b c d e u5 g h i j => p415 a b c d e (fun z => p152 z) u5 g h i j
  have p417 := fun a b c d e u5 g h i => p142 (fun z => p416 a b c d e u5 g z h i)
  have p418 := fun a b c d e u5 g h => p417 (fun z => p128 z) a b c d e u5 g h
  have p419 := fun a b c d e u5 g => p418 a b c (fun z => p143 z) d e u5 g
  have p420 := fun a b c d e u5 => p419 a (fun z => p140 z) b c d e u5
  have p421 := fun a b c d e => p151 (fun z => p112 a z b c d e)
  have p422 := fun a b c d => p144 (fun z => p421 z a b c d)
  have p423 := fun a b c => p142 (fun z => p422 z a b c)
  have p424 := fun a b => p423 (fun z => p160 z) a b
  have p425 := fun a b c d e u5 g h i j k l m n o p => p110 a b c d e u5 g h i (fun z => p143 z) j k l m n o p
  have p426 := fun a b c d e u5 g h i j k l m n o => p129 (fun z => p425 a b c d e z u5 g h i j k l m n o)
  have p427 := fun a b c d e u5 g h i j k l m n => p142 (fun z => p426 a b c d e u5 g h i j z k l m n)
  have p428 := fun a b c d e u5 g h i j k l m => p427 a b c d e u5 g (fun z => p130 z) h i j k l m
  have p429 := fun a b c d e u5 g h i j k l => p428 a b (fun z => p140 z) c d e u5 g h i j k l
  have p430 := fun a b c d e u5 g h i j k => p429 a b c d e u5 g (fun z => p152 z) h i j k
  have p431 := fun a b c d e u5 g h i j => p151 (fun z => p430 a b c d e u5 z g h i j)
  have p432 := fun a b c d e u5 g h i => p144 (fun z => p431 a b z c d e u5 g h i)
  have p433 := fun a b c d e u5 g h => p432 (fun z => p146 z) a b c d e u5 g h
  have p434 := fun a b c d e u5 g => p433 (fun z => p184 z) a b c d e u5 g
  have p435 := fun a b c d e u5 => p434 a b (fun z => p157 z) c d e u5
  have p436 := fun a b c d e => p156 (fun z => p435 a b c z d e)
  have p437 := fun a b c d => p436 a b (fun z => p163 z) c d
  have p438 := fun a b c => p437 a (fun z => p141 z) b c
  have p439 := fun a b c => p151 (fun z => p105 z a b c)
  have p440 := fun a b => p142 (fun z => p439 z a b)
  have p441 := fun a b c d e u5 g h i j k => p114 a b c (fun z => p140 z) d e u5 g h i j k
  have p442 := fun a b c d e u5 g h i j => p441 a b (fun z => p184 z) c d e u5 g h i j
  have p443 := fun a b c d e u5 g h i => p138 (fun z => p442 a b c d e z u5 g h i)
  have p444 := fun a b c d e u5 g h => p443 a b c d e u5 g h (fun z => p137 z)
  have p445 := fun a b c d e u5 g h i j => p156 (fun z => p111 a b c d e u5 g z h i j)
  have p446 := fun a b c d e u5 g h i => p144 (fun z => p445 a z b c d e u5 g h i)
  have p447 := fun a b c d e u5 g h => p129 (fun z => p446 a b c z d e u5 g h)
  have p448 := fun a b c d e u5 g => p447 (fun z => p159 z) a b c d e u5 g
  have p449 := fun a b c d e u5 => p448 a b c (fun z => p160 z) d e u5
  have p450 := fun a b c d e => p151 (fun z => p449 a b z c d e)
  have p451 := fun a b c d e u5 g => p186 (fun z => p127 a b c d e u5 g z)
  have p452 := fun a b c d e u5 g h => p142 (fun z => p132 a b c d e u5 g z h)
  have p453 := fun a b c d e u5 g => p151 (fun z => p452 a b c z d e u5 g)
  have p454 := fun a b c d e u5 g h i j => p162 (fun z => p148 a b z c d e u5 g h i j)
  have p455 := fun a b c d e u5 g h i => p185 (fun z => p454 a b c d e u5 g h i z)
  have p456 := fun a b c d e u5 => p154 a (fun z => p163 z) b c d e u5
  have p457 := fun a b c d e => p156 (fun z => p456 a z b c d e)
  have p458 := fun a b c d e => p355 a b c d (fun z => p27 z e)
  have p459 := fun a b c d e u5 g => p408 (fun z => p453 z a b c d e g) c d u5
  have p460 := fun a b c d e u5 g => p459 a (fun z => p36 z e) b c d u5 g
  have p461 := fun a b c d e u5 => p313 a b c d e (fun z => p29 z u5)
  have p462 := fun a b c d e u5 g h i => p340 b c (fun z => p270 a d e z g h i) u5
  have p463 := fun a b c d e u5 g h i => p462 a b c d e (fun z => p0 z h) u5 g i
  have p464 := fun a b c d e u5 g h i => p463 a b c d e u5 g h (fun z => p26 z i)
  have p465 := fun a b c d e u5 g => p295 (fun z => p22 z c d) a b e u5 g
  have p466 := fun a b c d e u5 g => p465 a (fun z => p268 z u5) b c d e g
  have p467 := fun a b c d e u5 g h i j k => p192 a (fun z => p466 b z e u5 g h j) c d u5 i k
  have p468 := fun a b c d e u5 g h i j k l m n => p362 e u5 g (fun z => p467 a b c d z h j k l m n) i
  have p469 := fun a b c d e u5 g h i j k l m n o p => p420 c i k (fun z => p468 a b c d e u5 g h i j z l n o) m p
  have p470 := fun a b c d e u5 g h i j k l m n o => p469 a b c (fun z => p239 c z h) d e u5 g h i j k l m n o
  have p471 := fun a b c d e u5 g h i j k l m n => p470 (fun z => p234 z h) a b c d e u5 g h i j k l m n
  have p472 := fun a b c d e u5 g h i j k l m => p471 a b c d e (fun z => p245 b z) u5 g h i j k l m
  have p473 := fun a b c d e u5 g h i j k l => p391 (fun z => p472 a z b c d e u5 g h i j k l) h
  have p474 := fun a b c d e u5 g h i j k => p473 a b c d e u5 g (fun z => p232 u5 z) h i j k
  have p475 := fun a b c d e u5 g h i j k => p201 (fun z => p474 a b c z d e u5 h i j k) g
  have p476 := fun a b c d e u5 g h i j => p475 a b c d e u5 (fun z => p440 z g) g h i j
  have p477 := fun a b c d e u5 g h i => p56 a d e u5 (fun z => p260 b c z g h) g i
  have p478 := fun a b c d e u5 g h => p477 a b c d e u5 g h (fun z => p252 g h z)
  have p479 := fun a b c d e u5 g h => p204 b (fun z => p478 a c d e u5 g h z)
  have p480 := fun a b c d e u5 g h i j k l m n => p479 d (fun z => p476 a b c z e h k l m n) u5 g h i j k
  have p481 := fun a b c d e u5 g h i j k l m n o => p480 a (fun z => p247 z b d) c e u5 g h i j k l m n o
  have p482 := fun a b c d e u5 g h i j k l m n o => p481 a b c d e u5 g h i j k l m n (fun z => p29 z o)
  have p483 := fun a b c d e u5 g h i j k l m n => p482 a b c d e u5 g h i j k l m (fun z => p28 z n) n
  have p484 := fun a b c d e u5 g h i j k l m => p483 a b c d e u5 g h i j k l (fun z => p26 z m) m
  have p485 := fun a b c d e u5 g h i j k l m n o p => p218 a c (fun z => p484 b z d e u5 h i j k l m o p) e g n
  have p486 := fun a b c d e u5 g h i j k l m n o p => p298 a b c (fun z => p485 a b c z d u5 g h i j k l m n o p) d e g n
  have p487 := fun a b c d e u5 g h i j k l m n o => p486 a b c d e u5 g h i j k l (fun z => p444 a b c d e g z m) m n o
  have p488 := fun a b c d e u5 g h i j k l m n o p => p287 a d e i (fun z => p487 b c e u5 g h i j k l m n o p z)
  have p489 := fun a b c d e u5 g h i j k l m n o => p488 a (fun z => p4 a z e) b c d e u5 g h i j k l m n o
  have p490 := fun a b c d e => p204 (fun z => p264 a b c z e) d
  have p491 := fun a b c d e u5 => p490 a b c (fun z => p438 d e z) u5
  have p492 := fun a b c d e u5 => p491 a b c d e (fun z => p29 z u5)
  have p493 := fun a b c d e => p457 a (fun z => p222 z d) b c e
  have p494 := fun a b c d e u5 g h i j => p493 u5 g (fun z => p329 a b c d e z i j) h i
  have p495 := fun a b c d e u5 g h i j k l m => p450 d e (fun z => p494 a b c u5 g h i z k m) j l
  have p496 := fun a b c d e u5 g h i j k l => p102 (fun z => p495 z a b c d e u5 g h i j k l) k
  have p497 := fun a b c d e u5 g h i j k => p496 a b c d e u5 g h i j k (fun z => p30 k z)
  have p498 := fun a b c d e u5 => p282 d e u5 (fun z => p10 a b c z)
  have p499 := fun a b c d e u5 g => p451 a b c d e u5 (fun z => p31 g z)
  exact ⟨p136, p489, p497, p149, p255, p464, p455, p319, p104, p499, p176, p360, p145, p156, p300, p460, p374, p292, p420, p106, p313, p492, p381, p461, p498, p403, p311, p277, p287, p458, p264, p267, p284, p361, p366, p259, p150, p257, p328, p338, p342, p369, p265, p278, p376, p147, p243, p289, p322, p336, p392, p406, p413, p438, p134, p371, p390, p397, p251, p193, p205, p206, p219, p227, p239, p246, p140, p248, p253, p201, p203, p204, p216, p309, p351, p391, p191, p195, p197, p199, p222, p275, p333, p424, p440, p89, p232, p281, p386, p208, p210, p212, p214, p221, p224, p226, p228, p230, p234, p236, p238, p240, p245, p249, p250, p356, p139, p144, p160, p162, p152, p159, p163⟩
#print axioms JoinR7
