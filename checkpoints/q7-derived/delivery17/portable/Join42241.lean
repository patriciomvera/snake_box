import Std
theorem Join42241 (f : Nat → Prop)
    (p0 : (f 7 → f 71 → False))
    (p1 : (¬f 6 → ¬f 7 → f 8 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False))
    (p2 : (f 11 → f 75 → False))
    (p3 : (f 9 → f 11 → f 15 → f 43 → False))
    (p4 : (f 3 → f 11 → f 15 → f 43 → False))
    (p5 : (f 6 → f 13 → f 14 → f 30 → False))
    (p6 : (f 16 → f 80 → False))
    (p7 : (f 8 → f 12 → f 15 → f 16 → False))
    (p8 : (f 8 → f 24 → f 32 → f 56 → False))
    (p9 : (f 40 → f 104 → False))
    (p10 : (¬f 72 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 120 → False))
    (p11 : (f 43 → f 107 → False))
    (p12 : (f 11 → f 41 → f 43 → f 44 → False))
    (p13 : (f 44 → f 108 → False))
    (p14 : (f 36 → f 43 → f 44 → f 48 → False))
    (p15 : (f 52 → f 116 → False))
    (p16 : (f 51 → f 52 → f 56 → f 60 → False))
    (p17 : (f 115 → f 116 → f 120 → f 124 → False))
    (p18 : (f 104 → f 116 → f 120 → f 128 → False))
    (p19 : (f 59 → f 123 → False))
    (p20 : (¬f 8 → ¬f 72 → f 97 → False))
    (p21 : (¬f 12 → ¬f 76 → f 97 → False))
    (p22 : (¬f 15 → ¬f 79 → f 97 → False))
    (p23 : (¬f 27 → ¬f 91 → f 97 → False))
    (p24 : (¬f 43 → f 97 → ¬f 107 → False))
    (p25 : (¬f 45 → f 97 → ¬f 109 → False))
    (p26 : (¬f 48 → f 97 → ¬f 112 → False))
    (p27 : (¬f 51 → f 97 → ¬f 115 → False))
    (p28 : (¬f 53 → f 97 → ¬f 117 → False))
    (p29 : (¬f 60 → f 97 → ¬f 124 → False))
    (p30 : (¬f 62 → f 97 → ¬f 126 → False))
    (p31 : (f 67 → f 97 → False))
    (p32 : (f 69 → f 97 → False))
    (p33 : (f 73 → f 97 → False))
    (p34 : (f 20 → f 28 → f 52 → False))
    (p35 : (f 6 → f 22 → f 30 → False))
    (p36 : (f 26 → f 28 → f 30 → False))
    (p37 : (f 97 → f 100 → False))
    (p38 : (f 97 → f 102 → False))
    (p39 : (f 97 → f 106 → False))
    (p40 : (f 96 → f 112 → f 128 → False))
    (p41 : (f 136 → f 214 → False))
    (p42 : (f 97 → f 99 → False))
    (p43 : (f 97 → f 101 → False))
    (p44 : (f 97 → f 105 → False))
    (p45 : (f 97 → f 113 → False))
    (p46 : (f 43 → f 57 → f 59 → False))
    (p47 : (f 27 → f 43 → f 59 → False))
    (p48 : (f 107 → f 115 → f 123 → False))
    (p49 : (f 59 → ¬f 91 → ¬f 115 → ¬f 124 → False))
    (p50 : (¬f 15 → f 59 → ¬f 79 → ¬f 91 → ¬f 107 → False))
    (p51 : (f 143 → f 214 → False))
    (p52 : (f 184 → f 212 → False))
    (p53 : (f 173 → f 214 → False))
    (p54 : (¬f 75 → f 103 → ¬f 105 → f 107 → f 115 → False))
    (p55 : (f 113 → ¬f 115 → ¬f 117 → False))
    (p56 : (f 7 → f 23 → ¬f 72 → ¬f 79 → ¬f 103 → False))
    (p57 : (f 103 → f 107 → ¬f 113 → f 115 → ¬f 116 → False))
    (p58 : (¬f 24 → ¬f 40 → f 53 → f 56 → f 62 → ¬f 184 → False))
    (p59 : (¬f 7 → f 15 → ¬f 16 → f 27 → f 43 → ¬f 143 → False))
    (p60 : (f 23 → f 55 → ¬f 103 → ¬f 117 → False))
    (p61 : (f 61 → ¬f 109 → ¬f 117 → ¬f 126 → False))
    (p62 : (f 55 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 115 → ¬f 117 → False))
    (p63 : (f 97 → f 115 → f 120 → f 124 → False))
    (p64 : (f 40 → ¬f 72 → ¬f 103 → ¬f 112 → ¬f 120 → False))
    (p65 : (f 61 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 117 → ¬f 126 → False))
    (p66 : (f 61 → f 97 → ¬f 109 → ¬f 117 → False))
    (p67 : (f 91 → f 96 → False))
    (p68 : (f 16 → ¬f 72 → ¬f 78 → ¬f 79 → f 97 → False))
    (p69 : (¬f 32 → ¬f 69 → ¬f 73 → f 91 → f 103 → ¬f 107 → False))
    (p70 : (¬f 39 → f 97 → f 112 → f 120 → False))
    (p71 : (¬f 51 → f 97 → ¬f 116 → ¬f 119 → ¬f 123 → False))
    (p72 : (¬f 57 → f 123 → f 124 → False))
    (p73 : (¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 188 → False))
    (p74 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 184 → False))
    (p75 : (f 57 → f 59 → ¬f 91 → ¬f 124 → False))
    (p76 : (¬f 57 → ¬f 95 → f 107 → f 112 → ¬f 119 → f 126 → False))
    (p77 : (f 103 → f 107 → ¬f 108 → f 115 → False))
    (p78 : (¬f 7 → ¬f 13 → f 15 → ¬f 16 → ¬f 143 → False))
    (p79 : (¬f 7 → ¬f 11 → f 15 → ¬f 16 → ¬f 55 → ¬f 59 → ¬f 61 → False))
    (p80 : (¬f 55 → ¬f 59 → ¬f 61 → ¬f 214 → False))
    (p81 : (¬f 55 → ¬f 59 → ¬f 61 → ¬f 212 → False))
    (p82 : (¬f 16 → ¬f 40 → ¬f 44 → f 48 → ¬f 55 → ¬f 59 → ¬f 61 → False))
    (p83 : (¬f 40 → ¬f 52 → f 53 → f 56 → ¬f 59 → f 62 → False))
    (p84 : (¬f 16 → ¬f 40 → ¬f 46 → f 48 → ¬f 55 → ¬f 59 → ¬f 61 → False))
    (p85 : (¬f 16 → ¬f 24 → ¬f 30 → f 32 → ¬f 55 → ¬f 59 → ¬f 61 → False))
    (p86 : (¬f 7 → ¬f 11 → ¬f 16 → ¬f 40 → ¬f 44 → ¬f 79 → ¬f 112 → f 188 → False))
    (p87 : (f 8 → f 15 → ¬f 28 → f 32 → ¬f 55 → f 56 → ¬f 59 → ¬f 61 → False))
    (p88 : (f 97 → f 109 → f 112 → f 126 → False))
    (p89 : (¬f 39 → ¬f 56 → f 97 → f 112 → False))
    (p90 : (¬f 7 → f 15 → ¬f 16 → f 27 → ¬f 40 → f 43 → f 48 → f 97 → ¬f 124 → False))
    (p91 : (¬f 67 → ¬f 69 → ¬f 73 → f 85 → False))
    (p92 : (¬f 60 → f 97 → f 107 → f 112 → False))
    (p93 : (f 16 → ¬f 72 → ¬f 79 → f 97 → ¬f 112 → False))
    (p94 : (f 16 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → ¬f 96 → False))
    (p95 : (¬f 23 → f 71 → f 72 → f 103 → False))
    (p96 : (¬f 3 → ¬f 9 → f 15 → ¬f 17 → ¬f 36 → ¬f 41 → f 45 → f 46 → f 48 → ¬f 50 → f 53 → ¬f 173 → False))
    (p97 : (¬f 23 → f 91 → ¬f 99 → ¬f 113 → f 115 → False))
    (p98 : (¬f 53 → f 96 → ¬f 112 → ¬f 117 → False))
    (p99 : (¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False))
    (p100 : (¬f 67 → ¬f 69 → ¬f 73 → ¬f 75 → f 91 → ¬f 95 → f 107 → False))
    (p101 : (¬f 75 → f 97 → f 107 → ¬f 108 → False))
    (p102 : (¬f 23 → f 103 → f 119 → False))
    (p103 : (¬f 23 → f 79 → f 97 → f 103 → False))
    (p104 : (¬f 23 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → False))
    (p105 : (¬f 23 → f 76 → f 78 → ¬f 80 → f 96 → f 103 → f 112 → False))
    (p106 : (f 16 → ¬f 43 → False))
    (p107 : (f 55 → f 97 → f 112 → ¬f 117 → False))
    (p108 : (¬f 7 → ¬f 16 → f 57 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 85 → ¬f 91 → ¬f 95 → ¬f 125 → ¬f 143 → False))
    (p109 : (¬f 57 → f 125 → False))
    (p110 : (¬f 23 → f 95 → False))
    (p111 : (f 79 → f 95 → False))
    (p112 : (f 95 → f 96 → False))
    (p113 : (¬f 73 → ¬f 75 → ¬f 99 → f 107 → f 125 → False))
    (p114 : (f 76 → f 78 → f 96 → f 124 → False))
    (p115 : (¬f 14 → ¬f 17 → ¬f 20 → ¬f 22 → ¬f 26 → f 30 → ¬f 50 → ¬f 62 → False))
    (p116 : (f 78 → f 79 → f 96 → ¬f 97 → ¬f 125 → False))
    (p117 : (f 79 → ¬f 101 → ¬f 105 → f 109 → False))
    (p118 : (¬f 57 → f 96 → f 115 → f 120 → False))
    (p119 : (¬f 23 → ¬f 57 → f 103 → f 107 → ¬f 128 → False))
    (p120 : (¬f 23 → f 97 → f 117 → False))
    (p121 : (¬f 23 → f 120 → ¬f 123 → f 126 → False))
    (p122 : (¬f 23 → f 58 → f 60 → f 62 → f 103 → f 107 → ¬f 128 → False))
    (p123 : (¬f 23 → ¬f 97 → False))
    (p124 : (f 57 → ¬f 97 → False))
    (p125 : (¬f 76 → ¬f 97 → False))
    (p126 : (¬f 96 → ¬f 97 → False))
    (p127 : (¬f 97 → ¬f 112 → f 126 → False))
    (p128 : (¬f 79 → ¬f 97 → ¬f 103 → f 109 → ¬f 112 → False))
    (p129 : (¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 115 → ¬f 120 → f 124 → False))
    (p130 : (¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 117 → False))
    (p131 : (f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 126 → False))
    (p132 : (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 78 → ¬f 79 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False))
    (p133 : (¬f 79 → ¬f 97 → f 107 → ¬f 109 → f 115 → f 124 → False))
    (p134 : (f 15 → ¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 115 → ¬f 120 → f 124 → False))
    (p135 : (¬f 7 → ¬f 16 → f 23 → ¬f 40 → f 53 → ¬f 57 → ¬f 72 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → ¬f 126 → False))
    (p136 : (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → f 76 → ¬f 78 → ¬f 79 → ¬f 91 → ¬f 95 → f 96 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → ¬f 123 → f 124 → ¬f 125 → ¬f 126 → False))
    (p137 : (¬f 7 → ¬f 16 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 115 → ¬f 126 → False))
    (p138 : (f 16 → ¬f 72 → ¬f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False))
    (p139 : (f 76 → ¬f 78 → f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False))
    (p140 : (f 23 → ¬f 57 → f 76 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → f 103 → ¬f 112 → ¬f 125 → ¬f 126 → False))
    (p141 : (¬f 57 → f 76 → ¬f 95 → f 96 → ¬f 97 → f 112 → ¬f 125 → ¬f 128 → False))
    (p142 : (¬f 97 → False))
    (p143 : (f 113 → False))
    (p144 : (f 67 → False))
    (p145 : (f 100 → False))
    (p146 : (f 105 → False))
    (p147 : (f 99 → False))
    (p148 : (f 69 → False))
    (p149 : (f 73 → False))
    (p150 : (f 101 → False))
    (p151 : (f 102 → False))
    (p152 : (f 17 → False))
    (p153 : (f 50 → False))
    (p154 : (f 85 → False))
    (p155 : (¬f 23 → ¬f 79 → f 107 → f 115 → ¬f 120 → False))
    (p156 : (¬f 27 → ¬f 57 → f 97 → ¬f 105 → ¬f 113 → False))
    (p157 : (f 51 → f 59 → False))
    (p158 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 99 → ¬f 101 → ¬f 105 → ¬f 112 → False))
    (p159 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 112 → False))
    (p160 : (f 15 → ¬f 40 → ¬f 55 → ¬f 59 → ¬f 61 → f 109 → ¬f 112 → False))
    (p161 : (f 43 → f 59 → False))
    (p162 : (¬f 67 → ¬f 85 → f 97 → ¬f 101 → ¬f 103 → ¬f 105 → False))
    (p163 : (¬f 103 → False))
    (p164 : (f 39 → False))
    (p165 : (f 61 → f 112 → ¬f 117 → False))
    (p166 : (f 23 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → ¬f 106 → ¬f 113 → False))
    (p167 : (f 61 → f 97 → ¬f 109 → False))
    (p168 : (¬f 16 → f 23 → ¬f 39 → ¬f 43 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 79 → ¬f 95 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 113 → False))
    (p169 : (f 23 → ¬f 39 → f 43 → ¬f 61 → ¬f 67 → ¬f 69 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → False))
    (p170 : (f 23 → False))
    : (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → f 76 → ¬f 78 → ¬f 79 → ¬f 91 → ¬f 95 → f 96 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → ¬f 123 → f 124 → ¬f 125 → ¬f 126 → False) ∧ (¬f 7 → f 15 → ¬f 16 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 85 → ¬f 95 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) ∧ (¬f 7 → ¬f 16 → f 23 → ¬f 40 → f 53 → ¬f 57 → ¬f 72 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → ¬f 126 → False) ∧ (¬f 7 → f 15 → ¬f 23 → ¬f 40 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) ∧ (¬f 16 → f 23 → ¬f 39 → ¬f 43 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 79 → ¬f 95 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 113 → False) ∧ (¬f 7 → ¬f 16 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 115 → ¬f 126 → False) ∧ (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 78 → ¬f 79 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False) ∧ (f 23 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → ¬f 106 → ¬f 113 → False) ∧ (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 99 → ¬f 101 → ¬f 105 → ¬f 112 → False) ∧ (¬f 53 → ¬f 117 → False) ∧ (f 23 → ¬f 57 → f 76 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → f 103 → ¬f 112 → ¬f 125 → ¬f 126 → False) ∧ (f 23 → ¬f 39 → f 43 → ¬f 61 → ¬f 67 → ¬f 69 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → False) ∧ (f 15 → ¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 115 → ¬f 120 → f 124 → False) ∧ (¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 115 → ¬f 120 → f 124 → False) ∧ (f 16 → ¬f 72 → ¬f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) ∧ (¬f 57 → f 76 → ¬f 95 → f 96 → ¬f 97 → f 112 → ¬f 125 → ¬f 128 → False) ∧ (f 76 → ¬f 78 → f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) ∧ (f 8 → f 15 → ¬f 28 → f 32 → ¬f 55 → f 56 → ¬f 59 → ¬f 61 → False) ∧ (¬f 16 → ¬f 24 → ¬f 30 → f 32 → ¬f 55 → ¬f 59 → ¬f 61 → False) ∧ (f 16 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → ¬f 96 → False) ∧ (¬f 23 → f 76 → f 78 → ¬f 80 → f 96 → f 103 → f 112 → False) ∧ (f 6 → f 13 → ¬f 20 → ¬f 22 → ¬f 26 → f 30 → ¬f 62 → False) ∧ (f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 126 → False) ∧ (¬f 67 → ¬f 85 → f 97 → ¬f 101 → ¬f 103 → ¬f 105 → False) ∧ (f 61 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 117 → ¬f 126 → False) ∧ (¬f 79 → ¬f 97 → f 107 → ¬f 109 → f 115 → f 124 → False) ∧ (¬f 32 → ¬f 69 → ¬f 73 → f 91 → f 103 → ¬f 107 → False) ∧ (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 184 → False) ∧ (f 7 → False) ∧ (¬f 24 → ¬f 40 → f 53 → f 56 → f 62 → ¬f 184 → False) ∧ (¬f 7 → f 15 → ¬f 16 → f 27 → f 43 → ¬f 143 → False) ∧ (¬f 6 → ¬f 7 → f 8 → ¬f 16 → ¬f 24 → ¬f 136 → False) ∧ (¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False) ∧ (f 40 → ¬f 72 → ¬f 103 → ¬f 112 → ¬f 120 → False) ∧ (¬f 79 → ¬f 97 → ¬f 103 → f 109 → ¬f 112 → False) ∧ (¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 117 → False) ∧ (¬f 23 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → False) ∧ (¬f 27 → ¬f 57 → f 97 → ¬f 105 → ¬f 113 → False) ∧ (¬f 15 → f 59 → ¬f 79 → ¬f 91 → ¬f 107 → False) ∧ (¬f 7 → ¬f 13 → f 15 → ¬f 16 → ¬f 143 → False) ∧ (f 7 → f 23 → ¬f 72 → ¬f 79 → ¬f 103 → False) ∧ (f 16 → ¬f 72 → ¬f 78 → ¬f 79 → f 97 → False) ∧ (f 78 → f 79 → f 96 → ¬f 97 → ¬f 125 → False) ∧ (f 61 → ¬f 109 → ¬f 117 → ¬f 126 → False) ∧ (f 59 → ¬f 91 → ¬f 115 → ¬f 124 → False) ∧ (¬f 53 → f 96 → ¬f 112 → ¬f 117 → False) ∧ (f 79 → ¬f 101 → ¬f 105 → f 109 → False) ∧ (f 23 → f 55 → ¬f 103 → ¬f 117 → False) ∧ (f 61 → f 97 → ¬f 109 → ¬f 117 → False) ∧ (¬f 39 → f 97 → f 112 → f 120 → False) ∧ (f 97 → f 109 → f 112 → f 126 → False) ∧ (¬f 39 → ¬f 56 → f 97 → f 112 → False) ∧ (¬f 67 → ¬f 69 → ¬f 73 → f 85 → False) ∧ (f 55 → f 97 → f 112 → ¬f 117 → False) ∧ (¬f 57 → f 96 → f 115 → f 120 → False) ∧ (¬f 23 → f 71 → f 72 → f 103 → False) ∧ (¬f 23 → f 79 → f 97 → f 103 → False) ∧ (f 76 → f 78 → f 96 → f 124 → False) ∧ (f 113 → ¬f 115 → ¬f 117 → False) ∧ (¬f 97 → ¬f 112 → f 126 → False) ∧ (¬f 57 → f 123 → f 124 → False) ∧ (¬f 23 → f 103 → f 119 → False) ∧ (f 96 → f 112 → f 128 → False) ∧ (¬f 23 → f 97 → f 117 → False) ∧ (f 61 → f 97 → ¬f 109 → False) ∧ (f 20 → f 28 → f 52 → False) ∧ (f 26 → f 28 → f 30 → False) ∧ (f 43 → f 57 → f 59 → False) ∧ (f 27 → f 43 → f 59 → False) ∧ (f 24 → f 32 → f 56 → False) ∧ (f 6 → f 22 → f 30 → False) ∧ (f 8 → f 12 → f 16 → False) ∧ (¬f 57 → f 125 → False) ∧ (¬f 23 → ¬f 97 → False) ∧ (¬f 76 → ¬f 97 → False) ∧ (¬f 96 → ¬f 97 → False) ∧ (¬f 15 → ¬f 79 → False) ∧ (¬f 12 → ¬f 76 → False) ∧ (¬f 27 → ¬f 91 → False) ∧ (f 97 → f 100 → False) ∧ (f 97 → f 102 → False) ∧ (f 97 → f 106 → False) ∧ (f 97 → f 101 → False) ∧ (f 97 → f 105 → False) ∧ (f 97 → f 113 → False) ∧ (f 16 → ¬f 43 → False) ∧ (¬f 23 → f 95 → False) ∧ (f 57 → ¬f 97 → False) ∧ (¬f 8 → ¬f 72 → False) ∧ (f 67 → f 97 → False) ∧ (f 69 → f 97 → False) ∧ (f 73 → f 97 → False) ∧ (f 97 → f 99 → False) ∧ (f 91 → f 96 → False) ∧ (f 79 → f 95 → False) ∧ (f 95 → f 96 → False) ∧ (f 107 → False) ∧ (f 136 → False) ∧ (f 143 → False) ∧ (f 184 → False) ∧ (f 39 → False) ∧ (f 40 → False) ∧ (f 80 → False) := by
  have p171 := fun a => p110 (fun z => p170 z) a
  have p172 := fun a b => p163 (fun z => p102 a z b)
  have p173 := fun a => p172 (fun z => p170 z) a
  have p174 := fun a b c => p163 (fun z => p103 a b c z)
  have p175 := fun a b => p142 (fun z => p174 a b z)
  have p176 := fun a => p175 (fun z => p170 z) a
  have p177 := fun a b => p142 (fun z => p120 a z b)
  have p178 := fun a => p177 (fun z => p170 z) a
  have p179 := fun a b c d => p163 (fun z => p104 a b c d z)
  have p180 := fun a b c => p179 a b (fun z => p147 z) c
  have p181 := fun a b => p180 a b (fun z => p150 z)
  have p182 := fun a => p181 (fun z => p170 z) a
  have p183 := fun a b c d => p99 (fun z => p147 z) a b c d
  have p184 := fun a b c => p163 (fun z => p183 a z b c)
  have p185 := fun a b => p184 (fun z => p150 z) a b
  have p186 := fun a => p185 a (fun z => p173 z)
  have p187 := fun a b => p142 (fun z => p22 a b z)
  have p188 := fun a => p187 a (fun z => p176 z)
  have p189 := fun a b => p142 (fun z => p28 a z b)
  have p190 := fun a => p189 a (fun z => p178 z)
  have p191 := fun a => p182 (fun z => p0 a z)
  have p192 := fun a b c => p95 (fun z => p170 z) a b c
  have p193 := fun a b => p163 (fun z => p192 a b z)
  have p194 := fun a => p182 (fun z => p193 z a)
  have p195 := fun a => p186 (fun z => p9 a z)
  have p196 := fun a b => p142 (fun z => p20 a b z)
  have p197 := fun a => p196 a (fun z => p194 z)
  have p198 := fun a b c d e => p159 a b c d (fun z => p165 d z e)
  have p199 := fun a b c d => p198 a b (fun z => p195 z) c d
  have p200 := fun a b c => p199 a (fun z => p170 z) b c
  have p201 := fun a b => p188 (fun z => p200 z a b)
  have p202 := fun a => p201 a (fun z => p178 z)
  have p203 := fun a b c d => p101 (fun z => p2 a z) b c d
  have p204 := fun a b c d => p203 a c d (fun z => p13 b z)
  have p205 := fun a b c d e u5 g h i => p79 a (fun z => p204 z d h i) b c e u5 g
  have p206 := fun a b c d e u5 g h i j => p82 c d (fun z => p205 a b c z u5 g h i j) e u5 g h
  have p207 := fun a b c d e u5 g h i j => p26 (fun z => p206 a b c d z e u5 g h i) h j
  have p208 := fun a b c d e u5 g h i j k => p207 a b (fun z => p93 z g h i k) c d e u5 i j k
  have p209 := fun a b c d e u5 g h i j => p142 (fun z => p208 a b c d e u5 g h z i j)
  have p210 := fun a b c d e u5 g h i => p209 a b c d e (fun z => p202 z) u5 g h i
  have p211 := fun a b c d e u5 g h => p188 (fun z => p210 a z b c d e u5 g h)
  have p212 := fun a b c d e u5 g => p211 (fun z => p191 z) a b c d e u5 g
  have p213 := fun a b c d e u5 => p212 (fun z => p195 z) a b c d e u5
  have p214 := fun a b c d e => p213 a b c (fun z => p176 z) d e
  have p215 := fun a b c d => p214 a b (fun z => p194 z) c d
  have p216 := fun a b c d e u5 g h i j => p73 b c (fun z => p122 a z e u5 g h i) d e j
  have p217 := fun a b c d e u5 g h i j k l m n o => p216 d u5 g h i j l m o (fun z => p86 a b c e u5 k n z)
  have p218 := fun a b c d e u5 g h i j k l m n o p => p30 (fun z => p217 a b c d e u5 g h i z j l m n p) k o
  have p219 := fun a b c d e u5 g h i j k l m n o p => p29 (fun z => p218 a b c d e u5 g h z i j k l m o p) j n
  have p220 := fun a b c d e u5 g h i j k l m n o p => p219 a (fun z => p2 z h) b c d e u5 g i j k l m n o p
  have p221 := fun a b c d e u5 g h i j k l m n o p q r => p220 a b c d e u5 g h i j k m n q r (fun z => p18 l o p z)
  have p222 := fun a b c d e u5 g h i j k l m n o p q => p221 a b c d e (fun z => p15 z n) u5 g h i j k l m n o p q
  have p223 := fun a b c d e u5 g h i j k l m n o p q => p222 a b c d (fun z => p13 z l) e u5 g h i j k m n o p q
  have p224 := fun a b c d e u5 g h i j k l m n o p q => p223 a b c d e u5 g h i j k l m n o q (fun z => p121 c o p z)
  have p225 := fun a b c d e u5 g h i j k l m n o p q => p224 a b c d e u5 g h i j k l m o p q (fun z => p63 h n p z)
  have p226 := fun a b c d e u5 g h i j k l m n o p q => p54 (fun z => p225 a b c d e z u5 g h i k l m n o p q) h j k n
  have p227 := fun a b c d e u5 g h i j k l m n o p q => p57 h k n o (fun z => p226 a b c d e u5 g h i j k l m o z p q)
  have p228 := fun a b c d e u5 g h i j k l m n o p => p77 h k (fun z => p227 a b c d e u5 g h i j k z l m n o p) n
  have p229 := fun a b c d e u5 g h i j k l m n o => p228 a b c d e u5 g h i j k l m n o (fun z => p48 k n z)
  have p230 := fun a b c d e u5 g h i j k l m n o p q r s => p62 e g h i (fun z => p229 a b c d u5 j k l m n o p q z s) r
  have p231 := fun a b c d e u5 g h i j k l m n o p q r => p215 (fun z => p230 a b c d z e u5 g h i j k l m n o p q r) e n o
  have p232 := fun a b c d e u5 g h i j k l m n o p q r s t => p10 h l m o r (fun z => p231 a b c d e u5 g i j k n o p q r s t z)
  have p233 := fun a b c d e u5 g h i j k l m n o p q r s => p232 a (fun z => p93 z g i j q) b c d e u5 g h i j k l m n o p q r s
  have p234 := fun a b c d e u5 g h i j k l m n o p q r => p233 a (fun z => p170 z) b c d e u5 g h i j k l m n o p q r
  have p235 := fun a b c d e u5 g h i j k l m n o p q => p163 (fun z => p234 a b c d e u5 g h i j k z l m n o p q)
  have p236 := fun a b c d e u5 g h i j k l m n o p => p235 a (fun z => p195 z) b c d e u5 g h i j k l m n o p
  have p237 := fun a b c d e u5 g h i j k l m n o => p236 a b c d e u5 (fun z => p176 z) g h i j k l m n o
  have p238 := fun a b c d e u5 g h i j k l m n => p237 (fun z => p191 z) a b c d e u5 g h i j k l m n
  have p239 := fun a b c d e u5 g h i j k l m => p142 (fun z => p238 a b c d e z u5 g h i j k l m)
  have p240 := fun a b c d e u5 g h i j k l => p186 (fun z => p239 a b c d e u5 g z h i j k l)
  have p241 := fun a b c d e u5 g h i j k => p240 a b c d e u5 g (fun z => p146 z) h i j k
  have p242 := fun a b c d e u5 g h i j => p241 a b c d e u5 g h i (fun z => p143 z) j
  have p243 := fun a b c d e u5 g h i => p242 a b (fun z => p148 z) c d e u5 g h i
  have p244 := fun a b c d e u5 g h => p243 a (fun z => p144 z) b c d e u5 g h
  have p245 := fun a b c d e u5 g => p244 a b c d e u5 g (fun z => p178 z)
  have p246 := fun a b c d e u5 => p245 a b (fun z => p149 z) c d e u5
  have p247 := fun a b c d e => p246 a (fun z => p194 z) b c d e
  have p248 := fun a b c d => p247 a b (fun z => p151 z) c d
  have p249 := fun a b c => p248 a (fun z => p145 z) b c
  have p250 := fun a b c d e u5 g => p119 a (fun z => p75 z b c u5) d e g
  have p251 := fun a b c d e u5 g h i => p250 a b (fun z => p97 a z c u5 g) d e h i
  have p252 := fun a b c d e u5 g h i j k => p251 a b c d u5 g h k (fun z => p18 e i j z)
  have p253 := fun a b c d e u5 g h i j => p252 a b c d e u5 g h i j (fun z => p17 h i j z)
  have p254 := fun a b c d e u5 g h i j k => p27 b d (fun z => p253 a c e u5 g h i z j k)
  have p255 := fun a b c d e u5 g h i j k l => p71 b d (fun z => p254 a b c d e u5 g h i z k) j l
  have p256 := fun a b c d e u5 g h i j k => p255 a (fun z => p157 z b) b c d e u5 g h i j k
  have p257 := fun a b c d e u5 g h i j => p256 a b c d e u5 g h i j (fun z => p19 b z)
  have p258 := fun a b c d e u5 g h i j => p249 (fun z => p257 a z b c d e u5 h i j) u5 g
  have p259 := fun a b c d e u5 g h i j k l => p10 b e u5 h j (fun z => p258 a c d g h i j k l z)
  have p260 := fun a b c d e u5 g h i j k => p259 (fun z => p170 z) a b c d e u5 g h i j k
  have p261 := fun a b c d e u5 g h i j => p163 (fun z => p260 a b c d e z u5 g h i j)
  have p262 := fun a b c d e u5 g h i => p261 a b (fun z => p147 z) c d e u5 g h i
  have p263 := fun a b c d e u5 g h => p262 a b c d e u5 g (fun z => p143 z) h
  have p264 := fun a b c d e u5 g => p186 (fun z => p263 a b c d z e u5 g)
  have p265 := fun a b c d e u5 => p142 (fun z => p264 a z b c d e u5)
  have p266 := fun a b c d e => p265 a b c d e (fun z => p173 z)
  have p267 := fun a b c d => p266 (fun z => p194 z) a b c d
  have p268 := fun a b c => p267 a (fun z => p151 z) b c
  have p269 := fun a b => p268 (fun z => p145 z) a b
  have p270 := fun a b c d e u5 g h i j k l m n => p96 a b d e u5 (fun z => p12 c z g h) i j k l m n
  have p271 := fun a b c d e u5 g h i j k l m => p270 a (fun z => p3 z b c u5) b c d e u5 g h i j k l m
  have p272 := fun a b c d e u5 g h i j k l => p271 (fun z => p4 z a b e) a b c d e u5 g h i j k l
  have p273 := fun a b c d e u5 g h i j k l m => p25 (fun z => p272 a b c d e u5 z g h i j m) k l
  have p274 := fun a b c d e u5 g h i j k l => p273 a b c (fun z => p14 z d e g) d e u5 g h i j k l
  have p275 := fun a b c d e u5 g h i j k l => p274 a b c d e u5 g h i j k (fun z => p53 z l)
  have p276 := fun a b c d e u5 g h i j k l m n o p => p79 a (fun z => p275 z b d e u5 g h i j n o p) b c k l m
  have p277 := fun a b c d e u5 g h i j k l m n o p => p84 c e (fun z => p276 a b c d u5 g z h i j k l m n o p) h k l m
  have p278 := fun a b c d e u5 g h i j k l m n o p => p277 a b c d e u5 g h i j k l m n (fun z => p160 b e k l m z o) p
  have p279 := fun a b c d e u5 g h i j k l m n o => p82 c e (fun z => p278 a b c d e u5 z g h i j k l m n o) g j k l
  have p280 := fun a b c d e u5 g h i j k l m n => p80 j k l (fun z => p279 a b c d e u5 g h i j k l m n z)
  have p281 := fun a b c d e u5 g h i j k l m => p26 (fun z => p280 a b c d e u5 z g h i j k l m) l m
  have p282 := fun a b c d e u5 g h i j k l m n => p281 a b (fun z => p93 z k l m n) c d e u5 g h i j m n
  have p283 := fun a b c d e u5 g h i j k l m => p282 a b c d e u5 g h (fun z => p161 e z) i j k l m
  have p284 := fun a b c d e u5 g h i j k l m => p24 (fun z => p283 a b c d z e u5 g h i j k m) k l
  have p285 := fun a b c d e u5 g h i j k l => p284 a b c d e u5 g h i j k (fun z => p269 z l) l
  have p286 := fun a b c d e u5 g h i j k => p285 a b (fun z => p152 z) c d e u5 g h i j k
  have p287 := fun a b c d e u5 g h i j => p188 (fun z => p286 a z b c d e u5 g h i j)
  have p288 := fun a b c d e u5 g h i => p190 (fun z => p287 a b c z d e u5 g h i)
  have p289 := fun a b c d e u5 g h => p288 a b (fun z => p153 z) c d e u5 g h
  have p290 := fun a b c d e u5 g => p142 (fun z => p289 a b c d e u5 z g)
  have p291 := fun a b c d e u5 => p290 a b c (fun z => p202 z) d e u5
  have p292 := fun a b c d e => p291 (fun z => p191 z) a b c d e
  have p293 := fun a b c d => p292 (fun z => p195 z) a b c d
  have p294 := fun a b c => p293 a b (fun z => p176 z) c
  have p295 := fun a b => p294 a (fun z => p194 z) b
  have p296 := fun a b c d e u5 g h i => p23 (fun z => p90 a b c z d e u5 h i) g h
  have p297 := fun a b c d e u5 g h i j => p296 a b c d e u5 g h (fun z => p63 h i j z)
  have p298 := fun a b c d e u5 g h i j k l => p297 a b c e u5 g (fun z => p97 d z i j k) h k l
  have p299 := fun a b c d e u5 g h i j k l m n o p => p62 h i j k (fun z => p298 a b c d e u5 g l m n z p) o
  have p300 := fun a b c d e u5 g h i j k l m n o p => p295 (fun z => p299 a b c d e u5 g z h i j k l n o p) m
  have p301 := fun a b c d e u5 g h i j k l m n o p => p24 (fun z => p300 a b c d e z u5 g h i j k m n o p) j l
  have p302 := fun a b c d e u5 g h i j k l m n o => p301 a b c d e u5 g h i j k (fun z => p269 z l) l m n o
  have p303 := fun a b c d e u5 g h i j k l m n o p => p302 a b (fun z => p93 z h j k m) c d e u5 g i k l m n o p
  have p304 := fun a b c d e u5 g h i j k l m n o p q r => p10 h m n o p (fun z => p303 a b c d e u5 g h i j k l p q r z)
  have p305 := fun a b c d e u5 g h i j k l m n o p q => p26 (fun z => p304 a b c d z e u5 g h i j k l m n o p q) j o
  have p306 := fun a b c d e u5 g h i j k l m n o p => p305 a b c (fun z => p195 z) d e u5 g h i j k l m n o p
  have p307 := fun a b c d e u5 g h i j k l m n o => p188 (fun z => p306 a z b c d e u5 g h i j k l m n o)
  have p308 := fun a b c d e u5 g h i j k l m n => p307 (fun z => p191 z) a b c d e u5 g h i j k l m n
  have p309 := fun a b c d e u5 g h i j k l m => p142 (fun z => p308 a b c d e u5 z g h i j k l m)
  have p310 := fun a b c d e u5 g h i j k l => p309 a b c d e u5 (fun z => p147 z) g h i j k l
  have p311 := fun a b c d e u5 g h i j k => p310 (fun z => p170 z) a b c d e u5 g h i j k
  have p312 := fun a b c d e u5 g h i j => p311 a b c d e u5 g h i (fun z => p143 z) j
  have p313 := fun a b c d e u5 g h i => p312 a (fun z => p148 z) b c d e u5 g h i
  have p314 := fun a b c d e u5 g h => p313 (fun z => p144 z) a b c d e u5 g h
  have p315 := fun a b c d e u5 g => p314 a b c d e u5 g (fun z => p178 z)
  have p316 := fun a b c d e u5 => p315 a (fun z => p149 z) b c d e u5
  have p317 := fun a b c d e => p316 (fun z => p194 z) a b c d e
  have p318 := fun a b c d => p317 (fun z => p176 z) a b c d
  have p319 := fun a b c => p318 (fun z => p145 z) a b c
  have p320 := fun a b => p319 (fun z => p151 z) a b
  have p321 := fun a => p186 (fun z => p320 z a)
  have p322 := fun a b c => p70 (fun z => p164 z) a b c
  have p323 := fun a b => p142 (fun z => p322 z a b)
  have p324 := fun a => p321 (fun z => p323 z a)
  have p325 := fun a b c => p142 (fun z => p89 a b z c)
  have p326 := fun a b => p325 (fun z => p164 z) a b
  have p327 := fun a => p321 (fun z => p326 a z)
  have p328 := fun a b c => p142 (fun z => p107 a z b c)
  have p329 := fun a b => p328 a b (fun z => p178 z)
  have p330 := fun a => p321 (fun z => p329 a z)
  have p331 := fun a b c d e u5 g h i j k l m n o => p76 (fun z => p108 a b z c d e u5 g h i m o) i j k l n
  have p332 := fun a b c d e u5 g h i j k l m n o => p331 a b c d e g h (fun z => p100 c d e u5 z i j) i j k l m n o
  have p333 := fun a b c d e u5 g h i j k l m n o => p332 a b c d e u5 g h i k l m (fun z => p113 e u5 j k z) n o
  have p334 := fun a b c d e u5 g h i j k l m n o p => p30 c k (fun z => p333 a b d e u5 g h i j l m n o z p)
  have p335 := fun a b c d e u5 g h i j k l m n o p => p334 a c d e u5 g (fun z => p2 b z) h i j k l m n o p
  have p336 := fun a b c d e u5 g h i j k l m n o p => p335 a b c d e u5 g h i j k l m n o (fun z => p51 z p)
  have p337 := fun a b c d e u5 g h i j k l m n o p q r s t => p336 a b c (fun z => p83 d e u5 g h z) i j k l m n o p q r s t
  have p338 := fun a b c d e u5 g h i j k l m n o p q r s t u v => p79 a (fun z => p337 a z c d e u5 h i k l m n o p q r s t u v) b c g i j
  have p339 := fun a b c d e u5 g h i j k l m n o p q r s t u => p80 g i j (fun z => p338 a b c d e u5 g h i j k l m n o p q r s t u z)
  have p340 := fun a b c d e u5 g h i j k l m n o p q r s t u v => p339 a b c d (fun z => p16 e z h j) u5 g h i k l m n o p q r s t u v
  have p341 := fun a b c d e u5 g h i j k l m n o p q r s t u => p340 a b c d e u5 g h (fun z => p157 e z) i j k l m n o p q r s t u
  have p342 := fun a b c d e u5 g h i j k l m n o p q r s t u => p27 (fun z => p341 a b c d z e u5 g h i j k l m n o p q r s u) p t
  have p343 := fun a b c d e u5 g h i j k l m n o p q r s t u v => p342 a b c e u5 g h i j k l m n o p q r s t (fun z => p155 d n s z v) u
  have p344 := fun a b c d e u5 g h i j k l m n o p q r s t u => p92 (fun z => p343 a b c d e u5 g h z i j k l m n o p q r s t u) p r s
  have p345 := fun a b c d e u5 g h i j k l m n o p q r s t u => p24 u5 q (fun z => p344 a b c d e g h i j k l m n o p q r z s t u)
  have p346 := fun a b c d e u5 g h i j k l m n o p q r s t => p345 a b (fun z => p106 z e) c d e u5 g h i j k l m n o p q r s t
  have p347 := fun a b c d e u5 g h i j k l m n o p q r s => p346 a b c d e u5 g h i j k (fun z => p149 z) l m n o p q r s
  have p348 := fun a b c d e u5 g h i j k l m n o p q r => p347 a b c d e u5 g h i j k l (fun z => p154 z) m n o p q r
  have p349 := fun a b c d e u5 g h i j k l m n o p q => p348 a b c d e u5 g h i j k l (fun z => p171 z) m n o p q
  have p350 := fun a b c d e u5 g h i j k l m n o p => p349 a b c d e u5 g h i j (fun z => p148 z) k l m n o p
  have p351 := fun a b c d e u5 g h i j k l m n o => p350 (fun z => p191 z) a b c d e u5 g h i j k l m n o
  have p352 := fun a b c d e u5 g h i j k l m n => p351 a b c d e u5 g h i (fun z => p176 z) j k l m n
  have p353 := fun a b c d e u5 g h i j k l m => p352 a b c d e u5 g h (fun z => p144 z) i j k l m
  have p354 := fun a b c d e u5 g h i j k l => p353 a b c d e u5 g h i j k (fun z => p173 z) l
  have p355 := fun a b c d e u5 g h i j k => p321 (fun z => p354 a b c d e u5 g h i j z k)
  have p356 := fun a b c d e u5 g h i j => p355 a b c d e u5 g h i (fun z => p147 z) j
  have p357 := fun a b c d e u5 g h i => p142 (fun z => p356 a b c d e u5 g h z i)
  have p358 := fun a b c d e u5 g h => p327 (fun z => p357 a b c d e u5 z g h)
  have p359 := fun a b c d e u5 g => p358 a b (fun z => p195 z) c d e u5 g
  have p360 := fun a b c d e u5 => p190 (fun z => p359 a b c z d e u5)
  have p361 := fun a b c d e => p360 a b c d (fun z => p202 z) e
  have p362 := fun a b c d => p361 a b c (fun z => p330 z) d
  have p363 := fun a b c => p188 (fun z => p362 z a b c)
  have p364 := fun a b => p363 (fun z => p170 z) a b
  have p365 := fun a => p364 a (fun z => p324 z)
  have p366 := fun a => p365 (fun z => p11 z a)
  have p367 := fun a => p365 (fun z => p161 z a)
  have p368 := fun a b c => p80 a b (fun z => p202 z) c
  have p369 := fun a b => p368 (fun z => p330 z) a b
  have p370 := fun a => p369 (fun z => p367 z) a
  have p371 := fun a b c => p81 (fun z => p330 z) a b c
  have p372 := fun a b => p371 a (fun z => p202 z) b
  have p373 := fun a => p372 (fun z => p367 z) a
  have p374 := fun a => p370 (fun z => p41 a z)
  have p375 := fun a => p370 (fun z => p51 a z)
  have p376 := fun a => p373 (fun z => p52 a z)
  have p377 := fun a b c => p197 (fun z => p8 z a b c)
  have p378 := fun a b => p327 (fun z => p377 a b z)
  have p379 := fun a b c => p188 (fun z => p7 a b z c)
  have p380 := fun a b c d => p188 (fun z => p78 a b z c d)
  have p381 := fun a b c => p380 a b c (fun z => p375 z)
  have p382 := fun a b => p381 (fun z => p191 z) a b
  have p383 := fun a b c d e u5 => p1 a b c d e (fun z => p195 z) u5
  have p384 := fun a b c d e => p383 a (fun z => p191 z) b c d e
  have p385 := fun a b c d => p197 (fun z => p384 a z b c d)
  have p386 := fun a b c => p385 a b c (fun z => p374 z)
  have p387 := fun a b c d e => p327 (fun z => p74 a b c d z e)
  have p388 := fun a b c d => p387 a b c d (fun z => p376 z)
  have p389 := fun a b c => p388 a (fun z => p195 z) b c
  have p390 := fun a b => p389 a b (fun z => p330 z)
  have p391 := fun a b c d e => p327 (fun z => p58 a b c z d e)
  have p392 := fun a b c d => p391 a b c d (fun z => p376 z)
  have p393 := fun a b c => p190 (fun z => p392 a b z c)
  have p394 := fun a b => p393 a (fun z => p195 z) b
  have p395 := fun a b c d e => p59 a b c d e (fun z => p375 z)
  have p396 := fun a b c d => p395 (fun z => p191 z) a b c d
  have p397 := fun a b c => p188 (fun z => p396 z a b c)
  have p398 := fun a b => p365 (fun z => p397 a b z)
  have p399 := fun a b => p142 (fun z => p21 a b z)
  have p400 := fun a b c d e u5 => p85 a b c d e u5 (fun z => p202 z)
  have p401 := fun a b c d e => p400 a b c d (fun z => p330 z) e
  have p402 := fun a b c d => p401 a b c d (fun z => p367 z)
  have p403 := fun a b c d e u5 g => p115 a (fun z => p152 z) b c d e u5 g
  have p404 := fun a b c d e u5 => p403 a b c d e (fun z => p153 z) u5
  have p405 := fun a b => p142 (fun z => p23 a b z)
  have p406 := fun a b c d e => p163 (fun z => p69 a b c d z e)
  have p407 := fun a b c d => p406 a (fun z => p148 z) b c d
  have p408 := fun a b c => p407 a (fun z => p149 z) b c
  have p409 := fun a b => p408 a b (fun z => p366 z)
  have p410 := fun a b c d e u5 g => p188 (fun z => p87 a z b c d e u5 g)
  have p411 := fun a b c d e u5 => p410 a b c d e u5 (fun z => p202 z)
  have p412 := fun a b c d e => p327 (fun z => p411 a b c d z e)
  have p413 := fun a b c d => p412 a b c d (fun z => p367 z)
  have p414 := fun a b c => p413 a b c (fun z => p330 z)
  have p415 := fun a b => p197 (fun z => p414 z a b)
  have p416 := fun a b c d e u5 g => p404 (fun z => p5 a b z u5) c d e u5 g
  have p417 := fun a b c d e u5 => p416 a b c (fun z => p35 a z e) d e u5
  have p418 := fun a b c d e u5 => p417 a b c (fun z => p36 z d e) e u5
  have p419 := fun a b c d e u5 => p418 a b (fun z => p34 z c e) c d u5
  have p420 := fun a b c d e u5 g => p386 (fun z => p419 z a d e u5 g) b c
  have p421 := fun a b c d e u5 => p420 a b c d e u5 (fun z => p394 c z)
  have p422 := fun a b c d e => p390 c (fun z => p421 a b c d e z)
  have p423 := fun a b c d e => p402 b c (fun z => p422 a b c d z) e
  have p424 := fun a b c d => p415 (fun z => p423 a b c z d) d
  have p425 := fun a b c => p424 a b (fun z => p378 z c) c
  have p426 := fun a b c => p409 (fun z => p425 a b z) c
  have p427 := fun a b c => p405 c (fun z => p426 a b z)
  have p428 := fun a b => p427 a b (fun z => p398 b z)
  have p429 := fun a => p382 (fun z => p428 z a) a
  have p430 := fun a => p429 (fun z => p6 z a)
  exact ⟨p136, p345, p135, p305, p168, p137, p132, p166, p158, p189, p140, p169, p134, p129, p138, p141, p139, p87, p85, p94, p105, p416, p131, p162, p65, p133, p69, p74, p191, p58, p59, p383, p99, p64, p128, p130, p104, p156, p50, p78, p56, p68, p116, p61, p49, p98, p117, p60, p66, p70, p88, p89, p91, p107, p118, p95, p103, p114, p55, p127, p72, p102, p40, p120, p167, p34, p36, p46, p47, p377, p35, p379, p109, p123, p125, p126, p187, p399, p405, p37, p38, p39, p43, p44, p45, p106, p110, p124, p196, p31, p32, p33, p42, p67, p111, p112, p366, p374, p375, p376, p164, p195, p430⟩
#print axioms Join42241
