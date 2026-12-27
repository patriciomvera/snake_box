import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2438344 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080995317913600174) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (node (lf 106115557187741) (lf 139653681234026) (lf 106115557187741) (lf 106115557187741)) (lf 66526426882121)) (node (node (lf 9961593105864873607174) (lf 1153061708313116862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 10200743943) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389089) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 3195163) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 139648178307096) (lf 35737416622121) (lf 35737416622121)) (lf 114912455598217) (lf 123710025113761)) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542169) (lf 12885737536) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 59930564976683))) (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 136903762043081)) (node (node (lf 1204243) (lf 141303419248833) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 14630838362) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 69825498701911)) (node (node (lf 84628054252196339615170568) (lf 3326247) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7084346957107568115856) (lf 139649252048936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 6375612447) (lf 3490135) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 14363033686) (lf 136902151184567) (lf 136902151184567)) (lf 114912858317001) (lf 62129722712165))) (node (node (node (lf 1122439) (lf 1745077) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 12080021509) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405495) (lf 52233044189211)) (node (node (lf 29139004465171) (lf 3482023) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992683) (lf 11274616849) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 140202833862871)) (node (node (lf 7969822186296669536392) (lf 3522869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 102266795671606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 6913024039)) (node (node (lf 14966841503) (lf 3408225) (lf 14966841503) (lf 14966841503)) (node (lf 34638576115739) (lf 136353804124246) (lf 34638576115739) (lf 34638576115739)) (lf 6107586579) (lf 130307900350637))) (node (node (node (lf 368669) (lf 1711436585126035516) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 15033475168) (lf 92919941079177) (lf 92919941079177)) (lf 7084410014100092207262) (lf 999920078253801626)) (node (node (lf 30238247673875) (lf 3293455) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468971) (lf 92369177608216) (lf 7449468971) (lf 7449468971)) (lf 98531217821732469624815622) (lf 9371950412022486253726)) (node (node (lf 120407194820755) (lf 3375425) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954168982) (lf 14228602938) (lf 104465954168982) (lf 104465954168982)) (lf 15906611405) (lf 6912811049)) (node (node (lf 123705863954585) (lf 3506539) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026805) (lf 138553498501216) (lf 35738222026805) (lf 35738222026805)) (lf 12617996333166656897094) (lf 69826438324327)))) (node (node (node (node (lf 286739) (lf 7584211025) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3506553) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 138555109113976) (lf 106115557138605) (lf 106115557138605)) (lf 53332287234073)) (node (node (lf 1433759) (lf 141304359002305) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 12080701492) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728433) (lf 123709890928797)) (node (node (lf 7895918115861830975622) (lf 3211553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 105564391079976) (lf 62126769446957) (lf 62126769446957)) (lf 936859236700815496) (lf 123709622460577)) (node (node (lf 14832345243) (lf 3457359) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 138551351017536) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 13355938164705535475754))) (node (node (node (lf 172037) (lf 811059) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3506559) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956087) (lf 136904298930389)) (node (node (lf 5570207763) (lf 9482761497348356702400) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 15301927012) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 52232909938767)) (node (node (lf 101715094462613) (lf 3244331) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 109963242962996) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 106993846205060452603936802)) (node (node (lf 4228112407) (lf 3227993) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703145) (lf 1736806) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353743) (lf 68726792478765))) (node (node (node (lf 1122313) (lf 206716306915384) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 12482723845) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 52232909905995)) (node (node (lf 99516071190675) (lf 3227913) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 13422960712) (lf 15906250925) (lf 15906250925)) (lf 125908377215173) (lf 122610245099727)) (node (node (lf 50031738724379) (lf 3506487) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685090997) (lf 117659958689846) (lf 12685090997) (lf 12685090997)) (lf 6241755205) (lf 61029808365639)) (node (node (lf 53328528793625) (lf 3195235) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584825526706189451290) (lf 125358956118106) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 121510599237781) (lf 139104396091565))) (node (node (node (lf 1417361) (lf 2089087) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 1089638) (lf 101716705222821) (lf 101716705222821)) (lf 1581121) (lf 1810525)) (node (node (lf 47832447000599) (lf 3227925) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 105563317338136) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 981871590655615122) (lf 3547567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 12483084346) (lf 1515577) (lf 1515577)) (lf 5436465223) (lf 8121000009)) (node (node (lf 123708011454621) (lf 3211631) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860085) (lf 131956697071716) (lf 68723570860085) (lf 68723570860085)) (lf 12617996332616565440534) (lf 69826438291535)))) (node (node (node (node (lf 1204357) (lf 132507192107217) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 12691900403601495359512)) (node (node (lf 139273) (lf 141304358904033) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 12885426183) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 9298167940976811278492)) (node (node (lf 1253401) (lf 3424547) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 119858042454056) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (node (lf 66524279021593) (lf 123158724870216) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 130307900137643))) (node (node (node (lf 1220741) (lf 2040037) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 1089543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638576148511) (lf 123709622395033)) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 15704580202) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 101715094462601) (lf 3211569) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 123157382692916) (lf 3959840803) (lf 3959840803)) (lf 129207314800843) (lf 59930162520101)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184537) (lf 16913170556) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353737) (lf 68726792429645))) (node (node (node (lf 110512261243017) (lf 140754200232120) (lf 110512261243017) (lf 110512261243017)) (node (lf 819750800901554310) (lf 13422362629) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200686117023) (lf 12765570287955624935450)) (node (node (lf 99516339658901) (lf 3244301) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 15033573472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172896167501956) (lf 140202699612319)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930775) (lf 12214648886) (lf 34638441930775) (lf 34638441930775)) (lf 13758980293) (lf 8121016421)) (node (node (lf 53330676293661) (lf 3391845) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399583387) (lf 136354072559706) (lf 103916399583387) (lf 103916399583387)) (lf 121510330671253) (lf 9298226494919463764140))) (node (node (node (lf 918828892453732484) (lf 210015244501054) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 16107217008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738222010401) (lf 68725987057741)) (node (node (lf 84023517438318590189256710) (lf 3227927) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 119856968712216) (lf 11745452199) (lf 11745452199)) (lf 5436416071) (lf 53332555800657)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (lf 6375989323) (lf 8121098281)) (node (node (lf 8265006124671624773776) (lf 3457393) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977629) (lf 15704342630) (lf 35738221977629) (lf 35738221977629)) (lf 122060287959190) (lf 132507192090831)))) (node (node (node (node (lf 1335431) (lf 141303419347121) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 119311441764505)) (node (node (lf 1187977) (lf 141304224555201) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 1736711) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 53332690034775)) (node (node (lf 48932092846103) (lf 3309861) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751766697) (lf 128654135607336) (lf 106114751766697) (lf 106114751766697)) (lf 58829174300739) (lf 7181475939)) (node (node (lf 1302559) (lf 3342675) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (lf 62128917192783) (lf 1071986469458493610))) (node (node (node (lf 73735) (lf 2072789) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 10200743941) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 9150593986187708924056)) (node (node (lf 10403111059) (lf 3326211) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 16644104312) (lf 7315234853) (lf 7315234853)) (lf 11953940559313576148996) (lf 123710025195727)) (node (node (lf 101715631349897) (lf 3391797) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661834789) (lf 131953475846196) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 130307497435301)) (node (node (lf 12819095707) (lf 3342685) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594008) (lf 125358687682646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 6107619411) (lf 139104396091627))) (node (node (node (lf 237585) (lf 208915598770236) (lf 237585) (lf 237585)) (node (lf 2751766537) (lf 14362001413) (lf 2751766537) (lf 2751766537)) (lf 140200551866543) (lf 122610379350171)) (node (node (lf 7822230218758660702340) (lf 3162383) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228259887) (lf 1187942) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 102814874558611) (lf 3211583) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437233557518980268054) (lf 138550679928886) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832771277) (lf 7584145481)) (node (node (lf 87046201075363972919820304) (lf 3309929) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 855787295844155546) (lf 15033221216) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 69826572574827))) (node (node (node (lf 253959) (lf 140203773386943) (lf 253959) (lf 253959)) (node (lf 828759099802173576) (lf 16912523388) (lf 828759099802173576) (lf 828759099802173576)) (lf 11806208975238779502624) (lf 123709890977997)) (node (node (lf 100615985504407) (lf 3408153) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 128653061865496) (lf 16040452263) (lf 16040452263)) (lf 110514274869385) (lf 12986944728738600517664)) (node (node (lf 4093911069) (lf 3211591) (lf 4093911069) (lf 4093911069)) (node (lf 31339772715033) (lf 117660629778496) (lf 31339772715033) (lf 31339772715033)) (lf 7449862223) (lf 1925227)) (node (node (lf 2617548835) (lf 3424627) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 17046683750) (lf 68723570810925) (lf 68723570810925)) (lf 1777753) (lf 140203773485263))))) (node (node (node (node (node (lf 155655) (lf 1144046262788145326) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 3424633) (lf 6644097059) (lf 6644097059)) (node (lf 139101174472891) (lf 136355548954736) (lf 139101174472891) (lf 139101174472891)) (lf 48934106505241)) (node (node (lf 1302663) (lf 140203706269886) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 10201653272) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744825) (lf 139103053766861)) (node (node (lf 118209782145171) (lf 3244315) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 98967321215016) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013001) (lf 141302345490593)) (node (node (lf 10805813403) (lf 3260747) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023605) (lf 128655746220096) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 61030076801067))) (node (node (node (lf 873787397950718084) (lf 1153054011731607728) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 119311441666201)) (node (node (lf 1543675923) (lf 9482770506747171700960) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 15033171975) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 53332690001951)) (node (node (lf 84628054252200188107210760) (lf 3457321) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497287824) (lf 100067638165556) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416455883) (lf 6913024035)) (node (node (lf 2080595991) (lf 3539287) (lf 2080595991) (lf 2080595991)) (node (lf 101717107875993) (lf 14631469146) (lf 101717107875993) (lf 101717107875993)) (lf 132505178595533) (lf 68727060930667))) (node (node (node (lf 1237127) (lf 1135043460841767092) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 12080685108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405487) (lf 51133398278219)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 12080783412) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 3359031) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 105565330604086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 7449927751)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455804051498) (lf 138552827412566) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12470404365078690807826) (lf 132507057823949))) (node (node (node (lf 630813) (lf 141304224653533) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 15301640197) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751483038) (lf 122060556427418)) (node (node (lf 47830433718291) (lf 3326223) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 98966247473176) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 1843297)) (node (node (lf 120409073901723) (lf 3408193) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167352037526) (lf 117660227125306) (lf 101167352037526) (lf 101167352037526)) (lf 8707854109071898132676) (lf 8121098341)) (node (node (lf 123708011454623) (lf 3195245) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311931) (lf 139653010145376) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656897046) (lf 61030076833871)))) (node (node (node (node (lf 548883) (lf 7583965233) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138589) (lf 139654620758136) (lf 106115557138589) (lf 106115557138589)) (lf 66526963769369)) (node (node (lf 1695903) (lf 141304358969585) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 12214255623) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728417) (lf 139103322218701)) (node (node (lf 7896026202252887867526) (lf 3277089) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62126769446953) (lf 109962437656616) (lf 62126769446953) (lf 62126769446953)) (lf 972888033719779464) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 3490127) (lf 10805813397) (lf 10805813397)) (node (lf 35737953443865) (lf 139650862661696) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 13355938164705535279146))) (node (node (node (lf 303109) (lf 679987) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 3539327) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 123709622493337)) (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 835591) (lf 3288703019) (lf 3288703019)) (lf 97322144410151951708749891) (lf 69825364451415)) (node (node (lf 88520954929289) (lf 3260715) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187603) (lf 14228553780) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 1876069)) (node (node (lf 6375596055) (lf 3359067) (lf 6375596055) (lf 6375596055)) (node (lf 101716973658265) (lf 15705210986) (lf 101716973658265) (lf 101716973658265)) (lf 123709085556937) (lf 68727060930661))) (node (node (node (lf 40134926082057) (lf 17249018073) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 12483338298) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 52232909905947)) (node (node (lf 117108257235091) (lf 3293449) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 1736721) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 140202699612375)) (node (node (lf 50031738740763) (lf 3522871) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148056213) (lf 119858981978166) (lf 12148056213) (lf 12148056213)) (lf 7315628109) (lf 61029808365607)) (node (node (lf 53330676293663) (lf 3260771) (lf 53330676293663) (lf 53330676293663)) (node (lf 11584834533905444192282) (lf 14630568026) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14564368581) (lf 9298240007368016167116))) (node (node (node (lf 1417373) (lf 69826438225983) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 15704342533) (lf 97318121808009) (lf 97318121808009)) (lf 35738356260921) (lf 68725987057755)) (node (node (lf 47832446984211) (lf 3277077) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 109961363914776) (lf 11879702695) (lf 11879702695)) (lf 927851487757353094) (lf 53332690018385)) (node (node (lf 981886983952621714) (lf 3490115) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953558581) (lf 128655343566906) (lf 35737953558581) (lf 35737953558581)) (lf 6376005711) (lf 8120999977)) (node (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860077) (lf 136354743648356) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881943) (lf 69826438291503)))) (node (node (node (node (lf 1335429) (lf 141303419363537) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3391869) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 123709622509781)) (node (node (lf 270353) (lf 141304358904001) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 12886007872) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 9298154428528259072156)) (node (node (lf 18143619768341) (lf 3178789) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783081) (lf 123156577386536) (lf 106114751783081) (lf 106114751783081)) (lf 50032947060803) (lf 9445746397715736690848)) (node (node (lf 14832345237) (lf 3162451) (lf 14832345237) (lf 14832345237)) (node (lf 94300641436780481776779288) (lf 125357748158536) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1712209) (lf 131407411765419))) (node (node (node (lf 1351813) (lf 2040021) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 139269) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705591) (lf 136904298930329)) (node (node (lf 5570256915) (lf 3227907) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 16107044871) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 119307280507017) (lf 3244337) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959840787) (lf 125356405981236) (lf 3959840787) (lf 3959840787)) (lf 129207314768067) (lf 7315693605)) (node (node (lf 12819112095) (lf 3178845) (lf 12819112095) (lf 12819112095)) (node (lf 136901614182553) (lf 17047388286) (lf 136901614182553) (lf 136901614182553)) (lf 8265082710607389065360) (lf 68726792429613))) (node (node (node (lf 6198790635083801870468) (lf 2072701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 13422862408) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 12765561280206010400794)) (node (node (lf 117108525703317) (lf 3260685) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 15301640209) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 140202699579599)) (node (node (lf 87421711769747) (lf 3440955) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772698647) (lf 128655075131446) (lf 31339772698647) (lf 31339772698647)) (lf 14832738507) (lf 6913040457)) (node (node (lf 53330676293657) (lf 3424613) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 14832803989) (lf 9298240007367613317292))) (node (node (node (lf 253969) (lf 1720444884026638398) (lf 253969) (lf 253969)) (node (lf 828759099802173604) (lf 16643981317) (lf 828759099802173604) (lf 828759099802173604)) (lf 35738221944865) (lf 68725987057693)) (node (node (lf 84023517546408279781031942) (lf 3277079) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 123155503644696) (lf 12819226795) (lf 12819226795)) (lf 5973286921) (lf 53332555800609)) (node (node (lf 4093878299) (lf 3227973) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558569) (lf 139650460008506) (lf 35737953558569) (lf 35737953558569)) (lf 7449731147) (lf 7583899689)) (node (node (lf 8265006124671624741008) (lf 3482023) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723839311925) (lf 16107044966) (lf 68723839311925) (lf 68723839311925)) (lf 118761685827734) (lf 132507192090799)))) (node (node (node (node (lf 1597575) (lf 1153054011731837136) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3506557) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 123709622509769)) (node (node (lf 1319057) (lf 141303956250849) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 1736839) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 53332690034767)) (node (node (lf 48930482233365) (lf 3162407) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030833321) (lf 131952670539816) (lf 132503030833321) (lf 132503030833321)) (lf 58829979639883) (lf 6778806339)) (node (node (lf 2214846491) (lf 3359063) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297269) (lf 136352864600136) (lf 136901614297269) (lf 136901614297269)) (lf 53331750395977) (lf 129758144315562))) (node (node (node (lf 188423) (lf 2072757) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 10201636888) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 1794139)) (node (node (lf 84672462880915) (lf 3350935) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 16912539772) (lf 7315365933) (lf 7315365933)) (lf 11953940561512800755716) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286629) (lf 136351522422836) (lf 33538930286629) (lf 33538930286629)) (lf 1679437) (lf 15369543845)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405299277976) (lf 14362132566) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5839151171) (lf 132507057873101))) (node (node (node (lf 368657) (lf 208915598639164) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 14362386518) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866527) (lf 121510733373595)) (node (node (lf 7822230220957683957892) (lf 3211535) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 15704342545) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 9371954918371161194654)) (node (node (lf 120407060603027) (lf 3277119) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 7584145449)) (node (node (lf 88521357631641) (lf 3359083) (lf 88521357631641) (lf 88521357631641)) (node (lf 103366643761306) (lf 128657893703776) (lf 103366643761306) (lf 103366643761306)) (lf 52232641470535) (lf 69826572574823))) (node (node (node (lf 385055) (lf 140754603065566) (lf 385055) (lf 385055)) (node (lf 828759099802157192) (lf 17046683653) (lf 828759099802157192) (lf 828759099802157192)) (lf 11806208975238511067168) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 3424537) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 131951596797976) (lf 16040583343) (lf 16040583343)) (lf 119311039013063) (lf 12986944728738600452128)) (node (node (lf 6241394717) (lf 3227975) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136297) (lf 119859653066816) (lf 66524279136297) (lf 66524279136297)) (lf 100949364644900102929465414) (lf 61030211084331)) (node (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810909) (lf 131957099724906) (lf 68723570810909) (lf 68723570810909)) (lf 53332287348809) (lf 140203773485231))))) (node (node (node (node (node (lf 286727) (lf 1144045712696787118) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (node (lf 103916399665325) (lf 138554572243056) (lf 103916399665325) (lf 103916399665325)) (lf 66526426882073)) (node (node (lf 1433735) (lf 141304359002353) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 11274616839) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 139103053766813)) (node (node (lf 118209782210711) (lf 3277083) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 100066832859176) (lf 35737416605737) (lf 35737416605737)) (lf 972891882211819716) (lf 141302345474265)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 131954281152576) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 58830516477995))) (node (node (node (lf 1089541) (lf 1153054011597390000) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211759) (lf 136903762043033)) (node (node (lf 1812111379) (lf 9482770506747171700928) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 15033491552) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644359235) (lf 69825498701903)) (node (node (lf 84628054252200188107194376) (lf 3162411) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 7181459523)) (node (node (lf 4228112411) (lf 3178841) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297257) (lf 15034122336) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573321) (lf 68726792478821))) (node (node (node (lf 1368199) (lf 2039929) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 12214255621) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 51133398278171)) (node (node (lf 10182728842672787832836) (lf 3547567) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686309) (lf 12215001142) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 140202833862863)) (node (node (lf 7969822190145161560200) (lf 3408183) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 109963377180726) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 7449927719)) (node (node (lf 1318945) (lf 3490145) (lf 1318945) (lf 1318945)) (node (lf 11584834534455804051482) (lf 139652339056726) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510599237829) (lf 132507057823917))) (node (node (node (lf 630829) (lf 16980484317) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 15301910628) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588483047582) (lf 120960977551514)) (node (node (lf 30238650343447) (lf 3178773) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 100065759117336) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 53332690051161)) (node (node (lf 120409073868947) (lf 3440961) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552431766) (lf 123157785346106) (lf 855785096552431766) (lf 855785096552431766)) (lf 1695823) (lf 7584129097)) (node (node (lf 106113677893785) (lf 3309933) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504365) (lf 15301656676) (lf 33539064504365) (lf 33539064504365)) (lf 12617969311018801217558) (lf 69826438324303)))) (node (node (node (node (lf 548899) (lf 13577312605488510795824) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472877) (lf 139654889193596) (lf 139101174472877) (lf 139101174472877)) (lf 66526426767385)) (node (node (lf 1695919) (lf 141304358969569) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 12214919222) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695649) (lf 9298167940976811344076)) (node (node (lf 7896026205551489900678) (lf 3293473) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494582086001678942224) (lf 14228455464) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 972891882211819656) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3178833) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023593) (lf 14228717640) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 13355929156955920744490))) (node (node (node (lf 565253) (lf 203416228479026) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 57349) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 119311307448473)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 1106022) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 101715631349911) (lf 3309867) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 7315693667)) (node (node (lf 6375858207) (lf 3391835) (lf 6375858207) (lf 6375858207)) (node (lf 106115288604825) (lf 16107864176) (lf 106115288604825) (lf 106115288604825)) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 79791760533807327459983364) (lf 17249018041) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 12885426181) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200686117047) (lf 12765570287955625001034)) (node (node (lf 99516339626131) (lf 3178765) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 1736849) (lf 15906218149) (lf 15906218149)) (lf 7822338331541218279556) (lf 122610245099679)) (node (node (lf 50031738707987) (lf 3277113) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 123157516910646) (lf 846777897163456660) (lf 846777897163456660)) (lf 100344827939109294114947140) (lf 13208364209366475784230)) (node (node (lf 35736342732825) (lf 3309923) (lf 35736342732825) (lf 35736342732825)) (node (lf 105016045559979) (lf 128657491050586) (lf 105016045559979) (lf 105016045559979)) (lf 14564368533) (lf 9298240007368016167084))) (node (node (node (lf 1679517) (lf 210015244632158) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 15704563818) (lf 101716168319113) (lf 101716168319113)) (lf 35738356260897) (lf 68725718605901)) (node (node (lf 47832447049751) (lf 3162391) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 14228324376) (lf 12819243183) (lf 12819243183)) (lf 963883583311200390) (lf 53332690018337)) (node (node (lf 1286173) (lf 3539267) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 131953878499386) (lf 31339772813353) (lf 31339772813353)) (lf 7449747535) (lf 6778593321)) (node (node (lf 7084274890716363292816) (lf 3309935) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860061) (lf 138553766936676) (lf 68723570860061) (lf 68723570860061)) (lf 122609976533143) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1597573) (lf 141303419363505) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 3416479) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808194401632412) (lf 119311441764553)) (node (node (lf 401425) (lf 141304358772929) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 13422362631) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 9298167940976408625308)) (node (node (lf 31337759301653) (lf 3195173) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849705) (lf 125355600674856) (lf 132503030849705) (lf 132503030849705)) (lf 58829040083011) (lf 9445746396616225063072)) (node (node (lf 14832607389) (lf 3227987) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719541) (lf 13422608456) (lf 106115288719541) (lf 106115288719541)) (lf 53331750412365) (lf 130857723322570))) (node (node (node (lf 1613957) (lf 2039989) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 1187845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 136903761928345)) (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 16107233392) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 119309428007063) (lf 3309873) (lf 119309428007063) (lf 119309428007063)) (node (lf 1482805) (lf 12080431156) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 14966595743) (lf 3195229) (lf 14966595743) (lf 14966595743)) (node (lf 7084382990303170461848) (lf 119861129461846) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855378520966094717072) (lf 110016382146554406048989228))) (node (node (node (lf 7379382255801213173892) (lf 68726792364093) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 1736709) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 12765570287405265141786)) (node (node (lf 117110136316053) (lf 3293453) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 15302008932) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3506491) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947558) (lf 131953610063926) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906480331) (lf 6913040425)) (node (node (lf 87045020344130017658339344) (lf 3424615) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 104466222637226) (lf 139652607492186) (lf 104466222637226) (lf 104466222637226)) (lf 14295802005) (lf 1957999))) (node (node (node (lf 385041) (lf 1720444884026638398) (lf 385041) (lf 385041)) (node (lf 792726454291169416) (lf 16644087928) (lf 792726454291169416) (lf 792726454291169416)) (lf 11806208975238779568176) (lf 12839366271999406604316)) (node (node (lf 100615582834835) (lf 3293463) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 125354526933016) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3293509) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (lf 6375989319) (lf 8120770601)) (node (node (lf 8265006124671490523280) (lf 3359091) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723839311917) (lf 16643981414) (lf 68723839311917) (lf 68723839311917)) (lf 999917878962077846) (lf 140203907735759)))) (node (node (node (node (lf 1335443) (lf 1153054011731837104) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244535) (lf 136904298930391)) (node (node (lf 1450129) (lf 141303956250817) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 14362001415) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 69825498701915)) (node (node (lf 48932092846101) (lf 3211559) (lf 48932092846101) (lf 48932092846101)) (node (lf 132504104607917) (lf 136350717116456) (lf 132504104607917) (lf 132504104607917)) (lf 58829979607107) (lf 6778806307)) (node (node (lf 2214846487) (lf 3408215) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192781) (lf 130857655943338))) (node (node (node (lf 319495) (lf 1876181) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 11274616837) (lf 56628540203047) (lf 56628540203047)) (lf 96111964126363120197550110) (lf 52233044189267)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 17046757502) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3473717) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 138550545711156) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 129757741613220)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 128657222615126) (lf 1531963) (lf 1531963)) (lf 5839151123) (lf 132507057873069))) (node (node (node (lf 630801) (lf 1711436585126035516) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 14630821978) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 122610245001371)) (node (node (lf 7822230220957885309060) (lf 3244303) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3154468903) (lf 16643981329) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 9371954918371161129118)) (node (node (lf 120409073885339) (lf 3309887) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (lf 14832738501) (lf 8121016393)) (node (node (lf 106113677910173) (lf 3391851) (lf 106113677910173) (lf 106113677910173)) (node (lf 104466155389082) (lf 131956428636256) (lf 104466155389082) (lf 104466155389082)) (lf 52232641470487) (lf 69826572574799))) (node (node (node (lf 647199) (lf 140754603065534) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 17046741118) (lf 1400875) (lf 1400875)) (lf 11806208974138999439392) (lf 123709890977949)) (node (node (lf 118209782161559) (lf 3490073) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 136349643374616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 12986944728738332016672)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136281) (lf 123158187999296) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 59930565173323)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187765) (lf 136355146301546) (lf 106115557187765) (lf 106115557187765)) (lf 66526963769431) (lf 1144046262788374734))))) (node (node (node (node (node (lf 548871) (lf 1974385) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 3473785) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665309) (lf 139654083887216) (lf 103916399665309) (lf 103916399665309)) (lf 66526963769417)) (node (node (lf 1695879) (lf 141304359002337) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 11275395112) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 123709890928845)) (node (node (lf 6715326495144419672198) (lf 3178785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 102265856147496) (lf 62125695672361) (lf 62125695672361)) (lf 7969930299079227113608) (lf 123709890896033)) (node (node (lf 12684861595) (lf 3457357) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 136352327729216) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 13355938164705535475786))) (node (node (node (lf 73733) (lf 811091) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 3473791) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211743) (lf 123709622493385)) (node (node (lf 3422724115) (lf 9482770506747171569856) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 15301640199) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570650179) (lf 69825498701855)) (node (node (lf 88520954929301) (lf 3195179) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 7181459491)) (node (node (lf 6375596059) (lf 3211609) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297241) (lf 15302557796) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 68726792478797))) (node (node (node (lf 1630343) (lf 8120901689) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 12214902838) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117051) (lf 51133398212635)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 13422362641) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 140202833862815)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 14228570166) (lf 103916265447589) (lf 103916265447589)) (lf 7315529805) (lf 6912794663)) (node (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (node (lf 11584834534455803985946) (lf 123159932829786) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14832836821) (lf 139104396091597))) (node (node (node (lf 9887797121271134814212) (lf 1153060608667254972) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 835589) (lf 101716168335497) (lf 101716168335497)) (lf 9371806279240076607646) (lf 122060489179290)) (node (node (lf 47830836387863) (lf 3195157) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 53332690051153)) (node (node (lf 837756402579759250) (lf 3522881) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465886920854) (lf 125356808634426) (lf 104465886920854) (lf 104465886920854)) (lf 5436465227) (lf 7584129065)) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504349) (lf 128658162139236) (lf 33539064504349) (lf 33539064504349)) (lf 12617996333166656798742) (lf 69826438324271)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 3219847) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 12691792317210438467608)) (node (node (lf 927837191354318982) (lf 141304358969537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 12483354682) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 9298167940976811344028)) (node (node (lf 7896026205551422750854) (lf 3391779) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751783085) (lf 117659019165736) (lf 106114751783085) (lf 106114751783085)) (lf 972891882211803272) (lf 9445746397716005191840)) (node (node (lf 14832378013) (lf 3211601) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023577) (lf 117661166649416) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 13355938164155175485482))) (node (node (node (lf 1122437) (lf 2072825) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 1105925) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148527) (lf 136904298930377)) (node (node (lf 5570224147) (lf 3195139) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 15704342535) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 119307817394327) (lf 3178801) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405347) (lf 119858847760436) (lf 3691405347) (lf 3691405347)) (lf 129206509461699) (lf 6778806309)) (node (node (lf 10805829787) (lf 3440987) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184553) (lf 16644735096) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353741) (lf 68727060930605))) (node (node (node (lf 79791760605864921497911300) (lf 16711884985) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800968704134) (lf 12885991488) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200686117039) (lf 12765570287955625000986)) (node (node (lf 117108525670547) (lf 3195149) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 14630920282) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 140202699612367)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 7584145509)) (node (node (lf 53328528777241) (lf 3342691) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 131956025983066) (lf 105016045559963) (lf 105016045559963)) (lf 14832804037) (lf 9298240007368015970476))) (node (node (node (lf 1679533) (lf 210015244632126) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 16107044869) (lf 101716705222793) (lf 101716705222793)) (lf 35738356228129) (lf 68725718605853)) (node (node (lf 84022336846697872777953286) (lf 3211543) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 117657945423896) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 53332689952801)) (node (node (lf 2214830107) (lf 3178821) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (lf 5302214727) (lf 8121098313)) (node (node (lf 8264866511433774596240) (lf 3342703) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221977645) (lf 139653278580836) (lf 35738221977645) (lf 35738221977645)) (lf 122060287959238) (lf 140203907735787)))) (node (node (node (node (lf 1204359) (lf 141303419347153) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 3441021) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 136903762043093)) (node (node (lf 663569) (lf 141304224686273) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 13422878792) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 48930482233367) (lf 3227941) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607919) (lf 11275124776) (lf 132504104607919) (lf 132504104607919)) (lf 58829979623499) (lf 6913040483)) (node (node (lf 8117414157133615939732) (lf 3277139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974313) (lf 128656283091016) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412361) (lf 130857723322538))) (node (node (node (lf 1105927) (lf 2072805) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1089553) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 9150593986187843240088)) (node (node (lf 10403094675) (lf 3293443) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 16643981319) (lf 4094009381) (lf 4094009381)) (lf 11953832472922519257092) (lf 123710025195735)) (node (node (lf 101715094446217) (lf 3375413) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538930286643) (lf 128654940913716) (lf 33538930286643) (lf 33538930286643)) (lf 1053955576194228418) (lf 15906676933)) (node (node (lf 10671579287) (lf 3277149) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433594024) (lf 123159664394326) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855446076609906966672) (lf 132507057873125))) (node (node (node (lf 7379454313395251101828) (lf 208915598770268) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288670245) (lf 1736837) (lf 3288670245) (lf 3288670245)) (lf 140200551866551) (lf 122610379350219)) (node (node (lf 6641530511650192507012) (lf 3326221) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 835601) (lf 3288719399) (lf 3288719399)) (lf 56630151012419) (lf 9371954918371161194702)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947542) (lf 136351656640566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027432133) (lf 8121098343)) (node (node (lf 87046200935750735069642768) (lf 3457383) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 104466222637210) (lf 125359358771296) (lf 104466222637210) (lf 104466222637210)) (lf 990910679573102740) (lf 62129856929895))) (node (node (node (lf 647185) (lf 141304358756543) (lf 647185) (lf 647185)) (node (lf 828755251310133384) (lf 16912449541) (lf 828755251310133384) (lf 828755251310133384)) (lf 11806208975238779568160) (lf 123709890978005)) (node (node (lf 118207768879251) (lf 3375385) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 10201382936) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 12986944728738600517712)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023607) (lf 14228652096) (lf 66524816023607) (lf 66524816023607)) (lf 7449731143) (lf 13282196226605658701896)) (node (node (lf 1335331) (lf 3391859) (lf 1335331) (lf 1335331)) (node (lf 68723839311901) (lf 16912449638) (lf 68723839311901) (lf 68723839311901)) (lf 122060220711062) (lf 140203907735727)))) (node (node (node (node (lf 1597587) (lf 1085498367919390896) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244527) (lf 123709622509721)) (node (node (lf 1712273) (lf 141303956119745) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 14362402902) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 84628054252200188107210772) (lf 3227943) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607913) (lf 138549740404776) (lf 132504104607913) (lf 132504104607913)) (lf 12175256455500821782594) (lf 7181492323)) (node (node (lf 4228128799) (lf 3424599) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719513) (lf 139651399532616) (lf 106115288719513) (lf 106115288719513)) (lf 101553901283135817486237712) (lf 1941613))) (node (node (node (lf 581639) (lf 1876149) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 11275378728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251522628260181950494) (lf 52233044189259)) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 10201735192) (lf 11611234469) (lf 11611234469)) (lf 117111478853827) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3506485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 139650057355316) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 7449927779)) (node (node (lf 14966579351) (lf 3375457) (lf 14966579351) (lf 14966579351)) (node (lf 33539064487963) (lf 131955757547606) (lf 33539064487963) (lf 33539064487963)) (lf 6107586627) (lf 130307900350669))) (node (node (node (lf 237573) (lf 1711436585126035516) (lf 237573) (lf 237573)) (node (lf 101716168335525) (lf 15033171973) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 122060556427466)) (node (node (lf 1237015) (lf 3260687) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 16644186232) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 9371954918370892693662)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954168998) (lf 109963645616186) (lf 104465954168998) (lf 104465954168998)) (lf 15906480325) (lf 8121016361)) (node (node (lf 106113677910169) (lf 3457387) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (lf 47834326425623) (lf 69826572574767))) (node (node (node (lf 647215) (lf 140754602934462) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 1105937) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744829) (lf 121510733455565)) (node (node (lf 100615985488019) (lf 3162395) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 12986944727638820388896)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 125357211287616) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 59930565173291)) (node (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187757) (lf 138554169589866) (lf 106115557187757) (lf 106115557187757)) (lf 53332287348761) (lf 1144046262788374702))))))
set_option maxRecDepth 524288 in
private def p2438344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c5fa47c98b5e1f22206c40f081934ce1ce835e9a6321ec43f845118f934be3ad8bf49a5b15742664d2b97ae18745dc4d298aba133a693cbb90e9e2eea3b9c77316362c2c3ac8b168ee7349c3b9876117e5349e5cc875b172934966918b950eda2c5a691c7530eaa2c2a342c5f109f617da341c6850d0534862c4857d1045347e3fa85a710453466226887e9a1f0eb40f581429a0f18c43894cfb8c3217ca677c31f092533b61c18848998f2094177881a9967088c655c24504ed3276123836294f7091413c4a3388663442516ca6b0f4a298a4dec42910dd267e42b8923994e2842461c7ef18f52306350846c917b0fcc651446d885221c20ecca05133d0496510899a80bf32845398d1900bd0466040843d11be27ac4ad405f88da03a45228ca114e6039c08c80df137a293402f8a7b109211346658a41005600a40138a01140e282445e88c1118624e449188fd068a04941ef81c506c20d9c1ce8237147a096c17f87711956125a02fca4d0052009c4248a01141222f4461893911fa049402f8c9d1481017e42489ff118e287c526805f1466332c20d8d1103b2241c45688d9145926f66508a73023200ac0148849140222f449c8a55137a0d141f9883914ed32562d88c949957224c537446d81be04646508a7314b226f46638a4508da29341c48cb31272327664c8a491a2a0e7464e446d871200ac01480271092280450488bd118624e447e8345024a11b40e98cab14bd331e6508a730712046465bc02b00520c9465b4cbf91da28344834a2d945a299a2b5c56b1a0d28b6516841b06c20e5c65f4cc5875233124decca1198e29ca471c9bd1177020445d88e299c70fa41e24cd98b721a643274caf864a0d02528c4ad09d50466687811892c305941ee411994b23284539811912c2293251ac7c300e1258666c80df0c16297c3068a5114aa17e451a8a2f0be232342c586c3011e299c0128ce314de16c418b8751104a298c3e187c5195e07a40384119994229cc06f8a5919da29ec3058a5f0c1a294452a85f91a3e33bc53b80df19da29ec52a8119022e17e42f8869710e2287c463896108ee0fcc67d4d1f94b2037c51a8a2f083610a45228c8d0be20d9c2c586c314ce023c1248cbe9a3b1fa44364d1b9862216a3e4c7c310491f1e3e387c89a330e246634c31986224ea68bc7a50e69345622083609a27115c1eb4d118d4221c2687c605197523e60158029004e04941a28d0511f1343617b808e917f22fc4e14d0b8d4a342637e8d078ada21b266cc60b14be228466c4d05942a24e2681c61b0be1340635b85f093a328544e847c98f9201c267fc9c711f933f63f0874c99f721045204cf9928628844b04cf7917e280a67ac74510dd33ce49788ff941a23fa678ca03140a2592677c83914a933b63058a551992297a675c8710af221ba674c08102a2236c480ca0f1201339e2f0857710d9339618f849899c71d5c5334ce187c6216a66fc8c1124533764168937144227d266cccd914cd336e36485310ccd33663ab8a6e99af280466aca151425334e3358cd1917a284c42d4ccf8d3a21c2666c6970be1332e1ca83609993184c36085f0997f1d7c51e4c9d993a28f2516ca33145a21244ff88c7143e21c44378579197d331e5208a670ea220fc5314cab93fe231c50f8a550c2617c434b86c11955331618f849a99870e941b14cc18cee198a65fc7eb010132f64628940997732845394cb9863e09e265bc341196b24e4659c8bd19632804424440d881a01c2657ca35145e009430d85b11142208c3898715104a1afc36187c30f8a023c03882fb032a125a656cca9109132ae4388a7a995327fc653ca21143d329636585f6994719ac42d4ca19066295264fc41b06cd247e4fe891e993b1d7c5334c9b8786253e463894e99330c9c64bc02b00520d0264ac4c90a1d324e4cf8a05144925ee4fe897a99231c7c4164c8f8b721aa426d85e0991b18542f94c6f98de24e2645c905125727ac4954c89864e0fa419e4c87864a287c51288c7117e24dc4b08947067e11dc089835692df25fc506896e98fb163463e4c85853a1e72641c7190f4a1e1a640c7190f4a30fc3c38c7f9422276e51089da98fb0bec0474c7b911621ea63cc15d02ca058c63c802305220a5c0388523011d31e60ae81630a4e14b4038828d011d31de2c4865e98eb1d3c5ee4c738fea31c6442887a98df28545004c6d81da03ac61b49d793e6275a635c45b0daa220a634c1650cc5319e5ef8c6598722f62631c0e906ad318611c835498bf15843ca4c5d910a316e3f7887c8d071a0c0384c5988b20f7262bc7970f3a0b3c2aa807098ab236c458c0671162233a629c8ab001d31460078067115628344664c4f93fe3136510894298972364506898c989314c4623c6cf0cbd31161fe83d6988710cc4374c418f5630fe1f98858987b1d445ec4c3b89c614b42594c398ea22f5a61bc23b047a30d60078081115e283c46d4c3391b60202618c8bf142d30be2578794985b0e8c0a14c2b81fa17ca614cb81184f1d5c5c24c2586ee2122611cb3518431d5c59c4c1f87062d0a60ecba90eae2eb260dcc1b176e181c5c74c1b8bfa18045c84c19982e2d0c1c18b22982f0dc41bb8b269827304c60acbeb17ea1d3c6014c1398262f943ab8be898271d443b18bf298232ee42fe8bd6981f2ebc5d085fd1749) (ReplayFast.packedGroup 6 0x216442b83fb07f219c403342e585ce0b941aa4e39887638de35388709c6b030c1fd833e9bff37fc39e4e3382fe0cfa46ac06713762352718c6ab1c5f16e42f04e2d83261c32715c7a310b138a63358ba28e131c24412455b903a156c4114e27907e2caa712cddd1765388e38b8ba6915f22bc0074e099c12125a4bac9bb12e938863358d949c3f1f5454d8acd14ae1f845d587b70f2e0a5440f829b0b5a169c038808f02aa0f5a4b9c9fd12e5387614d83d492e3283c4b84e1b8c6a214270cc0b7030a036a70bc20b04653856028813a9c2708341ea4e1180a218d40a14e0f8cd6215a706c0e915d9382e50a8a1310b137a6311805103ca37a4287448f8c4601440a08143017a123c1a0821104f538266f883d69c0f18844284e058fc221b2625c59f18960202701c3d71be21242700c4e50be537fe108833c9bfb182c0914dfb841208ca6fcc6cb110537de2d881e91bd537c60d7818303dd37a6263807080930e745668ba900922ebc6fb8de9106221445d387530e9e2e345d6862f0c6a0c7c6f84de9975201246f48bae9bef0e7468a8049175e2ea40d88de909320c7c6f14df58e9e37ce4188ba69be31264249818d03dd37be3a78bac9bdb227c4284de9913a378e4188d89975a1d3c5d34049873a0d7c12382491a2a2a6c5668a57108a01242fc8d891742303c3008605171a2bb407a80511b9a008c04784e30b4a14326c4c5f915362b3452b80fd020a040c576808f0046182c2748ba50d7e17ba024cba9188a01245d08a9b159a0e741af82491a2a04140478a57048e040c01184e901fa2bb45d48c1d0ea20c7c2d38ba7107e130459584b30a0a314c2c48d210a5a186c500881f112e2e8c5d28a150f3e2ec43358d889bc314bc259404997520124622c75d171901260248bb3073a0d7c1248d1515362b3460e8893063e126468f81b1011d18de2dc8ba280930e741af8ba9048e092468a8a9b159a295c6f087d50fb61f845d68bab063e3114595875d171a378c0248c5315d9012652b8acd15360e7468a835f0492091c6f087d517521f6c5d687e117560c7c6228b2b0bb2211406f8de315da266c5d28637071201224cdc8a111fb16c441140499412271c47e89ff1442266c5018a051386280450a8a130d42179c2698de9038a048c37e80490b2614326f4cacd14ae1264248889707be10041ff8bb110b201c43cf85ad103d378e1ce8d1506be0924123831f188a03d40288dcd004609ec04784e318ae169c2848295098208ca622c3fd188a12441ea81b703060a540478de300e21eec3ca4de1873a0d7c5d482470492345454d8acd14ae30743a8875d063e2e9c5c6883f165637846f48c5315da03d40288dcd0046023c27184c10b4e14226f0cacd14ae1a846f08ba503d222842d88deb8f9a20926f4ca03140a379e512886c9bcb138c260850a9bc714942978071004610040ac83d69bc32b3452b86970d421aac5d28ba31142125420083ff00e216bc33c871098af0f741ea818718ad28d61b4837116560ff424847cd8f8a28d23e5c7cb00de1f326efc38306e22ddc2208b469bbb1f6c5d44ddb865a10cc1e24dd988462d0a6ebc8491ace179a6eaca17138619cc42d81790df1374e35988709ba303a430185e49b9f1a7c37e85690bc111fe242847f06bd373622580f906c1372e5b583e3170537262ad85b29b8f0dcc6e2c32d083a0d526e1c9f7105937066928be517261d8458a4d0d808a34326dfc7f708b221f26dec3150fee208a6ddc45f10fd36e61938325168136de22f86d510fd36d655c808e9b6706f42fb4db18ea62e326d7c7170e322fc246cca0d11b136b625785369ad720b46b585e09b57220c43d8447115136a604080ef11be27ac4794da7864e0cf26d2c45706cd368e50b885e93a728144e948fb940a23ea6d0c3251a720dac50b8d7106ad252e4b4894a9b3f007c05c8d5e9b3b0eb42484d9b8faa21ba4f8c9f313e13666211886e98db0d5c636835491bb23740404d97911234624e2c9c7138936563d188569b27007c0b28d5e9b2331fc3c44d8f8f3e207a6c6c3e910b5362e22b887c9b13284c42b4d8790b6086c50e8cbd06793616491885a9b07215c6c0c92310d92b266bf8adf159a171c41e85cf15aa027c04c8769159135fe4198acc9afb1be442d8d7b99aa27026bcc325067935de07e8cfa917f182c45f4d7586aa35ce5128d71940a251a4eaca0513a935be07e839f028535b607e8142929326844e389489ad7267450a89f6917f0e3c0e988490df222fc5014d6987be216a463c99b118e26fc37c4ac98a1e2b226b3c12513fd359607485e29ac71f5440f4d6183921bf26afc5370ccd3576515896788ee231646289669ab71a844364d59865a0d5a6abc5bb115935560748943883a0d5a47bc943144223da6a9c7a510b122be50788ae98ab315404042b7856e0acc23e4d5181d20d626a7c32506ad35363d28c3e937b1f844de4d4b81860cfa6a4c1d30df9351e1f084769a8b0e0c19383e106792336466806695b32b6456f4d4387e60e0c42d8cd710913506223849695b31d4456c4c5387122122456c8ad18a534fe20d83df092d34f626a85e09a771e9442b4d3987e6216a4f6c0810fda23844dd89ec9a6f02cc0a8427f84fe0a0c327864d0292053428e851718a125fe506897e882712bc2a884ce8823104c03584109a6b)) (q (ReplayFast.packedGroup 6 0x41a084c04302110436021810c8217010c085424f808a093a087c043021d133601a84cc81bb00c406e4235806608d20f8c09b03e109460228250849b011412644cf806a133a268c03509a108ce0198232846300cc118422f806608ba6d6c09b1be133160188e18992315446d64413806a104a455c7170e421c8c007821f115628344894a138c0a3592501c1d3070211da4fbc1950d2a277e0378418928f01440a1493b8a62197a46dc1eb0e29123e50a89f7192101267208ba9091e01242208b47088e2ecc54d8acd08861114047841b14ae236c5d285a912762ebc50989df075a12041d48aed16560c946628947140a28944374947928e280c1ab884901d217e45d086bf0e25331618f8dfe93bf2a6c566804908861114047831f13be2b3452b8751143e1f345d34a13809211045a38ddf06fa2cac57683fd03d633124efc40103d2126a49dc31f075e20c44288a1f106a18cc317805504f609e41668dfa91b739042478049088e2ecc20d88db06d20ebc1d68baf15da182c4248a03140a2894509886e91b72ea446d8bb1106e20bc4ef8ba691b7390418f8ba9091e01242208b47088e2ecc54d8acd08861114047841b14ae24ec5d78a1310de28945028a0313be2e9c46d8849143e182c3e68aed0802079424d4a13975e0c7c02484471c3d24ee02484471766390418f848f15362b342218445011e106c4188d21106a24ec4378a23142a284c50f879f10ae19a43358ba30cbe37ae2c785811045287e40e8583104924ee18f8a9b159a01242218445011e34845d484471766110452b87d50fc220745d587bd190a08cc1288272891f01242418441168e111c5d98a9b159a110c222808f08362ea47128baf1bd62e9c41f88db1656307462288a1174a0c945d785a7143e2894502893b128e280c1ab884901be303c305848f15d937ae7128baf0ea22ea26f4c0510a19287e4378d1110e21f543f08ba10d2e1a745d584e7174614c42c849df8ea22eba4a0c36f18c501260248b8d17521d743a98e3a919f27cc4ef47c39c162122245c05102890126467848b00922d1c5668a57175225046f483df07fa100c20083ff16562ec403887c3175e30743a8831f0b5a37ac5d347c3864a2a6c56683af1c0e2e846fa8bad063e16b424c88250f8615542b087bb174e2eac6a98a171422281451089f9143e32442dc8ba30cbe1a5c2c781b510da023c3fb8bb29bd325045d48acd14ae37a45d78c1d0ea20c7c5d384971bee124c1d68e089bd30ebc7308492928301245a38ba9119e122c5668a571c4a2ebc60e87511126225c450880f174e2ecc5d88ba511b637a41ef83fd08020ffc5958071064a131c39e8211067a25044b48a1d141628ac42d88490dca21b26f4c48b1c4a2ebc60e88a111262ecc0248b4717521d445d388db1cca233c409831f00922d1c46d8ba5119e122c54d8acd14ae0f5c1ea82f51bd20eb4576860b1092280c5028a2510da1a5c34e8ba302ca058c083808f0b1a17da6f4c4911c0601446f4822b04f5233e4678e63171a2ea45668a570eb21d743a98bad175e2e9c18f881d075e1f3420084929cc7398473183ff159a295c2008071119e156c7204e65974a2ebc5d08c0f195b32b46ad4e639cc2233c2458493075e2ebc2498369092e2ea460e8751133620745d38ba50f6e2eac38f8e66919f233c730c31f1c832eb45d48c1d0e9e38ee6f98bae919f38945d788cf1ca5236e1b88e26919f38945d78acd14ae233c20083ff11b601c263cc33d1273281449d48db959a295c5d48c1d0ea216b45d387cd103d233e7308bb300922d1c7128baf09162a6c5658a5515322b3452b8c1d112e22845d88ba51cc60da41d683a915da2cac3058325109228045018a15140a284c49c8a251c7e21bc4368e3908721a9434e80811746236c50788cf1c7639043cf885b07f2019c3d38bab07aa1e5463c83d69cc701245a38ba90ea22e9c41f8b2b06e212445d28c1d09162a6c5668a571cc62eac38f8e67103e16b47324e67959a295c3cf87cd03ca060c57683d90c1609f442487891402277650a89dc9ccb124440f8e65045601c40f28e029ccb09ec280873c9cc71edc1ea8795103e0a6c14a857d0b5a023c0ee80709cc338945d78e5f91263072712c89d146b2eb44188ba70e9e2ea2245c48b146a0c7c7124e5d8306125272ccb8d0eb22ea251ac48b0faa28d42008acd14ae0ffc038855b1c4b2eb43ea887d1c4928d62458493075e2ebc51a8e539cba2e3251ac48b09260eb41d78baf0faa28d270fcbb31bff1f545d48c1d0fc21d4440e8bab0f6e2e9a51ac497159a0f5c6f8899b1839122e3ea8049168e2b3452b8e53175a0c7c449889d11422ecc5d78ba51c3e0f7c1fe840109160ffc5958a3500e20c9472c8b8d0ed2181c5d388490f9a280440f8a150aae24e46ff4e598faa2b3452b85ad103e392472c4e1f9ca62eb444e8baf1c3e39763ae8ba89cb738fc3f2808111b6283c4678e3b0f521e9c0334e1f9c3e2e3272ccbab0fc22ea270fcba91ca62eb44498bb3113a2ebc18f87511c3e2e9a72bc4c109653956263873c9c17382c5004e539c4a201c4478c1d175d39460dd83d69c9f16e45d04e4d8b5e1c42725c0bf023d39263dd87bd00e1236646c80809c8f14943ca4e4585860a82721c6c110fd3906338885500ce0ae419e4e3f8ce638f61fd885a9c77) (q (ReplayFast.packedGroup 6 0x3a4606288b511d53a3e06f83609d1b1f8459a4e8b829a3142744c8e911a13a1e04b80930df93a165eb8bb90d322f22567cacf0036005c00c808e9d071dac58b4e818e2e2cd24edc96913b609fc3c44e679cce053a73fc82f176112de39184b69cfb10d46d44e7b91e2237273cca8f1342288a65fc19d029205340ea8cbf01dd39de0ea88b9121539d658e8beb0eaa2fd2739c717175139c65978699165939be5d28ba30d322e82736c90903a9398e38d8e629cd7241c0ea4e69960e1dac5b34e67920230ca731c71d186939863b58ba69c7716e42f14e259c4a0e341c18b029c4b2c241c38b2697c721c42118b7686f72f8c1bd838716452f8e5818371160928be1f08a2e97ab2f545f18bc70d562eda5f1c69d0d422ed25eacbe3178a1a645ea4e1f865a0d5270cc28f0f31385e5ef866b17a1384636986d50035382e2c0858b0a19382620e83e308e9381e14e8c569c071dac5898dff8bfa2c3a6fdc59d0b3231526fbcb6b170610741e24df58ea22eea27fc4ff103d37664f189f9136a27d44e68c2519ae354a6e4c0e90bcd370e5a987a5169d345e5898607161530065f1866b17a907be0da81ee957b0bd417c820e95772fac5fe8daf1a2d2ae614e8e490f2d2ad672487949563011c02185f2955b06fc0864aa983a61bea550c58b09d92a4e5508a92954b108c2198b42954321c45478dd8953f30043d28bee95371f5c3c34a978376059a549cb5d08da2d02536ca6d17f61e945f44a8f886621c2546c08910051b6e04486de8daf1b6c04586d69513021c04186de950f06fc0844a8395062a1c303860d15e52a1e5c8860b15d52a0e5ef8afd0c122e6a53fc4c50a0d00d6527803494fb06fc0874a798ece1dc45f540998132015a538ca71160a0dd45704a7187160dcc5724a6d8f461eac5f34a6994ea2b7c0384a6197ae182c57a4a5d97ae19ac5e44069803a0bc414f8069002d296e5a78a371645293e5278bb70c0a2bca518cac90cfe28c2529c10306c1293e2fe860b15dd292e4f585fd13f900d65ef8bc10bfe2bf2018c031006a175a523cb31165a17f459d4a4387d21eac51b8c3110b1177e2ef83588fa71e5450787d2947f2d5c4f1820d06bd28161058a04946f086c6444a318cae1a045078070945f0c9c1bf821b0679288620e837308e9285629984b2941f1e54161879c941b074c1c5847c940b0afc117402394e2008a4feca5b141d27ee52b8a0c93f3293c50249f5948e27f24f9ca7913f527ae53089f893c729d44fa49cf94fa27ca4e6ca6d13d5272e52989e29393290c4e749c7947627324ddca69139526d653289c8936328fc4e3495f949626ea047ca5d1369010651b89b0805f00bc0204037946200da012c02512bd00ce0198dc880af00bc02b4053805e014a02ac02f00a90136048804c809f0244027404d80720132027c039009d006e00d808e803300640474017802e023a011cab50045283e54f8022941b2a6c0114a059526008a4feca8d004527ee55d802293f32a9401149f59572008a4f9cabd004527ae558802293c72a5c01149cf9512008a4e6ca830045272e556802293932aa401149c7950e008a4ddca8f004526d65508022936329fc0114085810a008a041c0830045011e0238022808b011401140418082008a01bc0370045257e5178022810f021c01140438086008a033c95f00cd003e4af800e9243257c49040819376020245bc9bb116d24364dd890c91eb26ec47a48cb9376232a4c3c9eb130d234e4f588d2917327ac45c48b593d622d24c1c9eb1305243e4fe890e916727f445949a993fa26a248bc9fd122d23c64fe88f091d327f447448c993fa2322394ca0f0e5126b650789e29357283c4da4981941e2602493ca0f124d2456507891491cf283c473496b941a25aa492ca0d1249246e506891a91db28344764993940a264a46bca0511ad268650a8dc2840f28541034999942a26b24a8ca1512a1262e510898a92d328844d5495792d2255a470c9c711c1237e4e388de932f271c4d84995938e26822bdc9f30af515364f9854c905b27ec416499393f220b24c5c9f510591ca64e487289313273c394498793961ca24b6c9cd0e51170e4cb85c292d7264c2e149119332170a487c9950b8515ee4c4857a91c3262c2bd454d930e1532255c96d0955237e4b584aa840f243c10348d79222081a040c8e10101234e46f808080cf235c03348d191a2019a45cc8d300cd003e45c800e916f22dc00748b5916a003a459c8b3001d321e1b78c86986f00f461b4d31808e34c2455c02b115533f638f8cfc9be30ecc70d4ddf876638426e6c39f1b9933b63b88d2e996f0dc465b44e18bfa33b2078c03b01e10c3604a830c83ab024c0ea41d78126075a062c0290189087e015821e81e700ec07940ef807603ba120c03d048108fe01e823e848700f412144dd807e137226fc03f09c112de01f84de805b00b425b44b9805a12e2026c0270099167e04b859e809f009c02744bb805a12ea6e4c2bf1c2d34b604f8dc894a3011c5284d29806a34b22dbc0351a5113b602384ec89d7011c27540578082015a2d9c09f0b6516d604f85b68643027c2da40d78062035a06cc03101b1036e01880da813b02741904323813a0c8a0f6c09b03d907ce04d81f280a7010402941f5813607d202ac04100a907be04d81ee98fb011c63e41078086) (ReplayFast.packedGroup 6 0xcfc6d38213042228dc1f28c97143627145088ca7129e28644678cf7086a10cc21b863b0ef63c8425c875f0ee2018c33980c102ee05c41e48aab0c0e1bac37d856b18951bae30585fd0bf21a5c352886b0102237449688b3050e1c944c984a70f0e1e7c3758b510f0a3b0457b478598362ee4378c4c90e791bae5a38e651d7e2bb225cc75f15560fa450b89391b4e084c51b8327067e0f9464b8a1b138a2844653894f143210d421b84b90ce21b9478f88b1119a21b41e48c33124a16563f282868973182c2118435086e12e4458890918660754352856b0df512e63058423086a10dc19383e9097221b42a685950fca1bec7738e6c8a9b234c61988eb1dce031405480a513261e0c1e444b98c0e182c21a8437064e0fa435286eb11a622ec61988eb12ee3b9c06287a7001602a405284b913260f243c2854c89bf1f843bb4039886a10dc19383e91b1a38fc42c8671009a00e449c8cf7192e369c1f2833f146e084c45888d5117225e4475877b0dca1bc4790860b018a002c0548993000630cc2fe86070ebe137c4b68e5b0efa21b44708a288ef728dc791404d95ba2b2c3b5883d15a500e6193804d007200a40138a7300be325c30585c3927e33fc0904039809a28944a98d8d0ce20fa442c8e3f086a10dc31d83270b8600ec0028039156e182c4248a011412341467f83e51e3e048c46a83c90dd224b4436877b050d170e0268a2507d2363471f8435086e248433888590c161b942e18bae924318ec4658cbd1416254c1f488591b1a19c43348e3f10922ebc490898915171ecc69b4989944a10d421b88b1186634747584921886a10dc19383e90d2e1a9461988b105623bf41e448cb944a254c6c686711c7e10d421b832707d2369c1f28f1f042622c446a83c9186624b435282871cb621b2026c8cb009a2bf4576876b107a2bd2465c3270d4224844658a73192e17f465a4921807e00ec55b85fd1bad232e51286a10bb2363433883e910b238fc21a84370c76081460785fd0b8720f45f587b304b722c477f8c328487369c1f2821318a108163508953084610d421b83271e3a3c6c45883e5056224dc1e4812502a2080e2de80ab0bc501360268ba117821dac41e8bb8809b108c219841b040601345488ecf1515080e5268ecf1489013651289531b1a19c41f488591c7e10d421b863b064e096c2e186e510da396c02683c9056222c446a8c33125a27943ee82870f6a081466e8a36809b21b421a8433086e0c9c1f48f1f127a24dc66f898b1e4a08643d982b504060544004800b1e4e34744b6898911962484121804c9e4f020446e896d11921d2c026420392062414464891f11a63474026820304853c9645888d5186627943ee872d0f693c7e19383e5067e22e4052890502a1170e21985c3086e10d42118e3f07d221646c686711e3e3c6c45883e50f6632f45058f2390923c865d78d37907a2faa12dcd8d0ce20fa442c8e3f0866096c69b85c396ae2d1c3b5883d169d096e51289531b1a19c41f488591c7e10d421b83270dca21b472d825b07920ac446a88b9125a0a1c279c009001a170a12dc435086610dc059815112062414464891f121e234c45c800d1a3a08641f282b5048624f466f804d84b613cc0264d3792a6108c21a8437064e3c7478f8f1b11620ac469b83c89e3728944e189091e3630ca78fc435086e1a5c3528ec118662ebc4588ed5996a3b5278eca251386241447f88d3120e1a9478dc56b03aa1bf278cc8ff1199326e1f282b1193624da78bc6251d7d3c560fd821e9e2720c45eb4ce78d62339a788c5f910a13c3e14383c88adb1be443686f7038a15b424a849911b20b1c483841702da0752786cb9b0ec22fd277bc6a51ded3c2e599875516693c2605580f29e0f083414f4e7d886e39f2666c94514460d5c43880df19993c161d886251b9a03f42f8836106c61b24224801904993c0e5c5841d16b53c06298879c9dff34745fa4a7994f2167a77ec1470cc53bee1708c549d2b3a5458a4ef999ee254a73dc35705ca39ec0784ef78ad61bda77ac76717e5322e0a88c8b050d3bce7438e770df13bc6310850e85270a4c3cb4eef87c2072c23b4ee39dc63ada776c01b002e0112775c33f02e20f12774c7890a861e3a773c901124e0a1c1e480a502a13b963f08bf69dc720e47698bae9dc320bc76fc83317613a9e51588c5144625445128939064e108c1f08ea699d30b846744edd8b0e324276bcd111dae0f1276dc7210e4630d276cc71f17b13b5e4ab8a2a9d9b2f643ed8bdc9d8f3b1c7698ecc9dab0e1c1f2c32707c93b4e5868ed18ebe2ea2766cecd17613b3e07e839f06c13b364178bae9d9703f409f4ec98b8222ca763cec710722c7a763c83d10722fb43b5883318112b5e56b8aab18a93b163af8be49d871dac3ba8b929d83186475fc0fd0be13af639285bf13413aee3af8bf89d732c4c74e8bde9d6f2c7c604875f17ed3ad65818b3b0ebe2cd2759c59b0ded3ac65fa8ead162d3abe07e836087cb0f9410c833c9d5b0e1c424427f92a626bc13f83c29927324c4364eab918a28aa754cd711c3d3a9e19f83c5140611dc0b780a50336054406288e912053a9621983569d471c7c3f089a1144621b2750c7d510353a7e38f8bf49d3b1d7c5ec4e9b97ce1c7c5f24e9997ce1f845f24e97886e10d462a4e958ea22c5a749c7e117e9)))) (q (q (ReplayFast.packedGroup 6 0x3444438890912da25524ecca25131324e451b8df292db38fc6188e3492ab1a94353832707d21f7c50b8a111272253c653833f078a0f0c43780bf19d11f7e35286a7064e0fa46c688590ce224fc45888d5186627943ef886f144a288c49c89511e3e0f123efc32707d21f9c17087df07861ed44a98939146d24fe1938c9a92433a24062490995da0d3c566863b0dd62e8434b8f0510e23a9c5bb48ed9da22eba3c2c32707d228044ff8cd51a0a25446538d8d1c7e0f1443886710d4e3c7a102cec7040a2c343c288e190662c72465ca1b138a1be2404c6711d651e162198b05083618ec39f836907122b843bb8b0d08662c14570877b08462c245428ac1086a10dc20d8853077a15ec50b8a111436076465389c510da15b433886731d5e2c3c2cac5951a1615dc0ea85e70bc2241c2de88ed01dd16562118435086610dc46988bb121626440ea86fd1012167c27885e70bc202bc73e457b961a2c14570877b150a28f4560832707d2363471f88590ce21e144368a25145224e40ec89c51d5e2c3c2bd88e711620ae42ca457b91de242461981d50af51e1671f8b0515c21dec5428a3d15823abc587878511621ecc3eec83d16291e164778f1b186607642bb87818bce178405780ee8ef71a5c3508ec1161d1cfe2198b05150a28f45608423086a10dc20d832707d2096c3058849140227fc5048cd51a0a25446538cff1b1a38fc42c8da7067e19c415c80bf0e7e22c445c88cd11aa21b46198905124a279472d87dd02a21ed41e48217050d096e5848a85147a2b04570839f04b61dde2fe87299d5e2c3a12dc3e9109228044ff8a0919aa341465389c51b1a38fc42c8da70ce20ae439442059d8e096c41982048b2b0d0c3bb80c4840b08141c28369084610cc5668b4716ee2bb47828ba11e221a842118b771596295421980c1086a10dc20d832707d2214c1de8595142e284450d893903b2329c4e2886d0ada19c4339872904320d0c3bb80c511ca23b446c80ef0aee179a3bbc0a30b7a178a394c8b1124230ca2cac6a1084610cc5658a55018210d421b83e91b1a38fc42c86710a2a22c447789091e3630cc0ea81d90f0a28a44e2857b8dfa373c2b485bd01de179a28ac7b31be5096e7638205070a0e1c1b48423086a10cc21b841b064e0fa45d78ab715ba2d5c5c38afd048615ec2ca8a171422286c4e98939129e329c4e2886d0faa1bd43348eaf04b62f0403185fb1dfe22ec4c88f210e56086c1a1817714f21bea12dc385070e2bf42198b57175e10d421b851504b51bd62fc8b5715be3abc5e085fb173620f45f5821b068602f42eb84b5097e37341b0835f01ea28fc4f1824b15763c0400c425b84862b7455b8adf14ea29cc33f868100e20aa412d451580ca0e1c5d7843316ae0e1457e824310da24e456e8ab7086a10dc31d83271dfe15341a1821b0a291536469854d11d60024062459b9d262ff22cacbaf08662d5c57e824315ba2adc5398435086e0c9c1f48d8d1c7e2164338883d17d6086c6a987b3116222e44668c3311d6249477f8a25144624e44a88343018a00240528f0e8af73b1c1028387175e0e1425cc4b919ee14543aa8eb08a2b0e1c79044b988662d5c57e824315ba2adc5398423086a10dc1f48a171baa3c6c6c688590ce22a2c45842438d2e1a847608bc0840b00e41218039040a12e449c8a3709bf20cc6f944b98c76254c50b8a250972363449b86e5194203043944205840a090e4198aca840b18ec102877701820fa41938939067e02fc71a8da7042628dc1f28c97108a10d421b82431432284450d88cf129e329c4e2825910da137c78f88cd079224942ca88d889bf21b421a8437064e0fa43388ef70dee02046198dfb0b36276426f8ee684b310d421b832707d21a9443588dd186622cc4588ee70a2a1e9c392878684870fa41938939067e02fc71a8a3707ca369c64b8435086610dc6c688590ce23c7c46688d5048623644f286a504b20f244ab8a2b10da396c3ee87b484b324e464b8e350ce2233446c86a5124a22e4479821311f6232c14389931cb61e042dd84a310da03cc513857b0dea0964091477792720fa4193833f108a10cc31d88e11436271406087770ce605dc3bd86f88eef238450d89c51422329c4a7893907ca0c9c64b8423086a10dc3bb89218d4a3bdc2b586711cee1bf23bbc3e91272369c1098a37064e0cfc1f28c9711a6020461988eb121627644588ee7018a075433880a90dfe264c6fd859b0e3e1dda470c3e91272369c1098327067e0f9464b8423086a10dc6c68e3f10b219c478f88cd116222e4492890911d607540628003015223644c986a511960f244aa8957138a28ac68448cb8efe0a1a102c63b12a6285c51284b9126e24fc67f8205018204846c6867107d2216471f863b0e7e1ca2090c029004e017c090472990da18ec39488330f091ca621a843711a630cc48287288f0b34745d4473f886a10cc21b83270d4a1a8437488d3186623e448288f311620ac41e481511e12392a102c0c1142e363433883e910b238fc41982048e53363433883e910b238fc21a8437064e22c472d82b10f660f240a880b30012002c4c5873f0e51081621184330c762b3452a8b4716ee2bb41028f0517411dee34b86a110661bae5a38aed1e2e2e8225cca17064e325c46580c190662a6201cc04d07d20c9c01c8a171272) (ReplayFast.packedGroup 6 0x1bc458a425b81223b8c42988a708d200e428a8b110cd61a745138d8d151e106c21b8435142e2c1467b825a8a2b2a1451e8ac10c761cfc688886f10e233ac58786970d4e1454424804d0bf21b945708ebf1b1a2c1458b8a170e8a3aa228ac04b07d2280466a8d8d10b219c428a403994ea23b2003c039009600e40034a758ed629d2732cbfd0e322faa731c4231c970f845014d2f980634bc58e4e33837619926fec1d51bf7234c48544a581c622bc2dd89a1094a17826eec5110f29375e125835e9b9f1d7c5f94d4b830a02dc06b4d0992a2258a674c83d17d90f9e19383e699bf2eb46ee886c87cf0f9c7194cbd8ee22eb265bc54b116132d6258858509d5328658d8c9b8eae2c5a625c32707ce352a600c27d0f2d2b7e3ba8b8c95870e1c76a4abb87d6216415883c2925710dc21a8c32812302445958833125527261968ea49373182c424492b81223ad2067c0cf032d0f1e1e183c706660542470cb290eba2cd21e0ca17142225a4327864d029a0f042b98e6313251f7e2a785b2896f0f8c0e9847683472b0c00b801b00322722048cec7012212dc5908bb303462c845d98c011b1a285c49c8a37125515b641e8bb2896f02441de8ec710a61f7c25b8b13162219ac5138d8d083610dc21984350846284450d8b05194e271458688e116122c4c588869d150a2b041b4838915c21ddc2b644b78fbe0244763836d070e0e1425b8749144e2d2c5e88af110662aec71489b8896f1f7c1c384b70e9329145ef44b78fbe0e141b6836901223b1c3a488330fbe0da41bf836d070e0e1476380910e92090c21a843708360c9c1de885317a2385c5398ab715ba2d5c5c38afd1b1a285c5088a1b03b225a465389c510da15b47578bc10b7217ec4c9864d0c9e15cc254814d1866237473e88af12f612dc2f4474988360c9c7148d8d142e28440ec8ca717461a744368b4715da0d8406f80fd174216e42f489930e922ea255dc6971e2e2f523efc0911d8e1f7c5898b110cd6289c6c6841b086e10cc21a8423142e2c1467b825b15172c744c3c8331619096e58988490c16096a3efc9870fbd190650089ff12a2329c1e2864110e129164198ba4930f024476389871066291253cce871dee1be446c81771cd529164c38a450cd6363450b8939146e34dc53ac75f107a2f92522cbd10ed628fe41e8bc8944f19ac34e89b99b1a26264918870930f23b45d1866b1b1a262450b41a3870e261a055c1a301560542048c09113672ecc5908ebb130f20cc605493f835a1a7c619492b907a2fba048c0910fbe2c4a47dc93912a51f7e5d28e9d10662f7a102c675117226da005c54b064e0fa433a89b3137226dc47f806707ca0ac43d4893707920544004800b01661d7c4c3898a812318ec1938ec707d208140488b0d158228f43ef88fb10e22894511893919aa25446c68e3f10b20f141e1867105622344474891711c224261c48908921f00644d849098562243c062834303f62422487c009014a0d0c484c733043d23ee470877b86f60e243bd8ae08fbf28f4560832707d2012c3ef8871144a288c49c8cd512a2369c19f8d8d078a0f0c15681fb014a19c446888d51172245c4968905043e05446a988f980f60a1a3efc04b150a2b0419383e90d4e1a943ef8a17142224e44a78ca7067e0f141e1886f014a33a23efc6a50d4e012c5428a3d15820fa46c688590ce21b9428a884911c114561938a0113fe34144a88ca71b4e0f0c43782b91df5024619383e90a2a02441b68387070a090c4388a25144624e44a883c50786335419383e91b1a38fc42c8671056220cc5398add11a223a441e8beb04360d0c3c2c0a501891e0e00c89e2848720cc091cb5704862bf2048c515009620cc003404b864e0fa451340078c760c9c1f480910096285c508893919ee253c6538c971b4e0f9419f83c50786344443788710426029417086a702a2240c48288e91256031414387831326243c003895515ba01363058c52809718ec19383e91b1a2164338893f009a048c4388a25144628a447d89391ae225444e28c971b4e0cfc1e283c31162234446a8213014a3c7c4c788e9125a01ec03e81a30336031414383570f462d5c305804a824736343c286e514e603ce65b8a44812318ec19383e9069e048c50b8a1111f624e44a78ca7192e369c1f2833f078a0f0c688886f10e2084c05282e10d4e0544481890511d223c449580c501e60a1c3c18993121e001c4aa8093012237f456e41238c760c9c1f48d8d10b219c449f804d0fbe21c45128a23145223ec49c8951138a325c6d3833f146e0f141e188b1119a22e410980a51e3e263c49288eb00f601f40d1819b018a0a1c3d1804b0c163c82025c6fd0246012c2cf47df9b1a0fa434b86a10dca1ba43c288f914b23b0451c47859b1a1b943c287df10922ada28ac63b064e0fa45668a5515962a64476890906d20db41bf8385168e2ddc5768f0517421a846888a25144624e40ec8cd512a2363471f8859078a19c428a88cd1172234447f88eb1e22080c06281510686068c10985e70bc6128c4594909864e0fa44848b4713b2289e71f8a17142224e44a78eea93b32b2c52a863b064e0fa44ec8871144a288c49c8d7119aa25441ab8d8d078a068c3388f1e93b32a645658a550c760c9c35087df12aa2e8466a8aed0c4a3332484ca991596295431d832713b2)) (q (ReplayFast.packedGroup 6 0x228404d811100a62ebc64a8f0c94771ddc1de8ced10a6002c20886e314762a543068e76947715343bb88a1013604440298c951da1027e3bb854d1142026c2d88d8d0cd21c540f58a3b00a63a92005cced0a9a1ddc04f800b12792b1e57e876b15e924f673086271c65002e2fc84230dc6002c5c38b770c56189c54a8ae8801710cc20d88a1001624f4749862b0c4e12963ba8aea80171cac2fc83e9086e0c9c3718385158e2ebc5658a9914aa3ab456189f1140227fc7368cd51a0a25440928ca70c36363442c8c4b191221b45d0800b04261292563c5f90dc6189c7868a95870a0fa41938ead158628044ff8cd51a0a329c6c688590972312c2a58775158e2a545ca8e971936347204fc423013e2e1c5bb876b0431027e6768853084610cc20d854d0eee228404f88431bf600c6450809b0222014c71981111142026c1f485b11d3a285c5128d8d10b219a43cf870b0e2a00c434b81e903c621b43ea8821062e0c7403884c514fe175c2c5801701ad027e450809b0866106c41e8a57168e027c0298e6d1d4b228404d85b10a1e1cdc263881b104a1f5418e807103d21c5438986690d2e36046c64dfb9bf61dac7494e339d8638cc5cd4e619cc22eba74ec385127228dc7628bea9d272d5c04f8afc927b24f45a34e7d8c1a180c5e04e7797361d7c5ca4e6d95be2eba676cee119d939ae356886c9c671db45f5405783d60e7c24c82c7082e06540c88715028a16c402b4dff8b5e1c526fdcb7f169e027c57a4ced99da30246f6c839175d35ee41b8ba69a2f0c7441044a58c0a16e42f185e1094a15dc4954ced8ebe1dac5d48ce9907233a22a6c7670a99253e0fd82ad050d15362a6894e91db07f410f47678ece23b266fc1750409326e10286ad1d2d2b5e41e8be8959318a45d64a79870a2bb23b3ca690ece137a53ac721132529a64198bac944f0e846f649f1940233546c683e910b2152c682838707ce25443b584371d2e1ab4005496d83d625b24ecca1112d219324d9c957143925b61cf8eca92ab07ac38748e38762214235ac8e30d69253e58d8c9b163924f6576809f83d60e7c24a409b8136027c564871492130f7c24a48f9870e0dfc5c348ed99da373c60147778eee2c0c595883d1e150fb633983ed10b523261f588a38f5e2162435c2b910b120363118ebe8eef001c4d9473f9af61bea375c8cb1b191b9e46488d08a2b074c062425b9bf6075a12cc939067d001e003825b174902463d58f12800f001c12d8b0c809733544a240078a2a001c048825b04b21b9c44e873f144e2ddc5d1837f1d4e012c4388d1113b21a5c375473f870a289c5bb873f1d4e21c2373c6e70eee1a8434b8a2717461bac1b6804b13b11dde1f48871144633543bb46e7944e1b9c39f88708ef730c46c6473f870a2b2c193896d144e295454c89548dcf0e14565832712da0fa45128a23127233544a884b919120f946c68859078a0f0c5d682130ce21e8c46a8f1f125a23e212cc42316ee10cc44e873f0d2e1a843758acb15320962183cc31067d0966193838512da1a741f483071b1a285c50c8a111272233c4a784b919120cfc1f28258860f0c9c1c2896d10d61a9433886e714aa0c1c5d6473f8e7e0fa43bbc859175a1eac6f9473f9422329c66f44b9805200ac1a1430792563a5c25c83070f5e24f44f8880c84b302fc10982588deb36346bd86f68b2b299c56b454d8a9a2c6a2bdc1410286062c0f8454d90622c5c3a78b148a2b001c12d8e7e89730e1462583e511610f06211887084b720cc0034219907a2dfa091c5850a6d00e6719865e800f00e45d78039163a3b8c003836d16ae0e1457e836915ba2adc5398bdf024608645e88e17144e363420d8437086a28447578ca7178221b42dc83c11a6d086601c8ee3163a001c1c28219144633546c68bdf0ce20fa442c8e3f144a24e456e8a73064e20f45f5821b1a6a1ecc1a189a111a202a447480c4843318ec01c8b1d1dc6024442988a7000e0db45ef838502462d5c57e836915ba2adc451880708d20fa4193887110da106c21b84350faa096c6c68a171422286c4e98939129e271410c86f50cfe1a047578a6917820aa42fd8f2104360d0c77f88d90a9a263403181770b3e1bea10cc871086a10dc4368add156e0c9c53c8ef70df20d0c49588d904260864493890703aa05bc1e48e93050d096e01c8b1d1dc6024442988a7000e0db45ef8385024621b43ea887108362bf41b483e9064e19a4338867304b612e450b89d312721bd225cc83d17d62b7455b8a7310b21ecc4588eff1255096e01c8ee3163a001c1b6838517be048c25c8870800f2ebc5ef8b1d000e385c6c68a17127228dc69b40399d7200e41c38b0d0072024477188531146229c2348387147a2b041b8838906f60da41f4832704b62894511893919aa25446c68e3f10b219c428a8abb078a0f0c46888e9122e242228acae1083610dc21a8eaf1bfe15ea12dc3870ef60e245708a8515820dc41bd8369100e0fa4438841b04b6363450b8a11143624e44a789c50eee21c421a8437064e3bdc37b86f914f224ac46c8343122a241c4c681d500c2018c0b7859f07921da478a425b90e210d421b841b10da2b845428ac10ce219cc7578b0f0bfa15ec50b8a1b03b227142ca40399dc60fa412d8a25144624e467b8cd51912212442c82110e661e7c01c8b0d1a2e) (q (ReplayFast.packedGroup 6 0x11346994ad99afe2b624a0c3251281035e00f80d69fa336144374fcd856a0aec23e45478a96151c37f499f8cd6267c7e64fcf84f609e410482329f9b1a742364fcb82f611da7e4c3f3064a0cfa0d4c8710352178a563c303158d3f0632688570a223f027e3c20d07b9339e0928ca719cd3f162158fc38fd621ba7e0c79f0f293efe1f188589f7b0fd423a4fbb8a66197a7dcc16507b53ede1f4833e9f6b0fcc19f4fb3931e167a7d8cf4108ed3ebe0b286649f5b05140a180b5021d3eae2868ea10a1d3ea618f881c8bbf20ac2ef4f719ee20d8a7d3c29d0f35101e202840700e13e9636681610cc53e8e2b0819500e13b262df8ec89ccf195432681a502ea399a7d0c5b10c4e1c2a7cfc45110fd3e76227887c958b2b1400c8017003627d27cdc31f104933c67cd885b0dcb1ba43728cf09f37285c50e8cf7118a212437684769f3321bc67581a105b630ca7cbc5b111421c527cac06713ce1ed275cc7311bf52afe75c8662930714844c18904938f2afc00c801b002e271a78dc3251e353e4e192836b06a93e460c880d69f1f1f5c59b4ac786123152008c011158d027e008809e8f7f00443df4eed80223bb255cc0111571381e0088e06810b00440424a8980222a2255ac011156928c60088a308107004404140438022010a043c011010d011600880449563004455840478022011a3e6c0110f99315e0088c569c93004472447c780221f1a206c01108191a0e008868280e300440384f8d936a1d4c4e54f8b8d5621b27c4c5550a6d3e1e316813c9f0b154429a4f83830e059a153c2a705a13e0615f829e9eff1dac4da4f7d8d421bda430c3f310c13dee2f285750bc53de6008804500860c9419389f51b4a257a7bbc21706520d027bac44d1ee70e741b2411f81d2047a7b8cf4306c13dbe1d288508ef71dec6444f6d910a21f27b5c1b70211204640887109ed30fbc10e83449ecf13542dc86990bc13d9608283669ec70fec06183448d631ac468e4f6183c612627acc5b91eb13d7e3f0886e9ebb164c7adc2ff103d3d6635585e29eaf071470a4f558c5e214252bc6ab10e10056442887e802716e434c85e280230054009801113f620cc52b89e29ea714c43f8879494cb1a5c43f4a5794ae29943a889ba9ea3197c2c787949e9f1fe436788828343067c0d088709e9b1d7c4d84f4b873e03f468a4f4981fa187c6804f4788ae220a7a2c1ed0e253d0e17b824c9e8333544b142d79126113443e420185c60b5a0fcc20103f20cf216bc2d708e931460518c509e57037c79542b387de0cf415984749e7f17f41f881d119e13cf63f788a89e7704f43e085f09e7333ac73d4f3785360f7279ac917043d3cce14d879c9e630bec2324c5985363162797c3f308520c941b58a25145624e46b888c5067a0d5412a8f2d87e611d2076c32506d6109c076835699e3212467884769e57071409e4d4786d610746a34f2990e233ac35a4f278eae008a509c69914253c9644e88509e470c1c42c443b8fca23620d5c43b06ae06ac43848a387f2228a072c43b01ca0d5a78fc2f904a13c7634e88710c9e106c0a383d699df225c6774f1b8e2e35aa78ac9931b453c4e3e8881a9e23127c28f4a57907a295a6b4cd6907ad3c3e07685e28f27058c333879307b93bbe2108eee9e1b10dc71b4f0b910e21ea784c6230be13c1635d887e9e030fa43e14eff849211241b24efb843a0fbc19e4eeb88720b944374ee788520d520e7c59f039e1bfa771c6c518e53b5638d871d1159288676a80228b87170c1a0430b8616288276ac74f13753b460a28141036207c2767c74f00453b2e223888f10fd3b0e4c58a109d77071437c4eb98b0e199275ac1b908c13ace27585f68f8306d40f847bf8f821efc0384eb180da01ac3e84ead89b2136c61a4ea982ba1992753ca1710b13a962d8850c9d4312b42764e9d8b621c52749c9a1128939de3aa8b209cdb0f7416084189cc30f5c16083dc9c671d3c5fc42dd85ba07fc1424dfb90520cf264ac1b503d92b7e22b83d495a314fc01649eb95a2006400b89ea958f198c33381950aa601c2561c71d0652264a54ac3f90f66216251dc71d0652268225cc03f116212e24f8cc4d13160d5c1aa872101c2039461b493d912a390a3bac1b7020d12e62ba81ad186512961ab82e306b1015e05f832b067d00c6028850a801733b42a68777001600c449e83bd10a6104445080570135027e00c801b0085026e41e8bae80af015c04d809f0c562b7a04fc4a5013718c43138aec80af0fa42fc8ead1402335442c879f064e341425c89ff194e2b0c3718a950b62189c40d8acb15321f544f8886c806315343bb83bd19da214c0058411114210cc20d809b013e1dd43b58b5700ae33b43ba876b013e0ef4429800b082215343bb8031175d1dd604f854d0eee0ef4676885300161044450809b0866106c5a7877500af015c5634775813e0ef46768853001610442a6877700622e9a04fc54d0eee0ef4676885300161044450809b0866106c51d809f16ae015c57e409f947615343bb83bd19da214c0058411114210cc20d809f01321dd45a28c9515d5027e2a68777077a214c20888a10b62027c5088ca70ebe2bdc0f587150e26065434b841710da1f147504c95873e07ac24c8145058e064420b4a3b8a9a1ddc676800b1476325264dc6ad1a3932561de88530822) (ReplayFast.packedGroup 6 0x4f2881ca09138a1bf2880c44107ad43fe2068866a1fb0bb441049cf802e006c4e750fb820617da1cac44b1a1a0e54224903106c543e6411881b0592027287bc593104543d648b88d0a1e71f3440f429f8a660a7a4fec01b002e00644fe480b901611f277ecce1078a19a477e4cd387c612dc6698962a1e30e5c81050ef99aa383a876c8a910f5428604c8142996f1af48504c518fe60c5440f443b8fce10ea48dc39f1a29102e6df887d0fea40c2204c40b081201c212ac6630cbe0574295807084030fcc1008475067a0acc12a82411236087a3a5c4290e961c8462842b587e6259450b8a251e5a11dc61f8d39056a3e640bd8cb698db35c44c9872118d943ae1d383a500a543a68748ae906ee2b92874c38f06fa2d0a64ac715192a1c2a628c3f306d60c944378a25144628ac49c8d7119aa23141aa83571a7230fc159833f03f205fc2a58c50a1cf078422f80f9038543963448e4899bb28bc38b8cdc8c83280466a83e9064e19046c6429985320062871c1c51fad438620083ff00e1437e192848ea1bb145c62a4a8d81162a3286dc7191aa61e946c849ed90de33ac4f64ec58fe21fcc00b4e839d063b1458a4e838ea23a0a7d1cbed0ed62c7a566cacd1f4500465668010813f2b3404f47bf959a1efa55ccacd1571381e5668e06956b2b3455a4019959a006200bcacd002d006e566801a8f9b2b343e64e49959a39223e3cacd0f8d34c65668d30881b2b342064683959a1a0a029cacd00a50156566805498fb2b3463e4071959a01c286cd0d917da20bc5f550d9906e20c460450d7959a0f541eb829502ba01c26b6c3a31ad9435656686810cfe01c2869c2cb046542de66486c10c26040c08288830bde163481890b705ea0f740c38168a1a30e8c75750cf8702015a866c8911c851e0e566801b0f0536d656686cf0da236d2708cacd1c221b5436980169c232b3436a86d3003238444f150cb90fa2b541b350c9980e10a45c243218e1e1c4c2ac8320880f2b342034415832a1052863cf411f7d431620d8882a18717bc2fb8623020d20464078810921f2b3400d890ea18320fc60950bf8b1242f63338ca50cbe42ee0c49038a17302d408350b788b20f5417a88829ca3070472850b580de08ca859cacd0d0e1a2403850b18bf634f214fc79b0f2a0bd414f50af8ebe2c1a856cacd0032005c00d895ea157239c47750a985e60a7a853c3af1e4942962c284b10a69428e010852f05414286566852b00e219f40ab8662a07306dc81c509f8e1e205c386509d837a06e484e85f6a11b0704846509d996a199a84dc15d07b5219656688650d060a543cb5099906e425e3a88b32a12b01447d65093a03e050a848c31f1335423e1be8b22a11b06e4331508b91423ea283dd07b1679422683c8b329237246c489430987ea0c2423a508783d61c4a842c9251199420e82a8b3b21032cd43a88b3320ff20f4595507d8fea21ea83dc8371666415459d90798ea22cd283bc1bd017541d67d59073959a09bc02950718766122a3efc57d0fbd41be5118c42a0db0e84834506b8eee2c92834c1bf20cf07041b05065959a1c040f48e491041418e1248d32a0c3213c13c505f8c4232d282ecd9912463efa82dc61d0bdd36066c08d3aa0b3162c686505785960f52746cb3f1d1a2cda82ac83320a720d459550519f7e413e49183c08ae7329c4b4887110da1934173857313d9413656685b10c5e3c9438583b1075e014c287850d095a16da825cb25065a2c8a824c5530a6d411e1b58942a08b3b0c42b4b6d96da2d9c3a78b6894b7296c582504386d60dfc5825041837a118281fc6670cbe06240b3503d8a0a12c4276503b80d61a5281cc0b902cd3ff6566887f1ffa21ea81bcb2716462b8c592903586ea107425b50338ea61d3c5cc5031959a005c04f502f89be20cc816cdef17513e3e59c8f8f166938a67148ba4a05720c4813d02717ca2fa43ac8b92a04f409c5f990298ea62e62813c74f204b1d945ca44138826199c32f81890aba1a52811c0fb0be14086124835ea03f07c40f9818b00a2050262bcacd0536315a80ec1910831406e1d283dd041a093280cc45d2025405e36990158ff221ea809c7fb10f9404617d8800a01f139c2f7500d8c5e1412805c7531739402656680190036005c4f950078eaa2c7a802c4ed2007142c2868557099d3ffe4468fff1c85400617682789fff2b3430e86c10be221ec2f78ffd837a31f27fdcbb90eaa2c3a77fc05104f53ab6028827895ab0be43fe47ff820a17c23fecacd15a9002e19a800a800f0cd4003468f8ffa02343ff468d8d1a01b4347400b84a6002a01fc03f1d59001e43480069bfb024c6fe4ad1873a3bfa24fc49f15a13c1e1788f069f03082c7c0477581721dd27fcc50b0afe143a7fbcacd0032005c00d89ba9feb2b3400c8017003627e27b5c0b91ed53bb606580ba9a1b2b346864ad580323bb2566cad515993fce2198e1e9fe30fcc6bcc36b1af13fbe34e866b0ded3fb619e8345065603127f5c0bf06813fa622b835e9fcf03f41cc836295b30fa4791430b87c60c2a56acad9107a2b527f2cc8708d93f8e3528d1c9fc3285c67b804c9fbf0fa442c45df8bbe35927eec29d0f2d3f6e123835e9fb3007406d4d59883a35627ebc3ab0c5a035424542d988ee11f416c830c9fab1fbc449844710f93f4e19283589aff))))) (q (q (q (ReplayFast.packedGroup 6 0x125a927c86d0fc2493a932c31f073a1242931c3bb06c149865c68607174935465a38d5115d940de81b8b66a37346e4436525f9656086c586525d81d23f4a92dc2eb05a1487e1ff828d243d49665ab8429170d495e5bf846d169d495612482fca4a718045bc52518b02163c410524f970611b45a94f5180723d448f9801aa49b0c4c923524b911636fa544cab11511492633283d10f354656368816518b24652923c24505f949163ec886ca36f1fdc44991b6a4872d4c2148b82a483010c022836906e20d944fa523f8522083a6c8c7a31b2238aa864d0c916a948f65c0842916a148ee5c08bf307e638aa91cc29d07b948de5bf87a5170548d600c824b22c7458c00c5233972a18045dd513b8fde44ea36dc08d0db548c68e0912b1922022c05b522f97ca2c5c5c08a2f166948b60258ce09e0b2234782504fa09e33826e3c2391b8d48ae42d9199164a34e45ae5229a332481459252258d6e197a8dfc08d049904a61af812906cd39f68df8e7d0c0a2e3a8dcc871244a46e2913c7fd20620d92912c7e12395488e05c80429e073c0c5b951cb96d2108c5c05143a286302a8d0d1cb1b3246845b25221885233c27a8c5311ea1487e18782d0a43b0a641074f73808601147b9521b967e0e0c5c552199fea42b41e089cea42f26ec3ed8022a42b0b1c20b5213878606940a852119776359457b514597322bec5aa91451ba1483e5d7920d97421814576520b87920f1416f8286a413005c0ad9207a3c201c2902c3f316b9480e3f78880a403325c5204e5d830e39728ffcb451a7a2d428fec24b06cd47ee5d48ba1174a42c45c651f98926125c1d68daca3eb47d45a351f7865a2d5a05ac0b5008547d620e8b76a05b40b45d351f38f2a0bd43cd51f186e20e2457251ef96ce310c5a751ed96d22a3c5a84ecf802e3fdc00c8ecea3d32d3c8f48b32a3d72d5459c91e986e20cfa8f3c0171fee00643a889b4a3cb088410751e39f0e05041d681f0a3c31fec1478796a3bf2fb48eec75117ed027e04f917584920d7c1b383a322e916de2e785b6a3b7220c8ea865ea3b32d3c3a78b54a3af3f7c59851d58b1232428e9cb5d08522d028e8c1e31f2d473e1f483c8a39b0a643cb51c982ae05848e48070a23f0d9c1af911f0085472e5c58b791ab62df28e0c65f238219928e4c2930105412e20e8b589b7336e482551c7977a2f6c8dc8d10a38b0d841af8043049640c28e1c433168d47060dd80b6a37f2bbc3008aea813f005c04f87fd06cd46f65b3842316fd46ee5b88423171146e65b58423170546de18b8820a36b005c0b351b38cee16da81bc41d16fd372e8cb885b1a76372a5fdd03716611f665fd87db0fb22fc25fdcbf30fc22fea8d8c6b90b2146be3d18b84a35b2d3c1b88b32a3570a543cd4ef583823bd28d4c6cb234631f443d51a797862cf45ac894115fd46960748da0a3471b2c2f751a19ab62d8a8cfcb6f1b1a2cea8cec67d00e1466e59c8d95166d119e045846689070bec43d44818902120c3895087912a421a8ccc3e907c62c9a538ce2514e22e1a8cbcb6719c22dfa87ec2fb21f9119e04684669deb022c0dc8c910ccd38ce58b8ef517c9301e7198c06927724ec00b437d969e0df457a5195802e161c7d7420183f208028c9cb9f0eba2fe28c8cbab1c562eb28c7c327223946362fb85ef0c4a1dd28c5c601171930163ab8c04a2f317c48bc85eea3132dbc59d8327078928e60908a38a30f2e345d487591759461619383e10789326609e835b0289292664c8a48a307023423051818fc221d28bfcb5b06e22cfa8bec6c90036005c558517b8be217bc8189179820645de2748046a2eb02e40844ee59dca2ffa8b9c0170045288651089b4983f307c5ab836b170d307e60b8c1e830b2fbc5cf8765180d02de05b8184a2e31d3c8a4516f94da21628b6cbef173e1d4c5fc516b96e22cf45c48a2f163d45a65bf83f31665459e11082d0a2cb300c5fa875917351e8653687a117d9458e14b820ea2c3116422d80188f432ffc3d08c04a2bf2e9c8aecba922b71d54586515985f60bcc3cb5157914220828aac45f08ba00620c2c18502cd454e60d8b9b178217ec5ef5151864e338a0c5c1410286062c06d514f97b22da45c08b351c962bda8a6cbab0e3e2ea2876c44d21d9452e5f6900717ed45068a08bb8a2932f643508bba9c6738cc5f75147980e2efc3508bdca28b2fcc26a8b989d3736bc74d514397821a845ef4c1198222faa8a0c6a117ad44fe5d08aed0bfe2e9289ecc3f16ed3b6e0ae819107b527c64f8898b08723b6a767cecf136944ee038852b156944e63cb87bb1c92101c84d5137837a06dc1ee513585ee1192899c1b70172043a898c06d00de105a218c8a1210d10be21784311865273e00c89ce9bff22846ff512f862644b622484988bbf26744a285dea2572afc6488664a25312f4284854f0965449e044808b1001341e2d88d06a24b16e434c85fd0bc1448e114834c9d17257421f414982923a2a890c89310f9447e07a83ba858306ec1ee8e5105820a8288ec3e91fbe446e4d983c4a23303f430f85f51c8621ec22f8c7ca22f23fc0a74f6d8fee3db288ac615201d444e1248366a223117422f801aa21f09241b25109862609c287dd0fb0daa4422886c0f906c9442e2998794a21343ec36980169ecb117c7b2510787e611da882c3a30132) (ReplayFast.packedGroup 6 0x4e465b38755160d4e3e5eb875516254e3620d8940a71740c400b818aa71317746365387802e26d29c2c6630cbe32d48c65029a0522fa29c1c2f704a14e060418087010a357a8f7d1ef17dd45ce00c9172a67f005c99f52df94aa2b2c54c8b0d16562ddc517837f08464b7a9bfc99510594df63018aeca6f3082402251c7a6f217c28d0d1c70fc246829bdd15b174d470e8e18b60a6f317bc65a90baa6ef3a645f7537597561f845d953738cf2148c32f5371971a1d845864f8d9fee006400b801b1f194dbe6398782a5770db459d5225a44a4aec85dc65f2176199a9b6c0e906f20d6288dc32d07c63efc20e911aa023162429b4f0b9e1619ec443865f0b12404443f533196ca2d745a08b6326622b9a8c1c08b23054dae1c78ae29e333c640554c8b88ea11dc16a819b19153a067408b32a6d33fd420e8ac4a6cf16342c484b3010d4d9644a8d18a6c72da45afc75d16bd4d8644a8f9ea5771c146804cb7a33a32dc32f520983ce1c3285fc58d217d367e05c8d9f0cce154c331429fa07614cc7dd92bb053d47368e6920901092a6e38f8a9a941f14c450750eda1da220a84ac1b3037a050a62fc52b18bd293e2fc9095149d4d2e9a58bf4a6bf1fdc2278880a6bb116c94c8082a6b71fdc9135359835e060c8da53578aa6199a9aac1a307d242b29a9ccd72455465632c8e6093c736d43fb845913c64a248ca52b78a624d3495b8c48a62314c498853518f7245629a7c88526514d367248f52a697371c5ab534987c633544a88fbf07861e7c6005347865a26829a2c7f720614d0e20d8880a6830e1c51b440b88ae102c865533f8032006c4da52898cb24a2299ecb8917c22d645e1933115fd4cee5178b0ca673022c04687f508c222026afd1b50036357a99bc45d10f94cd65b08ba717561e947df8b76a6672c545bf8dc7169d4cc60e9811ea65f07a4388532d875a1262995c4591c0e02127bfd19910b1243e00b8f7f121d33ce0a88cf3061927e600b801b13f14ca63f7887a9ea314cc7a8532799122fea4fcc9f913e54c9643e92a522a927e64af8ce113f14c8e22d916100364c8600b89faa63f03dc0214d5d9aba3d7a98ec60b17494c6e598860b15c54c66178820d04a14c5e0b28086a62b2e041c18b34a62708a40385311941e4b62987cbd90bfa2eea986cbd90c162bda985ca531fb62882884c24522114c261b88d4ea60f0e0c571530595ce2ba46708afe8fa73cc43e953038cf216ac38551f9a3f20f5a980c0a901894ba63dd92e888430f0c1e4842102a14bfe2c08562a5fb426c0ae92fb85e60f5a97cc3271315419618b87f320c90a3614683d4a1ff1ee47a990ff10ce199401c924923e6103c8da50ff8f7214ac87f49eb803627aa70cce490fe63862885d0e10886125a754c39d1fb6294c7b946ff87c20e0c23a4097812e024c37f49e39c0e442c4f187bd1c9214cc86a8ea8a5ef2c941e08b26a5a7438486b423f847e4b4a945c6710f62215a202c7bd08090fb635286a707da4b4c466928b10dd0fae59b83e916d508fe3d983eb10b107e60fc823ea5eb021c29b52f3952a2332978cf5325e2006214fc021053d4bc63f991cca5df0eb40f5849aa5db14cc50752eb96d233845c052e98a563e9a973c19300e141de94c9077002d4b962998f53252649ea971c15d0ccd1016202831b052a08a416852db931e4b6a885ce072216278a970c1652532336c1ee86cd0536005a96fc9390569358603388b1132230cc2cf8d60a5bb11542298782a5b730cc2cf81cb0df54b6686a8254a53f14cc94f52d78f7614ac2d684c50cfe158a96ac77716cd4b4e1f68e96931b26342cf52d18fe60c5c2219065092d073e4c681ce9f971a943538c3311623ef633983f710b53ba614a807092f3282c4628a0119aa0fdc7e5885a8bb71a0c12a4305860a3ef22bacee90942137428f898112f1128e2ba85db09461372967c8a103d6341a966c1af2597060c0f652c98b62186c38552c785ba1e3a962c6771f414a6e4ee8cd51a764a6c6414d4d966a2e046a68be4a587040c960c4e5008d1836576860d17190e561ca8360a57f2da43f08b6aa57b1af433152bb8cce06243df52b981ea010a857d0af16d14ade0c48666a56b2ca41b88b44a5672cac1b88b46a5630fa419383c287230e1c1c88ae2a55f438488052ad8fb221ba955c3ff25530b0c1ea5259a4b2302a953c15d08314a1e9438c46a54b1b3c83e52a38fea2082950c3dd05fa058c00c48039f4e0a7410785310f2e0be4401528382ca4a0c634529f89ca12ca94ec6630cbe05742938070a53719a4288865ea53305946348e6107ae199c86a919d032a154c34a52979cc24a5a91fc3ff1c2648fa94bc01107ad30ee61d80868f07005c3c15295a2b238728cec67923394a4e8ac928ea0af415c1175291996a17da947c7f318ad3ace00d90311d654a361fc885aa5171fac46c52899cc24352943c52d010d4a16296801aa07701bc81d52838cce154c20383d707b60bcc150528199ce165293fc2cb08313d364dd8f4d13c549f6333816505220a3402384e924f7006c0b18666a4f32e1c1f98b3aa4b7496c1264aa5954a3c0a93bc707092d49d65868239168d49ce59b8d391705412e8258b70985f1fbc61752718f4a2dfa937c047008617d2936d0e107b1496e178925aa4d70a441ee52698d921b3400d5267862e)) (q (ReplayFast.packedGroup 6 0x2db61938b77159629545d98bb107c2413c21190510782152c5118cd512a22db2691cd2317521c5c6f9538990622ee2696c8231a5a20728f1c0170036006441889b49a47348c5d4506d94460f02691d3611a4641b46f15013889e404a836cb61066a478c8364f25876218d479251e3876222749de8777063e37ac36f81c123c541b619a93bd113a2e849c48777063e37ac83686dea77b1b3c3689199089e4c928ccc01700364662992c88b0fee21f2990c017003600644e55199803227ea8adc36b1af20cfc10b8e90a0eb1f5c5d54e7f8f6e4562691d3611cfe378c5b08d23064e1a5c31d8b7717662b2c5d08ba514aa413c1e09051084619a42a58673144a288c4c98cd512a216f48a88abb028e233433288ff0b0e05440cc86de9a4741d436786d111161fbc43e91991a4611841768831174e20744118d2d1be2456a8ccc7ef20324c948889320a0eb466483a88312669466636786d1106246629adc5bb09b235aa8ccd335142e287449c8d71118a222c19a919916ee2e945d38a2f161a4d6c6f88db0a6b72ddc44593a515da0e94501841b26b621f29ddc31904563bfa6f4c6310b6237a29b0c39b175d478e0ef8498a2fb201c9db4e5b8fce396a3a5c0510e9541de366917c9d0f1b8c00342c183820b026b0ce871ac13e6600d91e68e1322843844c1b82ca41da3a5c62d23c500f601e874a812b02547cc4a4f949e306a005c869001545d60449174a0cb19dc32f4ecf80363b3a160c0890581413644e904c8e071c0c83252b78d9e4ada918c5d124614416882813ea17b1b2c85e50b788ae42da56cc32715b13cfe1c18f3e9c3301ac70c50ff912e43fa995c7fb26554d7e3639360a39f11647b6512f864e473a873c6c721cd44661ce912e92db187c4b650a38d8244627b3c5fb1ecd40362d8900c954b0ef455250338d6e40ca7c2c89326bd307e19a8c1e9cfb211473e4f11811a428a29fc53f1e2112be2578f84959b0b3c5664eff875a3bfa049c093012a11f29dcc6a303961be29dbc837182530166028bf690e710ac3f58872a76b2fe43a88beea7671a8470253b197761d4441b8bb8a75f2fc43a8883717cd35ee5d487511af54eb63db8f52a757029490553a999ae1382761cec324550e6e417839aa74f3a6c4d0505f8be2417c2fb5211a4222d429d2cba116ee2bb46aa8b46a7471d3c5bf52c38c4217c496185eea71f4e3c5ec53a1904a287c2d9539f9c9633e44a0539d97024e7c5bf4e0d9c1a2e821cdc831073535ce6b989c899c721ec43f92a50fee338a9cdcad504f14e4e9b88ba89aaf16f46ab475b8eb62c327aac3af1ea941c631a9070a7132ecc5d28b2b168e470c5768a331ae6250296fc63323654b2e38892cb0cc146ce1d98850a34347cc7c0879aa13b0dac193922b0dea368450b869f271141d65088ca723422eca750c50d0a1e3a842c691831105411e574841d15c9348e8fa8b4716ee2bb41ba8ba517422ddc5a38aed096e33e46aa4cd1913616c4691885098f7226c317885119a231ea1cdc39b1dc140ce30e85f120b622347fe48e3913e18cc4714d898c5e40ca6aac32d06ea35521f6cd27177d0e6e81683ed07364272691ccd10e261c2c0c781b103d9334644d85b11a0e1c2c09c850f0a1a12b48d94c7b913616c4389870b031e46740f6808b011241d441288230f7a20121cdc89b17522e9c1cd904d075e348a1cdcba715322b2c52a8b6106d22ddc6c4839b0be2037c41a90551ffe0c9c5d9842325be0ad41d28d71208e2d1a1cdcb61174e33441cd83a525be31ec5d94cd197522e845b08d8916ee0f8c1b4889b168e47d4196939319be16c4385866919a14e4e1d9937a99a32bb46318cd112891c2618f827904f60824869823309360b34384511d89be36c45d44c7b91363c144618c7b254a117422f8ccca13b0fb444d88511b1318bc66fd39d17512db655d8cdf0789290e5b68ba716562eb45218b0c87db2ea41f68d889daf0cb47498dc699c7188484e8eb287db0fb463d87f70faa230c44592a510fe3b8466681b908a2199c28893351432233c5d38c831755333600b801b207e4044036855302ce198a1f6cba907da36224abc99305690fb61f68ba484b3096415a43ed87da2ea2425c36b19990fb65d88bb3106a3b5c4258b6114aa2b2c54c8ba716ee2cac19384230cc6051c671911d12a2255c3d887b3144628741f683c09e27402c5f64ed7906a3b5c1d793969daf2e944258f131dae2ea2789c89d10a21884331865f270a32d42fb8105207201b40358e5d089240c429885890afa3c4a76bc89d10a2212c41a90550cc6051c5d0939d0c6a36b45d88b61064e0fa45d99397063e126420d8ed69cc71d4c5d3484d88360f12425cba527262274334939b106a212c42691c70be242ec2a986950326063c5b087770916398a582cb2113922c129cfc75316e94e766d88ba6a7374e4c44e866927354e4e9c98835273a21443348ba516c24e5c1d98e62a73b20d4334939d0c4a2e947318b60a73b19a45d2939ba73a2d829c9c83527360ebc9c8d3930eee4e429cdc83527360c7c9c99391106a1dda731cbb117662bb45bb8b2b24563d0473152d5a5aa348c9c9539d97622ecc5d08b770d42413a9cdd39927361a529ccc56127314e6e0ca818f09354e662ac8824a72f1ddc5b05029a0522fca9cac01f2022199a9c9c77716d1) (q (ReplayFast.packedGroup 6 0x101e4178cdb0ab2262436d8831146a101c36486cd1e661db42f58a15803226d6221928e8edb1b3436492e10886005a2f5c9b113961db44da44078db64e1481d8a150bd6008414e840719be08d4275820f231a093c008915c8bd71b6c2f5852b0f764fbc97280468bd71b6c2f5938499b701244c44a938176100406e4553811602240b1808324f60a842a9926c942b4b840b284450886336c75945eb8d2a0574333905f0a66010a2acc98908821b6c1d08d15020a294c1af8eaf1062156436485ed244e471417582f107aa0f74870865d1b5a12cc24c84bd113a409a2acc5591312110441883a10db634540828dc10c424b0c8078dd70031156636d898907423454082844114a60d7c2f590211fb61ff47b9852d09d2199c32f815d105e1a542ac855d0ac2164450a868f113a3e6a4c4cddf106a4e5c36d8ddf07361a5c41a882f1312470c6dc883120aa1b343648a35108a0ecc7628a93266a3b945d44a93942e28446b88ca715253b9660691bb17123b945ac900920160dac6ba831525f53b165d891c31d8a25145118a93952648647818b8b16b645b418a8f9325f708dc7564ec599aa254489e922b0f3e19a45b092f11ea22a9495889fb04fa3b143cb4989906a377c9cb882f1062415436d8ddf07361b343648697074a4f64124835f13122ecc5d892fb2669262620d93d917662ec44c49158a7b3118c91353cd862a4e2e1248278a3872ecc5d28a93145623148e152fb9422329c5d48e051755493e49193f2a2bb4bec1ed4f338a6649a43f98f329bbf377c88ed15d09bd41de69284de9e5f114c9474edb904a206c177809c9bbf2ecc36d8a35223a20d4797882f20ee4f6434b86c90d9a493c3108835076601449c58315279a3ab46ef814505e203dc76d80daa7b320bc310883527b2403c2f785f107664f2c27280f720622ac418a82451d59493e5d48b77168e493c21493e6a7db1e9459b4f2f8db628d488e8621106a20bc82a907727da3cbc80785f1279640c283bc621074a17ac83b9021201e4fd608290309c032ac40838e00a7e721649f8cbab0f4a2e9a9f7d18d0ccd4fae9f58b7ea7db1a5c36486cd16ee2d1c5d8919908524a4c4c4c79f1311402e80590d8a2ef08cc9e050778bd60e9466185f720be0d84123866708aa34340b291768bd70e948109077074a40842f553eb90ae34e493987a516654fa691e8870a7cf2bb45d88b2b07e6321a9f1c5ef0be24f7c27393e2a7bb17bc2f88cb527b916d6286850b0aae16d28e1d1c316ee2bb45958e4b16c14f965bb8aed06ea2d1a6a7cb771a9e2caa9f1c7752093199c8248662a7b317c48078d9f27b117ae36486cd0bd61ff466150778d921b3400c9076a043114c81053e186d60dcc5814d4f86d6353a9efc5ef0be212c49eec7750ccd4a5622984551d9d0b2e4019295059608d29edc5ef196a197a9ecc5f1201e4f2c08353d787aa4f561678418993b03f464e53d1808601141b14d759aea21ba974c30710b51b6e5d486db106221149df804926f544e624f8734880f0a749e891390fe200640b183db25d2101a9e9c09d103d4f463f9829b22714cae971801922c24caa62fcc5f00e11b6e41a86da8eb71d6c5d447cf80da01ac3e7475b8eb62eb29e7d2e31e9e4cac7fb4da58ffa40c46d28ac4a79339841504303884a0c0c23d403d864a0dac01e8956a78f1b4422d887ea78b0c944c946db90621b6a9c3c45b26554d369a6932b267e4b8e971816518b14cae0b1923926554d3622c916108b6006c9c3532b81121b449ae93238a6649ea971c7fb05364cac299879ca0e3116499146db8db640b280dc36120360d9a7a9c93922b539de438886d08361f547034957864a10a41b589568db72e844179055278a39dc36d8bb30b0e1a5c42293bf20e24d347a9815d0f3e19944fb83d708362ec44c4c989227941c65d88ba9174e2e945bb937517560fcc6ad8ffb9246354a73bcba1105e4f1436d8845277e337c5d98e771761337e29892e32699230619290448db74f144178845277e230436f86db1ca206ec0df81c113ee0f747308665083201b40c880bb2791230641793c5108a4efc9e588c119be46642298f2f252e027c7fd900797ee401c86c4ffb9cee3fec5dd4e7797522e945d393751756356c94d8a2299bf4f2c5fc89cf17de114c94b809f1ced230642293bf105e4f2c9e29055279e46649e68bb11182337a797d2930f7a392412a89f725f923065d08ba516ee2d1c9e388c108520fcc7978669190e2c343318aed198a41c29e7d3c517654f360f8818d25f94f2e04481630cc6199c2a989f720761a541ed819318364f269e4853700420a829e4c533053a020a9e3cba1174a2ddc5d88b47176623044918d38a78b21149df924b11164a949e286d123314f16445924b264621fa73cc32d1cf14f0e3aa8b1ca77f4efc5d753c184f609dc175825091ef074c1ba8d5511ee047a9dfd36120a9232e0e988caa64b1174992536196da2eba9a8c7fb11260c5c3db881ca21f0e8c8874ee7a6a23db274ec3af10a100f601e8ee696db2db45d44de390622f925b6cb61105e2db2691c62f1d392db69b08d230d761a5c19a8de316d94ef6471862f0b62429c9c9c0531f55378e6f18df30e564ef4471872b00aa4e4c384c3af0e12429a9dec62f214e4dea5b6c6e30c762db2663c89b0b62331a828c3151039) (ReplayFast.packedGroup 6 0x20bc008826f0d6e187482d85f1061e061444f83b3201e41349819031088609521d9c6b70be20c3c9ed8cb50cf24674870927d07aa110422193dd1d6607ac2bf8712830b004413786b70c3a17c4418818519a228d2187c163037a4a5a0c2c26f00221adc82d861d106220d441793db196a19a433c830f27ba06145108dc0830b199c0b181850fa60eca187c01104de1adc82d8cb50cce058c30e93db0cfa20c478b81ed061e226c38985a908ca3702187c01104de1adc82d8cb50c3a4f6c8ce927d0be220c4187929506ba45e48f28dc0861f1adc82d8cb50cce058c4188dc1074a1194274930a84df20c4008826f113e0ed435c86bd09024ef41878ece8ab7135478d4481906220d4384902c876b09bc008889f106220d441783b50c5e41349818255088a110c2408ece84ab438494b929904aa0f540b1815d0d1e1f2c772425584aa4b4a1dac8311b82012413742cba1c21252137c831106a20bc0088a3511360b2c35c86bd1006156c31785b110a23eac56d826f076a04e46919195233909be56d900704dd156e4188dc11006004416586bd0d721a5c51a889b106220bc510805523320c54427855b15b644d479885af04ea414416687d08ab70c544188835105e306c2ad8eb120a1213e94792930536106c3cf8e4917622ecc700909a9007004416586b9146a226c401862f0b6221448758faa9007004416586b90d7a41dc232c80315110b2e51a8831002231ec6e082cb002220c451a8c7b105e262444d883520aa21145108055196e213c20d8bb308ca19a433e919d0636338c3ea881d059a4f54161827507b6058c89a44659442226c3318163259a119489a870f062a4182427ca21113620c441a882f252e058c0ae92cd0ab646642d48ab10e264674427831b04f60b3450f455b862a306c40e855b18aa1f4265bd0d9173a1d4c5fb42cb802220c451a8c7b1b8200441658a35113620c44018a2118f62a242d48cb702ca4b347b58711198619e48ce824709a20c6c9b38822996f198c333919d06363482544d0311511262651a882f0022272c3de92931311288644d92de9313337c8cc81630ab232dc331841b052a1ef43348bb107b61e5c5d983df0faa3f42401c3a520411f662c285048767095494b929902ba435c4c493d524fe200c510425580de19e412a418b80a20ecc0c546dba5420f541ee82c7254d061636d8cdb030a1f6478944818b4a1204428430f861e1c0644f862f1d3a238c9c9430f8b561c04870830f25fa01c2772c03300e248fc90f8a211dca3b3a137c26f2332208c41282f51d624f5a56dcf3115b61192803c26f23321fcc4114f338e3e1e22789d2ad144633549398857233634e48d74ee58b4a138c94291b09d8b2cd491d8bf08f9f1f3c9ea4e3384fa0bf2384cdc111361c2496f80549c030f7c6efc871124621626d6cf6b07b934b66e19243085249c2558cab10c661c2a671cfd107e64e7266dcf1317ed0a36146807098ab4f541464c1b8112023417a8ad507ba0f5413a815d24fd301e16193d507b52b6e176882295631c449668662861f0c3c8854a93852a1efc3cd4a89874a330c6868360942b3dac33149cba33a09524c4c5331f76467456691aa8fb348f4864842927451dd60d084768db747645a845eb864a0dac97445598ab2058c94c923901051566044808b26450b2e0b184551cc2467495e40118db60044365839b1d9620bc41a902f0596222c67191a910fd0ff6223887e875f2ddc5d88da116550b2e04593ca80231b6c4c48011106a20c41658621146a429c9c842cb906220d436d801107361b34364898920564b5444e83af214e0c7c3128d2d00aa4e6a127c2f90f3900464c486db0ab2336c0088621049e1b243668835106240b444e8f2500a60b2c7008019052e110c18b83d521c20ffc60d855a85971b34364801f02ca005c801915d0bda2a4a127c6db0022188441782cb19b615644c4884527c617bc2f88f2501f620c426984e709ca367c8188e9b0f422884221829707aa0f7c1fe83ff046a458c11b9007180e21643ec8a1713aa1d347194011859620bc66d89890db6004434b86c90d9a1dcc44e88351062452c4e5824f24d2110c18b8d2d0faa0bd42f583d4849f1dd412749cb8ee600642218317052e0f541ff8235157a34b24ddd37517511dd644e8165002e110c18b83dd05ea34b22f5c3df22da493c436424f939626c43b089ba802320bc66d855913121b6c9c2903b106a20c411a8011003a17ac2228443049e083c1e9866720be32d408386250bdd17ae00880210ab220bc4c4902b113a1b6c9c2929702ba463434a84eb0b1a15fc2f5476d94d62abc56d8c548aa7298c5538ad318a9004641786db0ab24e1481d82cb1312154c22284431d660a840088407250a13a49f7401182ca00447dc45538596156441789892056227436d938520764a642a99297080e05748c6869509d2006c18b93988bd7158440d4407808e010c2fb42cb905e15644c486db080e18841658f250bd61b243668f330eda285455845eb8be2403c9ef87750bd64a5c00e8445020d0b2e36d84070c4220bc66d898905961b24366876d106a20c476784430536315c9698ad500de14ac11a879b22c6157c94f8a88859718842f785f109ce13942f5829d226e20d44188ecf08860b2c62b92ab183708d455e45eba4de02d497084431835)))) (q (q (ReplayFast.packedGroup 6 0x2fd457e8d53142e24e46b881d90eaa433c58e908f16ae35e40768dc9042e00fa04fcecb10663ed414685d70d9618b454384590fee20e404f915d1cc20f74168829700660bc47a983670a060ee49e08e82813f1b2c7da828d0bae18b454384590da21b3c41984fb013e498a27dcecb0d9e0a342eb84590fee20e427d8085052e1b6c1228e8289f73ed431688330772197476587f7004212cc27d84fd1d063c6c8bb428d851a352c7c8915c851b116441c80d3051a39b48ae4c6f8a160144741428d906620e43658459017a0a3459d8beb1812330c93c8bf50eaa2c748ba8b57183e0c94791428d8d96116436886cf051a027c741428d851a3a0a2e6c18b196d0a3660c8ecb10661b2c2e680bd08b220e43678fb500a23eac2d6828d07be486490f8ce91822062c4248c6f2001487e3a88bf10f4a2fda90cd2190ea233a4599818b1e4548665fb930f0f8547a618a925498f731ec5c351d9a6662d9a8ebc0511f55296e6dc8a0113fe3414626835914b62d628cad195166528c636886cf00321fec5184dc19b822dc2384c709270e005a8e4cbc315fe2cf45ac838924b947160458531207d36766ce8882a3870ee41394b5d983e306459d44b7896e2d72889cbf7166a3c045b4508f88ba444a7dbd1f1211e2b8a08fcdb91832047c9988fb7267923de5ef8b6f170e2d5c5e088f715f9047e5988ae316462cb408f8b269df33be459e51b18b0a12c48244947875a251a61dcc3b236201c497a8157003546c603685270106059a086cfb50c2a18b400e810ca35f196c0b1927b0032292a08fc1d306ea047a8d4c8bf171125be0e986ea8a7f0dc45a8449f893e25bc29f46e98e321ba497c454989622a822a2c5490a8a1bda8cdc6f717c146565a79037075d463666a8d84a2f3014c284428da5fa0a328b6c0cb0c5a175a8b5ca2f1639459e9c38782a2c73eec32f86630a56055c72491c8a2c30c6c40f51358fde446e18792d8a21f3eec33184eb036e3292885cd57134143ae390935aa1b32e045fb8b6922362d42464c799057a207a184c8c91e820c224aac62b12a9432689381b9110542763ae876f17e5342659d91891a12280a84dcd3b27d541de22b907684530c6c114827a9ac7164c6b142c782ca07d49ca86670afa207c15e82c71f7141de1a78f471cc21fdc3fa81631b4941863a98be6a0bf402c5fb505b912621fa828c95119f2454442a847516b9338e6718b3ca08f1d74594504397122d6459e8b71083a3be65f08bc31712338c77c84e0a067224c1fe500b8ea2402a62ac01918aa3fd2815c7f708b2220a7dac8331f6a20f480350278ea24cfa803d00720432f94805c75d1725401e3a887691729400660c8cb7067e4fb27dac83d17362fd47c6c75317d535366a68bf09ea71b3c03887d102ba207c40d866510ee14dc1ee82e915113cae3a88ff69e370c6c13d82cd103d3c5e00c829722c20f52789c75117d93b2e41e8eca9e0b125490a84989dcb11748874eb39d663fda765c83318253ace3ae93209cd32f845b88b891c962cf2706c161209138065c3911b16ad376687488489b832f0c5c48d5516b1367643d844f1151364e6828cd51b9645ac5f64d859efe39a26a8d1d716c933e666a895119c630fc8c78b5c99c72dc48c28b8899bf11649444cdb83be3672668c5b3103d330e5fe8beb0f4a302265bcbed22d247a263dcb5718122cec9f092791e45315680481a307e63762268ca1d12721344462932716b92d068238ae694b7296c5a04c1ba17614dc824806d20712fee0e884768b93074c57a410d803e05949ae810d18d2172405d410b88b6058c08546ed864a0fcc3764b6d9ed60d9a572c45d11052ac61bf8ae095131b3c368801a8bd70fcc2f5430787e62184192836b060d27de05e8f2a8e131b3c3fc93108ddf005c00d802e8ddb0c1c43046e9842e355a347d369215912de6dc868e81270f8c7df8a1d0e1223140148093096e11dc5fd914f15ca2bbc54086e90dde1bb484e468f96c62d045738b2501d2074c34749dfa3061184686900093130dac1f18fdf1e46446c50b81711ea5177e50b8cd503b2177c6e4484f81d21a3a401c0e903a61f4e20e868e8097012c6aa44d19b72285c50e8939118a13445fd47cb96e22e245f08b5915fe2cf49cf8bc28e1336e450b8a1d127223147da8bfa8d1f0d5c67c91068d0748bc5b444d187e60cf2232c16308b61192240c68313ed119604483b4879f361443643b5a7920f721d9cb33075f2ee45a7894115e90e6e471889f0c5e143474e8052864735445d0430f852a1ef43cb41f582ca07d463442d180da277a0fad3571b25042e08581f50385095600d8019080d062e5998325169d06160088185111a1aec782839b03164a94838418b830a20c441a882f00221aec1cd8f0508b6223443d8c7d08ae1164765903304aa18bc98190710b4a1fe42c4870b0e261f2c333919d02ca0f4c89983cf259a062c19182d104620084137c4cf0a0909560c28ee1106220d482a882f00221aec446887b07363c1422b841b1d9640cc13782550ff216242c186330f421f2c32f86670e264e743348679233a05941e983cf038a0fcc268936710c22874462910708f2410c17f916684df116c22c8f8c84ab115c35d887b08b6106c83885890b064b2c3348b471c1a0eba0c2c011108a41540c28b6d0d6e0e6a0c2c831106a) (q (ReplayFast.packedGroup 6 0x3ed476588390cbe198c63484d102c617e494283af2022162403782d10032140c1508ade875f3ed47658833013e024c26886150bf2198c0ae816318d2197c1db88391e8e220c281841b21060f4c2d38523250e161460f80710a12014c8f28237075e2f7c6048bc1170e2bf45ab884f83a60c9442743af9bb228044ff8cd5189a31bc1d74803900621866048bc1170e2bf48d28b569007376450089ff19aa31348e4886121362e0a1dbc09f1f6a3b2c31684fb076e058c22d86f50cce21fc8d888130a0913ee0fa81650516199a1dbc09f1d963ed441980930c5a134486a90770d0219a441c83b70fb2169c88a850f021e014408380bd09f51f6600d87830032412493791ae8deb116c44143b78c5a07c428185a70a1e014427d9115076e02f4087813e89f73a0c27d450380363152268c65f0cc631a40b192850516006429b80470dde16b453f428b8b4e1f62049c8331d9620e404f8fb5011a02243fb8f85051619a434090d50a062b94049801f1b3e41240a380b7020e196401a86ed0f9a1cf4108822b14e23adc91584d1142d1bb62ef8d408cb33ed430a93e2820f07c43168f52812720f44198fb51d961fdc1458089013e140c81f868102ce46c457286691f0a20e467485c7020e329401a85df00962f7c59d8b6f1812330c5c38b57183e107404945df9bb228044ff8cd5189a4c146e58dc08b8f18b401845039d96027c81544fb967630246618b8716ae307c376428b813e3b2c7c287f7011202344198fb51072197c331883d11060bb422e8459016e175c31683b919d213ec4ef81670a06007c7c4881e813f210404f85cf051508c66088751261d02e60288274813f3b2c36786d1013e005c3fb82310d9e1b4404f80171f6a0a2c895815b1072177c05c81471dba470441984c90d96171c01a85490db5171e264874b19d10a966ec8fa3231a2802145c83d05150a3671288488517210476586cf0da2027c00b87f704623b2c36786d1013e005c14690d50622007c66f86590cd220cc41c87f70d961a5c7da85c70ba602ec1528035155a1174550850b0a0a014c2c9824909fa0a2c1b4884917be2cec5b786f518110a9604f828d0cb2174c05d85c70d9e1b4400b801f19be20e433488330d963ed407a8aa10a1601446c98e83128a2dbc5c3934b16390a3676586cf0da2027c00b87f704621b3c04f86d1002e177c7da916d1d961fdc00f801d0d9620cc146845d0a923dac332853700de16b455082a50a1247a4029454988ba1522146c6cf013e1b4400b85df1f6a45b43658839106636e414687c197be2cec5b78c0917822e1c5ab8afd183e200a146c6cf013e1b4400b828d0bbf007c76588391f6a05947d7845907ae14dc2d68555236e0b4204fc841013d0a2e5008a0919aa27146e5919a80970a2c5b78c0917822e1c5ab8afd0096372a145cdd9140233549828dcb23522f82125c8f71bb243a45008a0919aa33fc6e5933c813f1b443678fb51066027c264824b1f3236d2125cfb5013e12fc26488331d9620e436587f7010a177c334868121aa19642e883110516092c4b787c1089e493467447c18f8229f401a83b90442364c4a28a011bb22dbc5e08b871b922d5a110c311048a0884139496f88b249aa125c45d04960bf22efcecb0fee08c404f912b028e3ed425f8085099220cc41c86cb12de2a1c01a85df152e1b6e36d8d4196de30246618e00952f11748fe46dba086376450089ff19aa31346a687512329177e41986cb006a3b2c3fb8fb509921b4436786971072116478b829707be1b6c11b824b048a29c48a58e8317fa2fac5e08b5715fa177c6a9496f813e44ac7da84bf010a3b2c26488330d9625bc9188a97030629f48008ce99d0639d253ec62d14fa262609f8f8700a20eda4b7cfb50c5a3b2c3fb86d10d9e1b2c41c883308b23c5c0ae829727aa10643e086db0622092c122881f076e14047d6409f8da21b3c36586971d9620e47da8833013e36d454489eb201200644e68a4b12de20f499f496f80321bbc02381a30f4a1dac4d8850b0a1218b42c989c718a60e2450487c3138a0f7c9aa83f30dfa3fd40e28893063e350204fc83d1d961fdc1188fb51d96027c74d88330d964354340866910721b4434b8e6d19d229cc55b8bfd17be2cec5b78beb18122f046618b8717ea34ec1938ec30b7616f43aa8a17163a35c44c48b57200200d44b78afc93130c9c6aa898899d30c443fb8e8319d24004543908e99d319a47418f91006a0ee46ec8ce9140208dc66a84fd1b96106c3e55001874601449e64f918c5a1f0453e85d31ea71d2c1db813e9cdb337c04fcecb0fee027c118c8931f39027e4198fb50d9620e404f8231051a2cec5b78c091782330c5c38b57183e2b647ef80bd142e175c6b8862d1b93355457e42319d9620e420887f70d963ed4419845d10fa08c45438549a11e498a118c62d0bae470406981290a92092c02282490a0a08c4293881724b601c2146cecb10661b2c41c8fb5051a00d41dc8dd9140228246828cff023e02f42eb8ce9046e3a0c3fb831504f213f428188771b7933a66ec8a0113fe31348ca8cd518df472453dc7511a9913f6139803305f913ee18a806b1d62207c2818a7b22ed0a3631685d723821524637409f85a620cc41c86cb0d2e3ed414685d70bf218b4543809f14e62b745fe8b3b17d630245e08b8724f2) (ReplayFast.packedGroup 6 0x3042145cfb5097e132476586d10d9e1fbc0428299248e3a0a08fcfb5013e132436886cf10663b2c025883913c64b8c795934c813f1b4436788331d96012c3f7809f023e1a0486a8a31107a195c72492ed1c321e646da87fd0dde3e0415e8275121d047e04f88331d9620e436886cf0d96012c3f7811f051636d454481a3002e27ac804801913fa42b47fa8f7909c2280443e841b26910a2e08f8ecb1072027c20886d10d9620cc02587ef021640640f98c5b08360bb417987cb103a1e7c72490830f3a307c32e8197017a2b64132c4b716c9047e04f88331d9620e436886cf0d96012c3f78877023e36d454481a30ffa005c8189009003242b47fa8a4b1ef249044248a0126920d9c347411f9d963ed402592d7023e08867249206823f1b44025810b03e63b2c3f7810710ee20e404f84110d9620cc41e80cf021215246dc87c1077200d420883eb1402282466a8d0519fe047c05e81970cba1e748f982f10f3e13f46c28eb6819f056c067410b9d963ed431685d701a639248f0913a820f20641748796813f1b4436786cb0d2e20cc7da8ecb009620e44f192e326561c245448da513d63fd43778a4b008e305c42485090a1628242c9862d138a35244e3404b9082012a049cf2b0f05012e04f8fb51d9620e404984c9098a012c08385cf0cbd041e44991d51922169c68f881b063a1f42025cfb50126131425f84c9013e3b2c419810b2462041c8ea87f70fea197c33390bb26b219a434091b519d2099477a9381021a012c1238366821b01447c3410782163ed404984c5099220cc41c809f021a19a4340810700962b94441841b1dea1342083c093021a1714340810b24623ed425f84c9013e20cc4418ef503e2041c1458c98820f460c60d8106821b024c0858ecb10723ed425f84c91066027c32f8663192216140a3808d0b4e445408680351ed608848ed841b058e0ebc1f58a011416092c66a88c51a9a0ecc0358eb102b6207c04382ff013a091c1b1836920a2425a1d9c41b028e131403885cb2106143467c80530f3e45821d7c3af17bd0b1e77c8c08844320cc7da809f0126197c6489115006a198c0a3810b099220e436d410d9f6a027c049865f19223b2c2d38585099220cc316828b0a19042e7da8093097e132404f8ecb107220cc08591d50fee1fd432f866703ea43542e2816320ee1f6462a410b9f6a024c26284c9106620e404f8f47021619a434090d50ba21bd416381070cb200d4110841b021a218459d42219e8e20cc1dc8fb50dea435425f84c91d9620e494c8e610cb6088428185a70b2213e478d8ce884430ee4042822119d10b1e7a38ecb10723ed41d9845920624454899810f180e0b1a1d9cf47253237e4087410b813e3d1c7da8093099220cc76588390cbe198c648858502c605742d391152266042c01a91db083604345ef8b3b18122f045c38afd16ae307c427410d9bb228044ff8cd5189a0ecc53d91a6821718b4083850d017a01447418b3b19862d5c1928c7a8127027c76580930216043444984fb0fea14dc340867f1f3e357a29bcecb0fea198c82d81b9199913ee765889310f5043641e810c84cb38346af410d84ca043486a82a90cfe1a04334810b0126027c7658839100e3ed4419804b09f6220c3ea87f51abe14dc30a87fe8a6f33a412980350a6e29cc55b8bfd17be2cec5b78beb18122f045c3927915fa467c94d838103a628444b1877b05b21ba4497453787d6280466a8dcb23bd13ee085810d0cd20994025867f0d02024c4198839013e3ed420d845f09a3357c88a803504960edc1f5c849262a0b0c84b43b797be2cec5b78c09170e2bf48cf8f411c95092e5008a0b19aa23149828dcb1cd1012e41c8833013e18ec6dc8659006a1bb4125804b0bbe02940b881a702a22adc56e8bfd17be2cec5b78beb18122f045c38b5712021c6434f842f1d8617746d04265907a3ed4316810d0cfe1a040858093013e20cc76582651d820edc6af845f110621fc40991d719d10ede2d3850f0517014467442659f6a18b4086867f0d02042c049809f10663b2c13287f519d2357c2e380510a1e204c43f8ffd0366174c7c342659f6a042c049809f1066099467485c7051606e4153d1b10ccd0a2e04f888284cb1184441410d82163b2c41c84110126027c4198fb50cbe198c0868d4b0bae18547b5828b04ca1fd46668161037221fc1b38361101e20541dd824704be0a9c61d42658516027c3318fb51d9620cc085865f021a352c2eb86151ed617e441e81471072024c441841b08be420c9428265236a169c291858500e21424029831b103e1e7c67c89631402453c1618bdf18120ebe5c392791a122bf2161c75118a62bd2132c06d00d63ac429b85a70b0a207c2849073013a09941b1428b9f6a027c3318ecb1066042c32f810d1a96175c30a85f9107a051c04988391d6a220c3ea8d411b72410c6ec8a0113fe2544626919525362d4c1f58df6821b18b42eb828b01a602dc81c81b90be221fc44188132079042e04f8ecb107a40cc049809f10663b2c41c83b7075e1a0486a90770cb200d408682c30fea042c28142c390663ed4765809f075e435483b810d076e196404988390dea0b0a086cecb10723ed408684fa858700d41dc90d50d0219a428185a719d20c6c40f879f27aa0b3416183d504e6106c841823710050ebe049809f1066))) (q (ReplayFast.packedGroup 6 0x3672167c2cf054a012c04f8311174208847c287f715ca37e420d863b011a0edc21044b787c63bf2210ca5515962ec45b08bab16ee2d1c1f18c25065a0ddc50089ff12f21f0c4a88c4d0f4e1ea41e28f1906ad0ee65b28b4d083a2df21dbc04b0bf249848d185f109ca306a1d9c75700962ea21d7c4e521850c460258baf0bb2012c1528c0f013e18ec16785d914aa2b2c54c8ba517522ec45b08c1d0fee3e145728b7723ea2d1c61283e306ee33c4101871f04250bf6025826485ef0ddc67842cf813e11640258c1d0fee220a163c6a31e1d0a9604f93b705331fdc638409f8da21b3c04f82938096466204fc04b030a027a01dc03b1b51027e04f92e30d96012c9df8c1d0096027c971829317521b2c9df935104610a4e02586cb181e027c97193bf0526307431d804b0d2e1b2c04f92e3277e0a6422e8ba516ee2ea43ae87510ebe2e345d38b0d0f6e40048788c5115da2cac2c98c5303a6440a14cc77904072e845bb8bb116c22d1c1f191f506ee30941968979140227fc5058cd512a2313409288c515760f0c1e28e1f03fe080c6454293813e3b9c9db409f809606140258baf013e113c11087f722410a2e249849921c21024167818d082d08860258c1c819f1d745f9409f80960614365804b17421b2c0258221277e033c04f8c0f0d2e18ec1458a5515962a645d28bab229a2ddc5d48b611762084c4248c25071a0e3c5a38b0d20022bb2109c3e3140227fc67b8cd512a204946ea8fbf0f521e9c466828d13421784199833104250a3647f882b0b7a355c141842085171b2c02582211af64efa110c04b175e012c3658221174109b63a88bb88443012c110883f04cb2ea4118c751174d0886025809f239e1b2c60788070d2e047e52a8acb15322e945d5914d16ee2ea45958bb107e60e0c27087c3140227fc5058cf70f521e9c6828125118a375445c88d5119a23ac49a811f13161784195832904271364456411f905616f46ab833d067e084c06281d305b1042e5ec875d1721033e02580ce82031d745c740cf9ca62eba04fc04b030a304c41f804b175e012c5d686cb1826308c3ab8bbb17b22e042708a0119aa3b1441b8bf680d30bfc719404b9f6a3b2c02586bb11224b12025cecb00961fbc085868121aa39240348893023d01a6420810b21aa3b2c02587ef0d02392414992ed0cd2027c03488331f6a20e40678221010608c41328615020217c2118c883083606cc22f904104620eda132c883083606cc22f9041046200d43e593531bb108c631680cb1311088602588331f6a3b2c034809f0216033c41c87ef21aa1a04724823105264bb43348783002e101c11042318b4e14c446442219fea068c4f589f9275227f2095c8b1083e24fa085c84100963124419809f00d23b2c3f791631072402400c8663028e24ec7dd81a30216224c440841b088e3d348568fa90f3e463a085c04b1892027c0348ecb0fde458c0d1903112763eec00c8047194a27f441c900913d620cc3c18663028e3fd42708a0112a2042c85690c522a1042e0258069019f44d4765409f9f6a3b2c02592d7013e1a04110409f9082012c97180690cc6051c76587ef15ca3ed47c28839013e1324095810b0c2a17bc6fc84f508360bb4841881f0f3e4364789918f019d04ae0348663028e012c7dd8ecb0fde2b947c292e3011202347da92d7107220cc59d8b6f18122e1c5ab841d231e1e7c8e6410b9f6a027c2648ecb107201a4331814700963eec3f78ae51f0a4b8c044808d25ae30642e58221239a21ec441806b02b6060c3cf881708360bdc841808521b23a8490e823504da014452787cb1e02033e3a88b66813f012c971808900d2198c05b81471f763b2c3f78ae51f0a02347da92d7107220cc08585d70c2a4734441879f0836420c3e5918f183e0992034c83300961b2c36786d100d2033c6da8a89002e00644fe8aa11496027a08fc31d1039027e76580cf0fde027c42081a2813f3b2c16b8ac51f6a3fdc4498371109227fc626809f00321bbc7da850b0c5a271c9c6887c819f3b2c449901280d32104034409f8992409a034c04b1d96027c03490d50cae386204fcfb5013e12fc26488330da21b3c8f38db480d33b2c41c811f08223ed404f84c910661b2c34b804b25ae1fbc03490191b7204ac06780d310fa106c17682f322b2420c411879d0f3e307c2c9865d032e07141188b6f18122e1c9a48963220d08c61188849222628244e287510dfa2f5a067cecb00961fbc7da92d7106601a409590191072047c208809f097e132436886cb006a07cc1dc80cf010a4bc43cf828b1b7a0c54122850104f10a2e1528e74825739240388311103901a67658839023e10447da809f097e1b44367804b25ae1fbc2ea822100d207cc0678197010a197414c879c80d33b2c0258fb525ae088404f85d50b9620e408f8411097e132441986d10d9e1b2c3f7806916762dbc5f58c09170e0c9c09592f1239a02140cb8eed038a037c07a8c1f0fa62d5a095c79f102e3efc50b8939145e475c58e40699d96012c7da92d7044201ac3f78107013e047c25f84c90da21b3c09592f1103e1e5c04282330a0201a413a8e8282573b2c0258fb525ae088403587ef020e027c2ea88771072047c20884c910661b2c145801d02b6033c05d82330cca037c095812d01ea1e4413d8c1905fa08dc52d828d1c06) (q (ReplayFast.packedGroup 6 0x12c5d8420f841e080c04f86bb1e163b8c41b8f98841f027c35d887f0cf64232101c09f0d76080c12e82210096083c5d7425d88ba21fa110c4831c85083e110820f013e1aec101804b10a618ec1d98ba1175a1fdc7c2888108420bb430088230b622e32110c04b1762027c35d82991e15083e101809f0d76116443f420380962ebc0e1c09f0096224460e4193813e221c4488c0482cf077c996415785060f0a08fc6d11b7502de3fb9336813f012c0c2804b175e047c152809f02ae070c17b90bf1bf208848768203016e059c65290bd21f603f41ae85230afa14b497a84fb0326083c15182bd04971f1440f41938e7608948bc4167813e42fc6fc844d01160a9402584e70b0a13a42bf903f0cbe199c85d903b1a52056c3e6881f0e7a0274134825d06c502de17b809f023e055c85f8df9044211340e190ed0406106c025808b054a104c1308ca50bde42f487d80fd06b617e4291857d09f6142402980b70cc619a481d84150d2a1f440c9881f04d60d3412583ea816f014c0a380b71f06059c758881f04d60d341f58a0119aa254499a8ce284c342fc6fc844d0116012c273858509f640fc32f86672176007481d8415016e056c42181f11fce0e641a6813b04c23d0a110c09f023e055c17b90bf10f60a7c449822085ef012c0ab809f05ee3d1c3fa8c1c85ef070c0ab809f05fa0bdc3fc93ad1b550bde17e82f7023e055c045809f03860edc2239299218637e43fa804b175a1dbc5c643b7823e027c17e82f70bde17e465280df0386055c1db8df910fe1fd445443b78096106c41f9083183221244ff8c4d26122d1a17bc1c302ae047c152809f0096139c2c6858509d215fc6fc8dab0cbe199c223903b1a52057417b87cd0e7a207c112809c85ef0a9404f804b010e31a481d82a1250612047dc41c3906e070a14fd0bf230637e20e1c157013e31cc60941619a9e2d1a0abc11f054a027c12a8161076e4e1c17b845f020a21fc2ac8ca50be2119414f84fb09ee0d841b3839d091a09340e1820902ae1efc39e446588be13446fc42f7813e047c0b082a504aa119422882f704410a7e9c3804b01f608bc652910f053e13aa280ca01141633544629305245639a227ed31d15d913ee0258639238d13463f78c1288cb047c04f82a504aa05841db8559037a17c42fc938709a10ede41b809f0a6e0582117c0fb1e1107d61d5827282c3027c152811f04aa012c1538df910fe13ec400880f03ea041465285f105fa0edc81d822f09ca13dc824873d02c24de41b3422f809629442758639107e1cf401090d1045d0ede0828ca5054e3e948ed80390e7a12c49bc8f6483eb047c04f82a504aa0a9c6fc887f1002224c0fa84fb00960edc31d8420854f06f40dc82a71949095600b825483eb047c152809f03ea09540b184650042412227dc11f054a027c2808df8823f012c27e811f277d080e29887f9238a199c0ad8ab4823f027c08f84fd04061fe47a785310116283c3ce90a9003a40fa101c04b023e027c10184fb089a172a2e2c15103f60f2227dc09f054a047c101804b0b8a13ec2ac42038096027c152811f0406466422885cb85ee3072101c11f0096171427e8779181e18ec101455991063cf443f42f79126480a101cba51762080c5b08b4716ee47d41f182f689fb047c152809f0096156427e85cb22cd13f627e878308b61e4c37a45cb8ff214c462386672076057462f45598b8a047c04f85590ff24adc6d545598ab2012c83845598b8a027c94c811f0ab20a949e78f4f1106006c00c87ef1e4d13f63fc84fd10f5171641b809f023e14de9a78c1289fb14c462385db10c60a543cc411f823e0a360258bae823f047c025809f051a397c68c428d89fa0a3408f804b181e14dc60e45499d5a3bfc10482508a6f027c0258bb117522d843a88ba7107e012c4498b2b25660fa44248f0114021d7c3cf8cd51a0a2c347d4885b191219a4108865f23aa1cf227ec04b023e2ea41d7c04904631d7c586421396aa0dc459c40eb91a2233445983af01d6129208fc04b023e2eba095c45f2222005c9e8411f851a047c0258c0f0c7629545658a99174a2e845d88bab16ee2d845d4914d09fa19c4339823102560e0c713412b87c621243e182130f5204ac67844fd9a862cac3a8883f174d047e08f834f051a0a9404f8f4708ae21fc45487f509fa3692281c3971d05047e025828d181e18ec08f842196c247d4210411f80962e840258c0f051a0ecc5d6804b013e2ddc5a3837705fa140c29b841b1c4e2ec45bb8ba5066a0fcc678811e8a6f1fd44414503854a027c0259071233213f60b19296851b0a9404f828d111220dc27e8c1310f621fc2288c73199913f644483fc851b45f4146804b013e0a9427e4501802a200227ecbad002a31cc27dc45f2331138615f82a0851b0a9404f804b051a4efc8be8c03110a4f1c9b7428da75e4ec48be804b181e027c025863b14aa2a645d28ba9229a2ddc5d68b4706ee20ec5958849064a28044ff8a0b1a0a254462688c509c22d8420e8e1f1b8e4be41f08f3f05661bfc11e830d051a24ba270c04b002a31cc83843af91b222b40758f7a862340dc5a742a58096061402582a5175d0b3e00f83ae854b0c4402582cf0ff60a945d08df91cfe0992268c41b00962ec45b08b77168e30941968a01096f33544a884b6854b027c16787fb054a) (ReplayFast.packedGroup 6 0x6c00c8017006e18ec34e8ccf0dba21b420d82e71ee62b1419281ab151e257c0cf89c7075a142c4f9840319de485a285c69d141227144ff8ca7140233543358e3f0a133bdc6fe86f8833f176c3c1838d109227fc09280190036005c0239031033e27ec4fe85f50c2a3aca264c02313d6176c3c1838d0032006c00b8047005e40c43fe804b1eea2b3c562850905460c7c13c8ff7075a1d743a889c726424cfc4fd84c90a1608b430a89ff13fa04940cf45098bb6172a011c5db0f063acc00c801b002e011c01787fd00460c7c45085b104ea143428488250c4e1cec30040239fee006c00c80170046176c2da46018abe133a2f2c86f1d563cb22efc32719b917767ac86ab1925176e41991988bab18bc75245d381a6079c09e438d8bf2006400d8017008e00bc7fb85d30f061d443ae838c8ba7174c99085f90032006c00b8047005e20c441990028ba73fdc3a991e2871b4cfc990850b099227ea116c01b0032005c01787fd10920da42e88ff5071a0e0c7fb89b103461d4413b822d267d17461b4801b0032005c01787fd1fee1d5c3af82a3197226c22e7c7e11fed172e7fb85b58eae1e0a203c01b0032005c4388d110d2e101c4fe45598fb63fda2a4c1950d2514de8638e088a5b20ac1c4833e8a47289443a44fb8e161c4c0c781ec89a3163428644bd8a361f8c3c344b7913e3d52246c6a10d322d6c0258b4a89030ecc025837485030a041e1446596fe2bd4465919688432edc5e1866b176910565d9804b0811104e1ed83d503723cc2204c63717410fae7818aa523a50ede6e18b5887672a7c606437597922f4c3d28bcc869b0f8c42e434b8d821c2a185cad9240a3c8a153ce61203a0f5a0d7c18d035e07c214fc0e90bfe004a141ce291761096639389a0849f0fcc12c42339e0e093a114c1bf025d088e13c8277063208ca022c0450c5a18d441f80f6824f09b45dd40f784ca2eba05ac3ad0a91011605a83ad00a205046878127128e03240ef8283008a088c14f80f71f56142c2da8557045201c207bc0b5128e01441d68141019201140ef8223008e006c56880f6853f17d4272926e808b0cd482a80b500a20eb40a080c921820eb4028831f0b4e09e477f850d0412138c022428380a2382c05a894703be01441d681410192343c0978223258201441d680b5128e077c0938283053d088e111910900310a7e02883ad016a050406a883f20050a0e010801b15a24f048949312825f1b6402586de824f0eb4068810f83ca122a05ac12f00a202d404580fb03be20fc7eb810f00424012087c12f075a02d40ef848b01f2014407bc34b278102d609783ad00a202d4153883f106a03dc81884e709c60a7c00e80f504a20d3413c40f7825e0a9c1d6805106263bfc13c822304920a0c07b84e50bda101a05ac12f075a014406a80c901a2049c1ba80b50616142c27184e52062043c189938a86eb0084111883f1956006414f84e720050c2e05a84bd081201c418c830a86b72f3c5ee8013177d0a965fb8bed0ea23022097c83f0c6a304c09783ad00a20c7c7568eff04120c2c2048223045a18d41ad8043097a304c02885ad054a14221adc22d0c6a0eb402880f5182616b41528223045a14242af8c13063e207c78f8278869b0c7c609430b85ee09e4248835d04a10bde0468089062609e46868490854f0eb4028848b0a1a142c0f285570812448c03842a5875a014415280f709ce139407d8043196640c2152c3ad00a20a9413c8eff04120a0c6e680f5049240c4271829e85070944046808905050a9641a831f21810a7e021810f051b088c1238276850713b400f810e84b70e241958fea84432344764820483eb160c2c78712838735c415a419f8b72284a099cb6f15b22cea08fc19f033a0d5a04fc2850f19012e0258185013e1aec025811f038604cc3fc8531054a21ec44882a703e904ce0e18133013e1aec08f8221009621ec43f87fb0fde1e0c22d81f48267070c04f888705ee012c448811f02660a7c0fa41338386027c4438c0905ee2dbc44a8b87023e2d5c20e832d02661e0c12d828d0506037c07d894512860bf61ba8afc84b7027c44881c3110e0bdc02581f5a6c2096a099c1c3013e221c17b8b6f16ae0cb444a8b87083a302402588911806047c35d80890ff6220c1418d0d05da25144b1830b163a07d414680df12860da41ba89df15fa014409991c683eb2d5c5b78b8717824d846aa8b3b15fa07d41168c1285ef070c08f92e322cd070e08f81c30766027c35d804b26522eb2110c09f0d76390c1108255037a06e46808ca50cce186c65a42a7813e1aec91242a58a621fe404f86bb190a272c33392ed262d0a8e00d9172853f027c35d8293051a041412a429982a2482a149c7fb15c90a3604f86bb1a02329430d87051f7613aa135cc7f1e65096e8608b3a8407066c0b7825a823f047c146419381d20d643a385e4823f070c08f804b254a307208fc1c30406027c35d811f1c860a9c12a411f8406047c0258193013d09a63ae8b74832746649af8b76823f064c13481c30406027c35d826b023e333443d426b809609ac5d04283813e1aec25b426b8096027c35d885308d209ac31d91990842483430081e11a0e2e32135c80110f509a6101804b03860ecc9e38293254a2eb2130c7a70f52234212ec45710fd083e00d8017003227320c9c193041e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c590837b1c4a2c0c3bb8b0708820da41c48ae11d5e2c3c35085fd19420f7c20090e108062c7c58681d5007221645088a1b194e27146ad86fd0faa164c1ff87cd1d050ffe40f8489103500e601c852b16321e943ee40398f3e012c32f866500721b7c2c0858f07a2158c3cc84cb16321e9458a41d596060e241b888671626012c590837b1c4a1ddc583844106d22b847578b0f0bfa0f7c2018b1f161a438429d83ff0dea1a841c18a3d15822a142bb8a251446076466a88591c7e1e7c44f88cd1172242c0ea8199033a178c6ab81f72482149c94e84c325fe1b7a44fc3df10b21e7c0498b190a5649222bbc6a11ab634442ac81a1087a257447a890d010207542bb8dd503b21e0237ac867009638943bb8b070dea438433f8b0c8deb3894433804b0eee2c1c1bd84410dea0f54502889f0aba1cf4741489f9c4a0dec4338b0300961ddc583844122020574650866916262c841b4838915c23abc58786a10bfa01c4969831d163212440e286f9137e329c9d98b168deb158456686f49133203c43e4867960638941b4837b0712219c4508ca091130bc4126486799422b840f5886510ce2c3431590b3063a126c24c8acd0896005c2d492510e25221e3fa8f4690cf07ac4328867002e112c07c849506ca221c318862b013204ec0c880db003a0932443c1eb1f2e4282433c1eb0b521c543158b0c90cb0c5c896485d9a324d7c42e486385ae1fd4114836090c32264433485d8d8a005a427d017203236dc00b483b965a39c4350804b167d0de607483791aca25244e44819838204ba066c0cd0105200e3628802902b21fc43e9127101f163c09748038d8e005a3fec3a322191f8e8698cda8fb71fc43f9801687630ec470d47d993b2215a3e9c75122d11f2e1968e931c3d15563cb879d0aaa14d23e0c1c1002d1efe1ce8d148f27114c79b4791830a2f523c1d3b90dee053c2b389828edf116c22c80168e8f1b5400b47098ea634aa382c69d1b051bd61eb92ab031201c2377c40307a91bb666282a687b70a741ed44358fd610d443746e991424cba36dc451089e005a323c7a31536191c42f46d9897e1412301ce7d17822bf43018b9a8da306c438644fd89fa2eba306c60d175d1b3e34e8ba48d972e4434e8b9e888b111400b437d98162f042ee8bd0810b29840424087838236ca042c37d1091020e0418087010a005a35dd0e1088a125a351cc09079e302a34fc4950932397490a446597ae2fb474284648d2b16c46de40b98172470a347cb63065a2d2233dc3991d5d19761a58cc90d821a240828f448cb3224436088808caf2dfc3a88b808c73123c5c046378eba2e020bec21700123ddc19e817d124118065c5804b16f517464b48a108b9f014475f80fd1ada06d480f45cb8cd6209c66a899910ae16d63be864c8ab321b417388708a170eb467244c98bfa1be2243d35f111a404c203c0170d8a40521e5c60510910ea63a78b5085cb0c6c41242bf88be005a138c415131624dc5bb8255866a0f8419e925f174d08b66b889930e2e4762111d0751759083e3b28b4e833f1a741e040938f520fe442c40258f4e215a00dcccb0eed00663138ea4802f006c00c8017004a4cfc41e89fa811f085c76489a0808f194c2a18856808316e43558e670bc21284290403787060ad2017c5db0f060e3411689ff194e008c7fa82550036006400b90310ffa11b44388c9f13e900962ed80928047006c00c8017004620fc1d4802f0ffa32e476740238bb61e0c2e881a3004627ac2ed87830992273c1c6801b0032005c0208025006e212450089ff19aa34146538c4d033e023c1118ac5064a011c072827112be0afc1ff840321c20f7c804853b067a216471f89fb0f3e0ae446682e5041e396c437886d08721a9446c42e5a1aa14ac96c86650d2e0f4443687d50f310afe0d18047057e008c4f584c9139e176c3c1838d109227fc653886d04ab1a5c350825513f90afe26489cf057e173c10742bf804627ac2ed87830992273c1c6884913fe31346538223158a0c9417287d50036005c00c819f04e2257c5008cd5011e03946828041005e009401b87fd057e106c20382a3063e0f2c7fb90090fd209d471f88d904220cf41fc88cd0a76435a203c4c90ab2273a1e5c86521fd0afe2ed8783071a21244ff8c4d18c627f465388710d2e0952138c5db0f060e3442489ff189a0c940728ca714022544682801b0032005c0208037188627242198c4b1c3e0b946758c331202249c7fb80ab1ebe08ec1e58ddb055e0a1a023c1a30bb61e0c1c6884913fe329c1118ac5064a005c00c801b1402341401790310ffa271c02383ad07be0cf419f8211017a09c4243813a8447008c4f584c9139e006c00c8017057e3dca023c0190036005c02389f3138e0eb401787fd106e088a023c02313d6176c3c184c9139e0e3442489ff194e011c15fc41b080d011e26489cf004627ac2ed8783071a21244ff8c4d194e28044a88d050346006c00c8017008200dc7b98ac5064a06ac023895f26aa142c621843314660cfc0528f38808f271c1d6801b0032005c01787fd07aa011c1508319057e09c2023c3d50346006400d80170046067c047829513f6011c96c450b8036006400b895f26aa376a023c9c70032006c00b8047206204bc67d89fa833f008c4f585db0f0613244e7838d109227fc6268ca708d2) (ReplayFast.packedGroup 6 0x1d1c4fd8a8901591d1e34b85d90bfa04bc37b81b51386270467b8cd51092216c1b48908833b29b44498a9e812f28044ff8a0919aa04944e2885b0576025a056c6d30e8d025e4cc85fd0b72178c0bc84c9012e2684327819d015a23341df91169583228418f8aac956342cc7d04aad8b622092552c66f1c792a7e3cf8a3c94a729b4450879f147a29b42d88a5295130c5c5444a9b9a2e42ca544c7f710391a162d48684950f22446df8a85900621ea4b3c3f710de3f44515817b12cd29fe5b587a516cd29f63d887a717cd29ee2c585850cbd29c62fe8cac8fc70f2c6548f8a8d0b224c951448195a20e74536831f0096214c3cf87291986293c40f88a10fc6120452d86850bee01542bf84eb04f616cc1ca8021216912064fe89eb0c16164c42983b315a20e7453689fb1462283c4fc85a7002e06642408c53072a27ca240c60b10a60ecc4ff8a0919ee329c09289c51baa156437b84810a961e943b686b117e11f8e536879f063e2b44394881f10a6330c1ce8a3113f23bfc75685a7048e27d400b80450fc5296e36686c9002d294e51789f8949f207450f880494972f943d28bf0947b3e6c7414a3396fe214c1db8ad314c62a9c69681c29323330c2b4c83327e112065f387a70f522b4c5318a6d100e214c6ea8067119a2644519859f0ad215ac892848094672b4c5538be710a61bdc37e866b03920dd402583b30876356a197c31d216509661978258946313bc517c769204127f64fe8bd68edb284c5f387b30ed9284e3d487a50aa5283e2ec86a1228227f63d28bda8d6718c47cb41a98d6606a24fdcbbd0f4a2ee24fccb970f4a2e4a4fac4490896005a4f9d3ed166527ae57c87a515e9278e401888093bf277c0db801c93bf488c0db81688987078c2614431886246dc40149d986e20c940d549cf885200da4e6c6af085a21c24e4c1eb1142142a4e3c83d16c120662c388189367101c49048c78cd61a644638f668a4f07ac1cf8498802b00543f787b918ba45642938460936315e416d88d8931311341ce8492930710b46e9496f885621ba42ec88d07422174226933705f20d7a05bc0b716de20cc5b0496190660e9c31280fd1d5e06142f98ebf0b16070436e40b796c220f436f4023816e0b5c1ce844d1a321fd41b081bf00451b7e36f8b6692bf0e8c31185ce8dbf1d445b4442f900621fa0d6c1a7035a4622140cfdf13664ac20a9c32d116622bc46e842f0501010e02181530175187e30f8ebe84e31b7c13841c386d6070a074c5d901d112f6422800a85df06ec86441658e3e12f2083c2ef020d056602590b681070564041415382a6020a0afc15f0105040e0818082818f031c04140cb8196020a064c0c9010503660b2808281430284041401f803e036206dc01f01b505a600f816882d7007c0b5401d803a05a2084c01d021117d627386230be925760e2870c92931b044544293811a0224097829292870144616493f97a62f8434c8bc28bb7223c809887b10fe1fe422885da9277071423e40e9a42247fc2f18d3d01d22baa203d01908be101a490c88d10fe21f43fd8802921f2ec45d18b6115da2ddc6698ba4921b2f640268af69217294c7ed808282b7056c04148f78be217dc30d84ea8593158424a8493031e0b2403848cb8bb21b8c34c88cb228d23d66e78b1a82f305e40c084c8819f2e6453480cf1805232e0258bce8ab716e42ad47058cd61c12444c93305b10dce1b988888387070c7c948c99fd2115c446887f10fa1b1c3628ad4913f01ec03e87ec83e30d840a18141212a034c0f8488987e60c946c348679a360cf2431c2b507e631e23eed3c516a9035606a8ed08e5320cc0c2448d969a12345a4420f841e2d1237ac45b002d1bbe360887a864306cc19046df8dbe2ba45588ae28dbf1b7c1c2838116111b7e593838b16051b5e369907c8d9f1a74702468b97523ccc5d5451b8a364372341c32710591776345840c8257455409545918d9e2e8a2bbcb3f17de2dcc5c58b210bbe2fe22b1cba716c22c345d48b2b0bbe2dda29dc08b0112201200acee3002a02dc15f40bb8176020a00acf6d10060052293c87d038221ea138cb3316ce0c9c13844c388a2125a07fc18907ad010e07f8042891310cc8c0422d9b7224e4116868287ff0be4175881c83ab07ac450849a81eb02dc42e403990ce2c0c1c48ae106e20e0c712837b06d2328401c8b1101ea2c1c3bb844d0e52113458985d90bfa075458f88631b2d07562dc86990cd61bac6c68a17142207644b48013197e193a07ac0391622219c5898b0307122b84712837b06d211047578b0f0bfa1a642dc80f50dde2c7c33581d5133a3a3c00941d599aa266442d864f07be051c1ec40f586d20dec581838915c2389422080f510ce2c4c7578b0f0bfa00e45888b170912075414e820d07fd0756712837b088200e4650886716060e24570836903aa4902244c2f105360ffe1b28fe91632037c59087e10bb9075658b8b1316223abc58785fd049a0d947f480df01f22c8436b875d002e2c2c2d384e30bba1f543f085910a5e2c6207ac01d01ea075201cc86716060e245708e2506f60da40258777160e110401c801d01ea25840eac88906c900e6433804b06f638943bb8b0708820da4650803922020f540ae8a0503aa2c5c741875d0e7a2c2c260835f1c26020a0eac7cd1d2900e637a88671626)) (q (ReplayFast.packedGroup 6 0x200c55893f08193214c0f683b300960dd40199237039e27e4536879f07ee19bc42d8a17143a33dc4628e83019221242fc80d50b6222446de8aad10060bfc49d871281ab00cc91b885303da0ecc02583f706ea19bc42d8a1719ee032442485f914961d4453681cf13f23a0c1298a1d118a24e40b68061108a201c4fe8a611822074402893f105b20b0c498891501aa27cc09583a3076e3fc42f5821f017a07dc98f8f3a8257014476885cf017a173206ac3ab01a90326525875114da073c4fc8853006648dc0f683b300960fdc1ba866f10b63a0c50d89c506d20ddc1c78847076e27ac80080c913fa074437c86971d0a434407e85f5025507b674181ed13fa00cc91b8221071e03244f541ed949600cc91b81ed13fe329c7e28a0119aa29f47f1828d1f7a1db2146c42d1c6d08865258033246e07b44ff8ca71f8a281c4eb8a0113ba3a6c5168a7d0ea22f9c5698e990f523d7c7028d99085a0884466876d097224942b892c719f908860e789f914da00cc91b8a7d145a292c3a88be70f522a9c56981ed13fe329c7e28a0119aa38147e589fd0b621a5c42983f710b64fc4334866f0c4e1c341ba8cc105c64b320f6c1ed27e103260e789f9006648dc536885306d20ddc1c183b713e6014414685b10c6237a428784ad01924ae40a041ed806648dc0f68849070621044f941ed908e17e452587511d322b4c5f3875f1d0621a442281cf13f200cc42981ed114e298460882210746173a110c7a910d200cc91b81cf13f2292c5168a7d14da1e7c42983b71a5a26f44b38a2b116223144988221149e0bfc796847b21c627ca110c1cf13f200cc91b8a6d100e1e7c169831507fe0c347568f2d075627ca0f6c8470bf2292c3a88be70ebe3a0c4348033246e073c4fc8a6d0f3e214c2d882e313d618144fd81ed04420edc69689bd145623141c6853b0d86207c17f831b08f642cc4ae438d839e27e453685b113d618144fd838d0922005a1c6ca2d14961d445698a7d17ce1ea401992371d32211c6968967116224c442983b7137a28ac462875f1d0621a453688070f3e0b4c18a830d103e11d470482f507be104c53f42218b6217e41ec8491071a0c5487882fb103d07b60e789f90bf229b42d882e313d618144fd84bb0dc62f9c3d48e9915a62a9c0199237149628b453e879f13e645a411083d909220e3416983150492207c17d8569085a108c1b384ab03da084455e81028977139436c41ed93d6073c4fc8a6d0b621b8c3d48033149628b453e833d10ce07b449b82050eda329c64d44ab93d6073c4fc8a6d0b622f9c3d48e9915a62a9c019923714963a6c5168a7d100e20ac194832b0956087c0f6876d119a019c49288ad12ee0a1428c84d709761e3c46f89e083db05b47b181ed126e24e46538a171c0a216c34b86690e1912ae4898919122e2364456897511aa24cc28c84d70976073416c88c5095515a601b8d5d12ce24e408d88d1067e0d1448b8329043d124635f911487b31b0c3ff42e3839e27e453685b10dc62f9c01980510a1e12fc262884122d208841d182e301a6032c038824706363ab2110c03322d227cc5f387a91d322b4c553923714963a6c5168a7d10a60edc6968a3312ae3f444b3823b04410b8e53681cf13f237a402885b110d200cc91b8a4b091607140f38d5d00e234b478d90010b1a20120e7c85309de15a45178cc2833b10b43ba41799f62216a0abc06d0b5e157464a403390a600cc4c840459066330a019ca4b2016294c4fe8a4b1d36214c277819d0766055c3a88be7154e2b4c9bb80331402281c4ff8a0913ba275c65389c51fc638147af869d0d4e01144f58a6102f20b8c16f8cfd0aea1e3a0bcca7d14da201c3b688d90ce6073a022ca5313fa214c0ce83b314961d445f3803313fe329c70286a71fc631345008cd51d06055c4fd8a7d14da011424089f3235a062c1db8e3f1dd6284a019c19d14961d449bb8a6d1d060c7c0ab89fb10a60ecc5298179076e021448480b50c463bfc0228051075a02340448033031609e49f88d0d15aa491c11b90d31aea10cc53f83d90586488c1cac0cb02810b0e27284bf0b8d05e6741815713f6292c536839d02f2120416189f3092227d41ca90f127e912465368e83063e055c4fd879f0b4e207c2c7911527e112063118051200235bc0ef8ebf1c16005a0bcca4b0ea23a0c0ab89fb14a629b42fc8a6127e2014476090011ade382c0da838c82af294c429819d0766283c4fe85fd09de292c5168a7d14da201c7418751063e2f9c56993770f5238145388a2514520da467b89c51212055c1ef885502f23df426488b1038a263c248859f0aca27d20abc85314a63a0c5258751033a0ecc4fe937714e2283c5f38e05144a33dc4848a2319aa29b418f85d90f3e216c334866b06ea055c40f853b101e120463b88048903400450a8ad082af28b4525875117ce1ea453e8ad314a627f40ce88530766283c7028a2319aa216c33988b1119a19ac1ba8e8326ee29c45128cf7121228a44e2895103b20da455385fd14da1e7c2c985a70b5a1bf40e28747102612044fa926501be43842f185e714fe20ac6ab84db1256055a484c085008a46b23a3c31f1f52293c17d8498812f1a643358096833b29b4449879f147a29b40ce88930b4e1b6c43f419d94a627f4429804b06ea19ac53688930f3e06742c985810db6) (q (ReplayFast.packedGroup 6 0x20cc02e8bb30e52335442980e90751121e5ee8ca3179d0176419805c88f70dbc6b98a8e80bb061402e43a98506363202ec4df17520174193874f0e2e26845bb8cd5175a36342048d0507d2214c19a82830752429c92f8b0d11c629e46d3405d92a2335419384231a72454426f88331752061438b805d174501de66a8d3912a2108c8a88175187e152c193800713421b8c322867480eb087c22f87ab1566442c5df4059959601644198adc80e71ccc6a2405d8c8a268202dd35f0fb6404c542405980ba016403a807700b601cc23d855300ee01d4039805d00b2016c3a8859488f720f4565445f8e6223b206ec0dd01b64ae41b044598b321a6c37b442f8cd2175a209c71d0662262a1d3c39d15a20d8452d89f514f617da11ac5ab098e143a0fac7970f36162429a4189826e40ba0abc3d508aa114c00b41398c5e143c28684ad082504de44d85b1026e04e4037855f1db504e609b883302ae18bc44d88510b620624691870b027207840f38e0b0baa005c2568cc70f9a133a0c4c137106618bc44d885102ae0e9c41a85b1105e03a441885b7095a06142ea8549026204e42f98713085e02340fa90f8826f226c2d8862f10a2055c28781390e2a1164418900d0e26162c098813710660e9c41a882f01d2061485285490d2601ac0c48edb046a3ac421784e50d8602ec00b8adb247208cc90e442f8d2e102437080891ca243e42bb87d5085d116603785611db510be1f5822d0a45055e2d8889b0c5e014c2ea850f095a055c209c8311066133a1ffc3251315039e07380e318690ede4198ba8844720cc1118ba887672dec3358b888753185c30e80111c510e361fc886b1bf50dd63158bbf01fa0f647608ad10d7e005a180c37f060210ac3f385e48643273446c843b1cd50c266a582a685c71a6435086008547031400493aa84e319ac946420f900601120e7c66f11a103a6418883505c620cc82a8ee101d2200c43c87fb0fee0bd474d803306123a9c4348fff082a0a8c4c98327064a02dc0e7820f0fb903a64348fff10661054770905505460b8c26f80e9111a21fc17d82710642005c3fc85831d3600cc3858669205241141938325016e115c1d4432181160c82138c2e305f603a444687f5118609c400b8e9b006606cc22f845b0e1e36e491486691e290a8e17182a310061fec74d82f50fee21e47ff8869106620bc82a8ee1082a1e841848859142e264c1938325016e073c5a3430987be0fa4172c3d5016d0a8e17182a3111a03a474e804b106620bc43f935f1a620bec00b85a503ea1c2c84381e900a61a4c2ae850685470b8c074888d00960b9417d8833105e0a8c22d8c7d002e16940fa870b031e1a4c2ae850485470c2482a80b7064e21a47ff8833082a20d417182e505f6137c074888d1dc23a6c01992291316284442f866916ee1c3c3858c41036616942d882a28613415405b88691ffe20cc20a883505c60b9417d84df01d222344d987ef08c23b840d992290e1e19a41848df106ea285c42d43759ffe35c49d24309a4520c2411687ab1b450b96446887e85c720d444682e509be0b8c1ba883320aa3ffc770887d10f61a5c401844f071a39cc22780b710d210544d089450ac622346f893a4871b21a420a84df17521c5c4c98a17171a2e8405b87170d06265469e937d0ac62ddc5108c4117590dd6446828686132e1458d85df17e50b8e44682e505c636e2172c87d10f6116440142e3839e02dc1939054850f21ec99b880284e3113c22880171006223483e41cf911a115c464825d10fa390c1d386c710061b1417a81ec82570dac18487cb1342264c4c5823d0476258c4a98a17126e351c1e18c3f067e05dc14387ad210903a630e8629174204ac074845d08be073a074c8310c3a09c405b88690c521054317863301d22e4c5f28b4f15ea13541968dd1133a268c9d3894b1aaa121c5bf40e98c522d1c2fc861d0c5218cc317812b083609c405b82e317520dd438b8869082a0cb417280e9274d0dd64a2875315d62d144a0905481d3230c34b80e885c7187413880b710d218a420a862f0c660b8c6c4902485cb267413880b710d218743148415268d0b8e5f98b5505c61c5c196937e85c745145df42718256116c22c81cf802e2234401887b0fea18a45d6862f0c523962095c6290c5e073c0959186845f2e5c7158b9883db36b486541cf8c5218bc0e78b8d0eca1d646f141cf9592248431781cf17e22e5c4189060839f073c3148ba8839f073c38f888d0c3a18a4319862f03da08bc12980b710d2187431484150c6620d4418905510ba2ddc2ef8270845f18bc31980550c5222341178b0d279a10ba117c3a5161907b638f8869082a17e40f688351b7107b6416899514ca03a20e7c61d0c5e1b8c5c78bbb10621c22095c88d249610ba06aca17144a38e472d40458dea21fa019d3f110a601140198e82819311f417f88208067032442981ed0766012c1ba81cf13f200cc91b8a4b1d3628b453e8a6d01aa27f4335812b0bf2182c2fe89eb27e227ec1618221045e0eac4f982e320020eda171cd39142e0fcc1bb83250bd6264c43380a90ea20ae40628ad31d1108be18a808900a23ab4122931f212508860569115045e005a095c033246e214c0f683b300960dd406a89fd0cd6350c4f9884127e1035653681cf13f2214c0f683b30f3e16c44488dbd05ca) (ReplayFast.packedGroup 6 0x23ac47f88b9152a0ac455d8bef079210dc32281508767341419383e90686335442d817f1fbe152c0148da700ba01644d083b3071202fc55b8beb1daa4bca1d9c327134233547ef80330ef234141f4834310b605fc2a58029063201644a883b3154e3e5415883c917ca029439187211d210ece66a83e910b605fc7ef854b005201644a88327152a0eca20bcd05064e0fa41a180291b4e0c6402e805912a233546018fdf10b60e242a5817f082e00cc25587790765105e18c883d17590c6602e805912a2341466a83e9064e3f7c42d8e2b1146152c3d58319082e19bc22f8da7068600a445c88d511d624b415183891a6d117e20b895119aa0fa402e88071c56228c42d8fdf0a960164337802b11aa24b426b864512320c9c4d0845f04a61dc4697441799aa0fa4047885b1fbe152c45180591a0a0cd424a84170056121c12983870eee0f9c2a4c6e30409121e24a841719aa3f7c3d583e910b6228c7158951090d125666a805d1fbe1eac69b831980ba2ebc18c8cd5100e3f7c3d588a307d238ac42d8951082e1d9c243c48702ea44bc26b81fb1e6a24a2243c02b19aa3f7c3d583e910b6152c4518e2b00b2254419388b911aa0ea44828919125a268410f84d7016607ec909441799aa0fa442d8fdf0a96228c715805912a234141938da706860e24014817f076722e446a88eb125a0a8a18cccd507d20174403885b1fbe152c4518e2b00b2254468283270cde2ebc52a8a991172235446888eb125a1d9c1438da706860e24151428799aa0fa442d866f1fbe152c02c8951064e0ecc2434219929e4ac2047cd05064e335403982870632105c10c8c9707d2216c1f380591fbe152c64482b900ce279c46886e3040a12545598b850696023c3da449599aa0fa4143831910b6341420b821907ce01641938c971fbe152c64482b911aa24b44a88e2b092a135e1f48327078a44bc16f894e892b335414383191fbe341403984170432322415c83e910b60f9c1938c970a96016437182050c8a26841f48d0519aa0a1c18c841704323f7c64482b910b60f9c1938c970a96016446a89190ee2117a10ccfdf07062e145bb87ab0431121e1d489a0882f3354143805d175e3f7c60187ab1a6d0c661438073009601744ee895119aa0fa4193831917a2300c5fa841717fa12e4323884d1279105e44a9013090d0c6603984170632121e44a850726be1fe400b431987d233541438319090d105e1f48cd5050e0c6420b8487a2de20f45d5441780e62254809431980e622541438cd507d2214c19a83bd1c56121c1b4838706e20e2458d8b5515f611340f585270d3e125488c831921ce105c401801713c606542c18710890f012c14383e919aa38ac5e78ab314de3414644834b80b233541f48fdf10b619bc2438260850f01cc02580591a0a33541f483271fbe216c3cf828709ae0d2c2a48c9719120f9c13085631532121c5d1456399aa3f7c3cf8287071a135a2a4c891066a0da41c38039063e1a1440e87f7002e11447b0438d99aa3f7c3bc838c890f152c02c895107d20c9c24383b313410d2e66a8fdf0f3e0a1c26b87790066017404d428799aa01741a58baf1fbe0a1c1c6c83d00650a1e1a5854919aa3f7c3cf807311221fbc143434b8a920d2c66a83e910b63f7c2a5880700b225446828327070635144d08c97067e0f9c1c68eb903fa23447ca848f0e4a1dfc1e480a5155622ca2a4c34b19aa0fa442d8fdf0a961e7c0398891009601644a88327149a2a445bd89a10a92121c5c1879704fa158c9a183c28ac70c9c4a88073112233547ef834b0a922684401856310f9121e39387a9090d158e3cf841b256245643bf8b828a931fbc31c8b82869733541f4885b0cd201cc448804b12a20c9c2a48b7716f616e43228b79078a1b043098cc908360d2c38786590b5206c49a2454999aa0fa442d8fdf0a9601cc371805d00b2254468283270a922ebc1c18d45192e0f9c15c820511a22a641d9454980e622442a485618d82184c6648ffd0bdd152603986e3009601742a48cd507d2216c7ef854b00b2254468283270706351464b83e70572081446885b9153a0eca2a4cbd10b722f0229dc49322620a2a291cbf509722ff44d087b70e2e2faa28cc5b916f1054e55b8a731869052e4ee8951156e29cc5e88b5717ea3af40a5814d0292054c3d381648a0f148c43e44b989722f42143c28700ba25445ab841d0a31135e039804b00ba01644a88d0519aa0fa419384d70a7600cc5e68aaf14d62f9c283885f191219b4337821d11a20ecc9d3453b80e622443f785231512278a291c44f1509141e4488bfd0a0e0e240f58af88a171fbc3cb4507866a2ff41c38371071200e45a98af9089a142a26bc073112220f402d8baa89732f0425c8bf4890f254475e877f0a0d0ece3228ec903f644ba039ccd50096214c1f4885b050601cc41e8a5c80e7012c02e8d0519aa0fa4429848709ae2f445e38fdf10b6148c44980730765148e02584870e5633547ef80330fde1e7c4a8887d0836146660092b08a0f05241e444d78096121c395805d00b2341466a83e91fbe216c54a8ca30066152c70b866f1546297c3f7934111a22c4c0478b7d1126135a047cd0507d20c9c1c1808f1a89135e3cf8fa8811f3ae4047448799aa0fa47ef87ab090d12e62dc848e89572a543d78be887530ae487a845e80bb)))) (q (q (ReplayFast.packedGroup 6 0x482c059815100f6069410c4003800601e40028aa3043e328c6a9829880eb1b8c0e782b0805f006418c8ab30ece052c017831917ba2acc19a854d19aa3f7c1f4885b0a96003415c802b00b225446828327175a08140bf817523d644bc1ba81fb15ae015e15c802b12a233546a987312416268449685bd0b7622da017c3190ece2acc0a58bcf066a153466a8fdf07d2216c2a58669001a0ae400c8111005601644a88d05064e38fc5d688b911a2235446688eb122e24b401782171aa601d415191eb01fa0e9a017c79f04222fa437880ce80330034015831900ba01644a88d0519aa0fa4193801918062acc57d87671fbe216c0a583891c6a015c15c854b1172234410280ab120a245c0268d53043e27fc0fd8ca707923c340a8401999aa0fa400c802f000e094c050811d19462a8c0a5411d99aa0fa442d800704a63f7c2a5800d057200ac02c89511a0a0c9c5788bc7071238d402b804d1172234405589ff120a245c6a981ac81430064017863b01421cac41e800704a633547ef83e910b6152c00682b9005601644a88d05064e2e94576811d1c7e0e2402b804d04c222e44ff8917120a06b6653821f1e1a171208ecd0507d22bb41c480570155028666a80191fbe00cc3bc863b005e001c12983e910b6152c00682b9005601644a88d05064e02848f8833f07ce22e446a83a911d624b44d082a3015202aa050ccd500323f7c3cf83e910b619a40198f510ef200bc003863b063e152c00682b90056084402c8327073a09cc12380a101562a045798af51c7e085c39888d1116626842dd8aef02060e9a055ccd51fbe0fa442d854b001a0ae4015831900b225446828327071238d445c88d5040a3e54482892d009a085c90589ff02a2329c786402f99aa017442980191fbe0fa442d854b0cd2003415c879f00560844047805912a20c9c57e8e1717be18ec71f8baf11aa24b408e8b1d07520c7c4d080ab16ae0e7413d827300aa091c3788beb1986085c6a98f512416028401740ab801a00ac66a8fdf07d2216c2a582b900b222e4482805d12a20cd41de8ddb0166054405581ad08f5047619a82530eed0066006805d06f2006410d8f20803301741bc8afd0032214c19a83bd163a04745ab836f05590476450839d02390ab61bc805d15fa34141f48327175e015c71a8ab700321b8c006802b00b2254466a8b571bb610cc95881fb055a0ecc42f841711a2081448b88b30c8a087c38d89a0882f33541f4832700b20174006801906f2341457e8e3500ae2ebc4a88b571bb610cc95881fb055a0ecc42f8147066a0ef43368bd1082e240c494815100f606b4072894f1ae228942448bf4882f2adc01589171166087c38d89a1198216ec35b8bc087672c7418f8ab7114208443cf8fa91582015413a8ad503320ecc3d88d36876700ac45c88d10752241445989a10b7e05421bcc0190dc6341466a83e910a60ef442d81cf06f20e361f382b086f3228419a836923e2047401c42b1864e0164006802b19aa0fa442d8fdf0a960ea44d082b911aa24b43718951040a052c322800515320e3490541cf801a33547ef82b907d2216c2a5802b063201644a88d05268212f41c3915107ce3e5415883b28297003466a8fdf05720fa442d854b0056016414381ce803316a445086e3001a084466a83e900323f7c42d879f0cd2287c40d831f0fe2163c019870b082e17e40068cd51fbe0ae41f4885b0a9600ac02c8d05064e2bb4586838918a612f471a86410409006602e8baf00ba2bf42d488a1001a084402c89511a0a33541f4832708be2d5c6ed843306de051c95881fb055a006420b8beb146e2c7418f8d21104a208c3cf87f110be2ff433486610295006657e88a10d2e1ae42c586bf1bd62f445e0831f0b722c7402983790032180a22fc5a91142084422f8b1d04362fac20b86b90b1e1afc5e8881b178216e429144178b52228420b8a1f0e7a0c7426590b30dd201c222fc5a911420c7c1ce827b1bd6208c02a87f109224b1425c8bfc882f1f143e690b30dd10ac63228204823b0c7c4fa84990a76078c560801700aa4f3208ac5a9143e208c6f58acd10210036682832707d20d0c0148da7063201644a88cd51fbe216c2a5817f001a1cac08a82b111723e54475811d071226843bf878507910ece66a8fdf00ba254419389a100161dfc958437d866a0e1c01c837107650ac6682832707d20d0c4a88cd51fbe0ac41e480a51576069420d800d10b605fc20b8da710a60cd408e83871a8a0dc41c48039018a239447f81510c76328c1be83b3969a2d0c4e491f086fb20f45768b7705060c7c0ffc8a10a4d047602e8baf107a003208ac00d1a0a0c9c1f4834319aa216c0bf8fdf1b4e017402c8951015204741588abb079206943228151120623a408a411d815205fc2a58029117223ac08ac0c50712026a006cd05064e0fa41a18cd510b605fc7ef854b0f3e105c0148da7011e017402c895100661de41d980a908be03141c4836f023a0e0408a8385156e302c5f58baf16ae2e1c58e8a9511aa2fd4496802f078a44bc9058e9704fa00340ff87e9090e18ec70b837d0c260f643ed8796890f1fa44668827040a25ac7f184db144a27543a6402f9172241433481470c8a08140a88bd10dc606647a88663157e4bc4097802f02062b4222fccd507d2216c7ef854b011e01644a8832711ca) (q (ReplayFast.packedGroup 6 0x1c9e22881668e43085c19e470989d237822fec0cb263e0502087c0d3021d16862d6850e821f0eb40874313827a060c05d425184a24c643f9879684f309e42fe8845181e20f46324279908a09e460742ed8b4e143213cc83d024d04a602883a3058a005c124827906260bb40948ed0872b03e44a142c580a20e8c2d080711ff212fc162824725720e52162c277058a09e22d0c4c50b42143a0dace0b045204bc0da814287eb0fd47e687c28e0f061c3c946f590662e8a374ca0520ad1b9e0e98d7c8817115c43e858f264a102c0df81bb20351b1e12e88c30d8d1b6643e88190f291b1e80c887b08c621fa35ac08d011204ba359c40d10c11a7e0e0905888c7118c3fc82be8d0b040c7b8468388a6375a32ec97f06f9118e54684628977185425d46598da64452323c08d0fea4f4a322c45716da344a2b3c8cb177d120e0978017090621fa294c1d315521be429e85670c120e34294445da63e04f215fc45d057d1906309865c8c734bdc59f463395ee18145dd462995ea18145dc41818302081230ecbfd166e0dc45a946178066215a300cc091aa62faa2fac0fd1dca38422f2c2b1131517563d487a706f9173e5ef8bc122861a640258bd086f70dec58e92bb16ad13462c184d08533270c14c45c78952117c482437998c20de21f8c3f117f5171659685b9165d16de7118ba88b570dac15a8d710079167e20b837c8b130f241be4153a1c2124a02cc05902a515de02c8f948183030402c89ce81cf030402c80e68aeb030402c8f288643030402c83208257016409540d58182016406a451b80b2030428d457380b203044d841198182016408c41c3818201640e1456980b20304431417d80b205f201bc059018200da020c05901820102127c0c100b2093a101c0c100b2080a075c0c100b203aa01dc0590075158e0608d568a9b03048ad454980b203044ab403d8182016401e453b81820164563423f80b2030411f45298182016496d452381823582284c05901821ad226dc059018227b20a4c0c100b2052215ac05901820ad221dc0c100b210ea26bc0c100b227c2265c0c100b231b2261c0c100b215ca25ec0c100b2399a25cc0c100b2276a255c0c11d9102560608094807f016401f449581820164495448980b2030474b420580b20812243c0c11bf911ee06080591cf5003e060800e88bf030445a4437818222ba13fc059018209fa219c0c11165105e06088ac880f030402c8c3287cf030402c88dc8793016406088d8878b030402c88ba8767030402c88d28103030402c80808753016445c43a780b22352033c05900cd0e4e02c88d0871b0164458437d80b223321bcc0c111550dd602c80c11cb50d4602c8c3685c72df41718b7883132884792818886973a0c60442bb85762fd218cc7ef2032101c4f142bb96de2e1c58e8ed716ad0ac68fb8b6e855b47b45fc42a38f3a161c2aa41fb91261b5c0fd429d8c4617ba14cc0c10ab2375428442878b1e206a130ccbd161908665a7875116a1006635f8018841f3d641a88a5683ff07ac35941fb9f0a005a060c0c11555073e43e887b22b202b20d6c39f089a3aba0bac3a3193903060608ab70ea22a9c41e8a9882e701643358e0f10b6193432782bb0a8605cc7ca4155a3162e820a5c83b1661047614e829502be05542948070809f20bc6f6402780b2009c373804e819f17ec46340b3940227fc66a8ca710b234fc43740ab85f202d2050c5a91bd61c2a047c6871bfd020e2d88dbd10064244560831f0fea005c0f184c3159a1c4203dc891150e36fc3fa820e80f30c7c1d68eac80ef020c03840758b1627d202ed2b90175015e0f187070fb6455a017c83317650036047800300ba302c5d9883d2769001e25a85d6800b189c7cb4003800a00bc66a83e90006216c68283351d0e389400381cf071900160178cd507d20174001885b1fbe00344a88d05064e0ef4129800502ea0f9c1e2912f06d20e2460f8383083607ec5748b7715223abc5bc8057107a46f2002ccd500063f7c1f4885b0a96003415c802b00b2254419388b9075224144d08075086e108c548814b000a00242e2407599aa0fa442d800d12a24ac48a881fb0c8a0012017ccd500ba000c7ef83e910b6152c00682b900560c6402c8951064e2e1c21192b122a207ec0ba88d5117227944db802f13421914002825300ed00be15c87310efe1ed200cc6c3002d000e02e831900062adc00c800d005601644a88cd507d23f7c42d82b90a9600bc03a92b103f601e4129821b1f2a00340158cd51fbe0fa442d854b057201640478335069615243bb407999aa3f7c1f4885b0a96003415c802b00b2234402e8ab7064e0ea41438005134101d6006802b19aa3f7c1f4885b0a960ae402c8019000600bc45c894d11d6017408884691a0a0c9c219800b07520e4c19f9301134100be02e83191806254468283e910a60c9c19a83bd02da19cc0ba83e717be0f141b488a103d6106c7824003803211a4006821112a2341466a83e9064e0cd442d802f000619cc0ba83e7039e0f1401c841b063e0df40ff8eff0215000e66a8fdf07d2216c2a5800d057200ac02c8951064e22e446888d5120a245c4968075000e094c1d489a10006052c002800903f60f0c1e4843702a100160068cd51fbe0ae41f4885b0a96016401588d5125a234448b88b9120a2544193821f1aa6) (ReplayFast.packedGroup 6 0x2ddc11483a5106a41541f98d390bb60f3c50b8a1112c21f544dd81d9194e25a420491fb061e21c478e8635083610640c686ed091500ae41a84c9165500a6014802b06890c0e29d836b08fa0c0c1f785888d4300bc605459f8a3a145c2cf447387063bea1e3c38d1f650d5e1f983831a8621243e186730ce227fc67b87a9194e0ad41c6828d08560dd2155c86f0d423f42053c0a706ad0256211809508e624041c682ab078d1ace21186a10dca0f02352c4e7002d003e00789108a8b151401643ab910a0eaa32ec32b08650dd61ba86a5080d18f6353889f10d90dd650089ff19aa329c1ba886c89f71e543ef881e89af038426b442f88723f0a0fdc89303f602b43fb8f9c83f7224c7cf81fa87872b7c7a3829b01590b9e173842e846f061c00e42018b62186c27d4069941623144ff8c4d1402254420e832d07c6371470483c3046e01a20abc157025704ac1ee41c387e6070c192820083eb3ba40fa44b5914239343594445863e1f22221c5b1103510be16f842e823b228444092d113c501de14d8295023a005c2928f1100ed10be3c4878b0e4a15042b8865d0a3d0e56221844485ab1ec41c641298c5a043c16a812885c318b431e42d583be0e520eac31f03a9095e40188a8834f12d4217417182560f520a8c3e1064e25944b1893912a20cfc1e1918505c2069c052817102a1066e1f08327070628945118a2b127225444628d45067e0f0c8c28477056611d412b817705aa066c0528cf28ac322442b04425925e0c32114c6f517a22e8c5e58751147d06ee22b87f5101e08a40dd842487f30fe4435833c82770eb4063813a8de72ec45d78d4316ed1bc693c80908da306fc36846d781023a2a2daca01133233543358e0f0b6a025a2e1c6c70ea22d5a071c32b01c602fc2e146c790662d1a35fc82719aa26647e0427f932609fa1d5c045075510961608fc706cd0eae3dc87ef0db221ea1aac3ab091638542fc862301be004c5e04047935e285c023423d847a10941aa46a986ee10a435086e508d91a865128a2b19ee231442486f308ed1a3e5ec860b261e181c283caf712be2e52264c5491dc1114634c84c8889f113c228801711221fd428344a5864a1292325cbf717b23f84707463d858a400400b4609863e4bba10acb171c0a2c62004c3ed11ce240469c8a1b138a28444b48a17127221c4216855907e618240048329029e0cfc19e8651018a085429446099a7228444b48871085a15641f983ed07ce2404255864f09064ba4195814e8bb7094c1f9883309be06145d28ba915da1d3c714859103a60e0469c83cf02f235f45088a1b143a1fac3f4842d0c12329c4e288c501022aa423e8935069a0194186422b84561bc2012c671004915ae4198b76838f071c2168d5c8acf0fcc50b8a251a7221641cd866f0ba91526419803d906200f2265cb4724ea04de21481c2807b00f4074802f175206145d18b7707e629545d3902d0e2e04dc5108aed09962d1c2a484290c7a3f92265c89b1ede18bc6d84137a05a2e9c09b8d248737273464d83c8807b2ddc69c8df3142e35c466a80e9005e2ea40c28a550e561d548168b0d11361d4c5c6862f10a20e945a3803d099610221abc0a306ad06260f080f90285036e06d931e827316c40c484b7209a0e6c02986bf0d8604e4778439b8b6241341cd858b0e0104e609c80170abe331a265c3250852212a261c88b008b36fc36b80ad0089123643f90691131102e445840a82331a74653896910e215647f1864f034a04620a6c96920aa0c9c418802f1e1a262c0c28e9b0dea1de434e864d0c9e130c2ac84a9029a3f8c38b872307ce298c2194483814a05c40a7415182a22404203440b88160972231c6bf201d0ff60af83d687db27342ac8406869b15ac1e4898c8383070468642e3814a193a048cc0917fa300c5fa871f0fae3642008c831106a004434b82e3069a00bc44783fd016e0de43a3809100963a1438c88331c523654508841525f2052a171c83305c621a43c842e3805e012c008869706f21d1c44e873105c50d361a6914086f320cc34b80110bb61e421a6d17101210c2e49384068123159c5ee4011802202444188e848257061c4ef40918256004437a809117aa222c185869918e90c2e008809117aa222c5df874f0255004641980108123024434b830b0e8e230c3948bd485c702dc82a832705c50c2e39480910d2e2f541858731016d0c2e34b809117aa088c41a83bd1b720b8e3bc88331062102471480331d364112111d07d057e21fa048c091009604ac53488310e9e3a12095cbd90d422eea048c12b0ef2088c1718483016e024482e802e82571d1c23186a102562f541f6883d030904ae3a384630d422eec52c856705c6120c05b83e30122214c34b804b10fe1b1c37a842108361234347834d106a285c50e883b127235c4462836b0616463c43382b3014a192c1bc812a88c70b8c24180b701221a5c52f8bb70eca00bc025887f10f61bd420d87fb08c62f642dc86a9091a0cb441a8b311aa20dac2658a168ecb120c05b809105c63b3482e448381221ca434b8bd50dea21fc43d825d08b6123424187f90e8e1d945db8bd90b7220cc38f8e29208a0c9441a8b308ecb159c35088311a4d1d1e5ed86a1177902463a3809117b91d1e2b387ab27121a863508699005e012c37a473190fe21ec22d87f50905))) (q (ReplayFast.packedGroup 6 0x14e413586b50bda03f4259873b09821cdc2d98055103e09d43b9426b81fe012c22b813505ea3d1c03d86c1107a45d43ad415980222eba09ac3b5054201ac4ef40ff88ae012c098829701fd04c689b823681ff20fc13e813110064d947a382910096115c2648fe902b203e4096813501fe005a0acc27d026201ec40193651e8e012c22b84c91fd20da412a912704d60564084426b80221f5489388010de204242c6825d0bf217ba12ec84914022eac4ee8bad0f461a2a098c0110096115c2648fe906d209540988f4704ba1f5413b810501fa005c3fa88a91afe09ac41e801109fa012c7148bab1092280466a8d9511e909ae0088bfd1c2e2fd46018d950f4609aa13bc25502623d1c13b83238096115c2648fe906d207dc06f8323109228044ff8cd513ba04941ad8bbd08420d421adc7d501be012c1148e3b00262f6c1a8863f1db21e3a1a8c0df0096216c6ca83df06b6344c3fa81b7002d0c8e008804b045229cc5fe8bc11c2e173c5ef85b91c7626740ec899921de193c32687a90efa26846ea80b10b3d09de008883d181d04c6008804b08ae13247f4836901be08a434b81bf015a005c084839f073204c409a82571782385c5c38b3b1a72285c0ec8e3b1c16454a12bc04b045209e442489ff024a38ec5bc8b2d0842350a12ac83d176108de1ea823707b903fe2ed853b01fe007468940778f2e01dc3ca40c7818e02ea112c01110fa095c4414223878a27ba08ec893088e100418f811d23f1076e5f6801123ba30220c2c29b08a647a20a6c7f7002d050e02883a3009616c4318880303121c4c385850f031e15741708692827318b45bb40dd80a220f4800883f02720614123814d0af6050c0a081db01b9053607c814c830b014413b83650ffa08940a6cff51bca4ae209cd00100a242547fa857b0b4e3fe41ae850d095a09dc11292b881d31d4441e8b32805f02dc114850100562124017936b164d00be1c18c5315d100ae0088bdf170e2bf459d8c090702334a008c833106200447318ba8802320cc5c6802b005e03a444780110d8e0e8401ec44d091a21fc111835f05f202b2008c831005e20cc015888f007a20d409c80110c42214474e83691dc207ec5214139876200aa008c869082a20d40748ee1227e00f405b801117422bb459582551ac900be4188833005600f405b8323005e06142048139096e20bc14190551dbe40b400683e9100e288c5d2885b029a284209cc835007a02dc3bb802b0c5e289a017c8330d8e40b41918185081200bc015803d016e04e45ea85b71cf10c8e015803d016e188481690a7106a04e43bb4255801a2672111c87b266e02b2015c02b205d07f626a85b91ad50586006906c805720cc4178edf106a0584015803d016e2114595818505062ddc67083270452285c49c830b0d42222c19181fd15da0e0411188311ede0952111c82f1dbe2ddc0b0802b106a2cac0c28283007a02dc6708a1712722114114830b0d420c8c57681d303fa222c91485f91afa1a5c1114323807a02dc4178edf001a26740c283230c4a18d42048e6f23f50c8e445803d016e20c48d9933b174d0c2e34e904e8607012c11442e38b922dfa0fed3e5005600f405b91f5121d0586522802b906600aa01ec351130e00f41db40d5944a03546ad403da0aa0e94363836d02c20b8c19281fd007a08e44198185081245344d08761128a2e34792832282c30c2c4178edf007a07f41718303005e00449228a2319aa20cc0b042e385c615aa1a8c2e306a215aa185d0551dc21524185835190660122185c8331dc241542a48ba926e21d6c418813882c300f40c28bab02c22e8a105c20b09c10c0e0fe803d111e111c40a42e3905e00f426f872b1dbe00cc4198ba914aa06140fe84091b5e0e9436382e3005e10a42d5905485c73b7c0fe818508120e9436380e9106a0a0c4608b2a847b0c2c14241fd906620c48af8833009200ac0248b7710622e9c5d4818504522e946f78831007a0e94363882f09863b7c0178033133d05865d68e21174903b6192854c814b2de414f8ae88147085c2cf403d9062028c7708833014a012401e9052814b20cc5d4883326f5028e41980a300924472051c835106620bc76f8591014a130c5d685d916ee2e9452a818504520a0c1d286c7077a211459583251a720fcc1b585eb142e284450d8a1d10ce35c44ea8969138a23145d4823d01da047c20d81610d2e1a6c44183e7080e1f544bd89010906028c0fe88270b7e0d443a68759094507f64c9865303fa12a421940a39ae20dac19285c10146264c3a08fd282c305842e082e282c30dac1bc81611552074c2ce8599060505860b080c486f3074440586fa82c3239447383c9134e11643ac8610823f2ddc595836b02c20fc40538a03018a42ac07840ed823e109c0bc40a5905e3b7c4198b7714aa06141148283074a1b1c1de840906f22e8441a8b2b064a34e41f9836b0bd6285c50888671ae2264c4b480ed03fa193c32680a50b8e120a2c8c82f1dbe20cc5bb818505060e94363802f0b2211b45118cd51a7241522edc58f0b061c321d2c833074914ee0ca8418899308340958e128817383c42c8b3107e62df21d2c3a522390fbe7238070874b20bc1d243ed99360fb2004c3f31a720f3c6be8a110fd20744653800908de21c21d2c1851dbe012451a802b081600bc2c88ba50506) (q (ReplayFast.packedGroup 6 0xc404d801f04f21fbc025883f106e21ec141908311261bca018c01f0fde1edc3ca81650096161c35a84af1f021cf200fc7ef0f6e1e540b281cf003e00c43ef81710fde1edc0b28795006202b4441809d002e06f4948409d8fde220c3db81650f2a00bc0fd8585230603f42fb402f98d63f7414d8017015a05a200fc7b70fde073c44281fb0f2a0594025801f110639fc017845708b60f4c1e6801703e620f429785850a4a17dc34681f52172065a017c7ef003e220c20d87b7039e22140fd804b002220f441f828309fa00ba00fc7b70fde073c44281fb0f2a059402586d5015a1b4c0f9829b020e0a3c41e881f0d1a153c41f853500e2104400f816b032d00c602581fb0c4602742a7857d214a12bc018873d107e281204ec623103e0ba415e809d00a2143428784e7095d026e008809a830f00440258229178216e42e78c091c2e19320b8c107103d05a62978585263e17da0b2c7b70a15055e008804b17362f7c42788851812385c0ab8ec1175d055e008884f110a30241a781fb170e21a45398697015a21dc2fa82d30cf62c7459d927910b635f41bf80f9142e07440e58963138224e440486f70b2e0f241d9837d12b60f9421f83048263004409585f90262454c07e85f3175e3b0405685f517ea32d458e91f30f6e1d545f541318bf21fbc025813101fa17cc27384e5057e220c1b380ad05e20a8a098c0110bf2012c11487ef05ae2e1c0958bdf1782303c2dc883d17d6055c6388c0907c6328c50b8bf50e2e264c193813082af00440958097163a20f45f5804b04522f042dc87ef05ae2e1c5fa85df0263210459d4097874601440da402b80222cec19388850fde0b5c6049279009604ac70b885b142225a450b893901f227044b18b8717be29cc403822915fa025c015838103a6433c6258697083e219c23e82b7175e14a432685bf107a2fac51b8217061a10cc499412b91220c6207cc0110096335400680b700f6385c42d409780220b5c025822911063d1c43d841b16de224401540898022011c60980110112011c22b804b01f2210404b808d02ae0bc47f48503175d025e22b804b012e13247f483990692344c32281b7015a221c00b40f98022022403d804708ae012c42181690256025c098827d02ca1fd400b80f9020a00d419141658022012c22b8089008e210c0b4812b012e13247f4836900f6037c7a382d70d2e06fc056810904ae0e8c73a412b802200cc74d807b08ae012c114808d02ca1fdc0ab88931e8e09f4178829701221ad47f48a171432040c07e85ed06d233dc46783bb02562ff45f58bf50f1a1d4c2888b9b097e12ca0b4c011008e0a92048c03308150226008845706ce011c044824719d102260088089008e115c1b3824d0122304a044c011008e115c1b08367009602340448165152e423c17c82f11e8e0f541ee84850692061c1dd82d1108605a40658171009635dc30c86c109d63cec34884f90bad05c635a807b18250596044808d08ae012c6c590cb05ea055a09ac01118122ff486d8bea812f0ed409a81708123115c0238361072e1efc1b3824702ca098c03d8097058202b40dd8091025d05967588e4527ad025e00887bf00f6115c1b083a3072e0da402383bd069e012c1148f470faa1fd400b819903b600cc2058a1719ee04ac93c80968257212453080ff8ea21a3a04bc011009608a44348c0917fa2fac6618bf5170e2f7c70b8afd10b2436c0e98a1902f2233c16f81650dad02462c0881e808f00440f68adf08ae02441b382f10416384c7228d13028e0d841b48255009608a4434883d107e083403d824d1c520e8c3df873d09fa03fc095841524f221245008a0919ee335467f804717562ea45d2840b14721c7c04b8ba0841b004441f883d03da2b7c22b809106ce384c17882a100d601bc1058e4504fa344c1b0836904aa012c177925b02d2005c3df82670e7a089437884cd0faa16342c1850d0bf209720f6c45701220d9c0f6820d05e20f441da41ed8456097c22b83dd01220d841b382ef107e1f3c3df84851236098411b81ec8457004412f845707ba061c1ef809106c20da412a826b211e0e5c1d187bf05de106411280170b1e16342fb82750456180c00891651092280466a909d045d09d6008920f02b221245008cd5232109ae12f883d0eb508de22b804b0116023411b824c84c3115c1ee836700960bbc11b91bf0022115c1b0836715aa432c7a384851291097e22b83dd030e0f7c048836704aa012c3e6825f04c209ac12680ad0042082411b873d011617dc2f884f709d509ae12a809104be061c3e6807b08ae0d841b3808d152e0be41758275103e1cf42ab826b0b6613d42f94275868e1ba2135c55709fe16ca130c07b08ae0f740a3826084bf061c3e6807b028e0f7c22b836106ce423c12f873d01fe098641e812b809608a44348e29082a216c50889691cde193a07fc0ad0be23d1c2fb84f70fea2942048c4570096024409583d4812303fc22b804b026a023417a82f105d23d1c6c5826b07ae11fc0488a870d6a040c41f85ed05a214e425984c10e6e3342048c0110096115c07f813505ea362c178826b07ae11fc1ef8fe906d23d1c34b827d01be21a445486c104c20e8c048883d082a483c42489ff024a178c5d04261802220f4130809084d7012c22b80ff026a0bd47a382e905e2023491189df00da) (ReplayFast.packedGroup 6 0x23ca068c27923be047450b8a1b03b233dc4e28849024e0e0c741827908d205a41b48bd917ca4c543358769002603442288b9501be3d5a0b4c751166621045d3415782ae09e40ed4157802230245f58bf51c2e2f04158871701d316e482240d3802203ac724816d0f7a1eec3cf8069002a016c00f87ef009608a4403816901a62f7c6048beb17ea385c08e8717142e284450e8939118a03a42f28165037503a600880eb16de007c5f5805b08d2005409881570eaa257c58e40d38096073c2fc80e901fa17cc852879d1e0e08ac9308ec101a61b4c8828a51031e175a115c4e7057e0d9a074c26502da012c11491df023a285c50886df002224e423483e3045621046dc8b5d045a262c0748e8117ca1cbc6fd422b9082004402582290b7e170441583e3022211a45ae92011d0603a45f28b510a9a2cd2074c04b20161d44074865905860c44140827d0aa9073e0258229039e076e8ef811d19ae076a0e7c1cf002203f4427804b10863b0467d80ad10ee42941198366839f03f4427804b0cf63f9c43b8f070f3a42942fb4169802201a400f82a50022012c114801f002a01a402d879f01d6082c3f78169109e047450b8cf70456073c5b7422b841a089657b82198ea22bd2106c38f1371082e0088c6683eb1d4457b41cf82ca00aa0b4c01108d2012c114816908360ee444186971682412c33590ef117e258c5b7903516ad05a62348169037a073c53087512619073e2348169037a37645008cd5023a477a0dec01117be30245b78cd315f904767df8e0f16c903ae3dd8e490f3e016c00a801f0fde012c11480eb037a011408e8817039e07d410580110bf231ac369820d222a17bc2f88a83196a13a4642931e841b17e493084e7059e09ba105c7ef18d61dbc62b8016837b03ac00a82790f3e01a402d801f009608a40de91df03eb076c5008cd510ae383c0f6cc3d14b9076e6128218837b03ac00a82790f3e01a402d8469003e1fbc02582291e8e115c34b81cf037a285c0ec8cf710920da41b080df1c76049a0e7c06901d6007c8ef41bd90ae102c420828281d70044724879f00d2005402d801f0fde012c114880717be30245f58e0f1c2e285c50e8939118a06f469a80ea837b00440b6804b045216e45d78bc1023a21040ddc01116ae16fc2e0882b14e611a493c8b3b16ba0dcc7f8854d042e08740dbc1d302e312ac44440eb802201a4604804b0f3e005470b8e490fde4114075811d16ae0c9459d816590822eba095c0ad10ee387208ecf4707861c1c05640eb802201a4604801f0f3e005402d804b1c2e41141148bdf1c1e286c4e28a1112d2285c0ec8beb077a39240b687ef0ef22f042e781870c9e02c40758f4717ea42c43aa8b9b163a047437b85e10a7a13643c1411d802217e404b803481d700440348c09003e1e7c00a804b1c2e41141148bdf1c1e2f0450d89c5142e07645f58e4916ae0a7c1928afd167603445fa801117822f7c5ab829f15fa173c8588b9b0eaa2c744208355181e3aea02dc011003e01a400a87ef009608a402d8b8718122fac16b81fb17822fd42dc871701d61e7c724812b023a4f0a095c0111c2e0ac482240eb81d60044034805b1faa2e1a075c011003e01a402d8beb170e2fd438b804b045207ec5e085b90fde0b5c00a82b1105a265c6ee818680d31ee444280150fde31c40e786d880b7016c7ea8068813b09e4079809d17ee2f945a88bbb06e20c944248a0113fe33dc66a89a1147643bc62681251baa09c438d87b1058e03aa04ec27901e61d445f68bb914ba46b44248a0113fe282467b8cd5133243bc09289c51baa09c432685431a7a323c1e386f680d3007c00a8c6500b6007c36f81fb003e012c11480690b72049a034c01503f6007c025822923be01a474286991be901a600a81fb04f21fbc449801f009608a4335806913823a0c37b831f21ed01a64cc864f19aa1afc65183bf1341016e00f8656802b05c400887ef003e04ac44886ef00b600540b2807b00d2278c025822917822fac2dc8717013a1a5415d41718fde007c09588910dde016c00a816500f601a444889e31d060c5447e900a80d3004444889e317ea2fdc5a88b8116d20ddc0348e83184a1a54919401580b6224403d801482cb01ec0b2805b17020044025822902ca1fbc44886ef00b604ac8c18bbb0b722da45a8832d17ea007c5f28bf714ce106c1f1837702e2200c00b8199036606dc61287c3140227fc4bc87b30f62313409289a10e361c7407541b780222fd43198d07246505c63f7889102e21a5c43d4171802205940958bf516a20ddc5b48bf707c60044179804b045205943f788910dde2eec2dc8bf517ee45643ce879f0a221f0c3ec8633246619a40b841658022016c3f788910dde04ac00f804b045205943b7809d0b6206dc5ab82b117822e1c5b78beb0b721c5c4d082bb128a35540b58afc836f1fbc00f812b1122016c0b2876f002a02742d887511036208c5f68b67169e2dfc3cf82ff06ee14da0b8c5b1112218c438a870b03ce200c72490fc82d701443188faa82d300448748b5705fa2e1a0b2c7ef11221b1443d409da016027202dc89100b502760088f8d173500c60088bc117362cec2ad8bea803f007c44887ef006239fc5424031803e224462d401f80623f5401883ab003e026c13c883d107e004402582830de6420a018c011107a))))) (q (q (q (ReplayFast.packedGroup 6 0x28945958cf7107a03e2130cf4904bf257c823425d967a02741c18b8884af03f41d18362818f4c7c063425590921d44486931a80072a3c0018a22802300442cd424d80223a7a11bc0110de508ce008861c845f00445ae422d80220dea115c0110b9d08360088600841700442fa4059802201620fac0111cc907ce00886a283e3004430141ed802218320edc01109f902e600880b88267004409941cf8022330a0dec01125b906ee0089258832f004493c418f802230520c3c011241d05e6008915282d3004447c400b8022002a0abc011148d00d60088034826300441dd40ff8022229207bc011170d03ae0088bfc81a700445ab40d18022229a066c011108502760088c08810f00445cd407780222f02034c011181d016e0088b3a805f004457e402b80222fd2010c01117d5007e0088c1280372b44224801a802b0a342ac83c88027004400f80f700560344034801500b6007c3f7804b0452004c010802f01fe477a017d1df04f2350c03b8751005d01de13c8d4310822cca010c0110f2a14bc2888021009630240c380d31c2e265c03b876f143635a2009c01100560344034801500b611a400f87ef009621040098e8318122fac58e8b3b1c2e0dcc0988b571fba0a4c22b824d223d004e420804b0452007c00a806900b600ac0438013013a3c4c0ab80cc813b004401a846917be30242e7927915fa385c37340138022094c420804b0452007c00a806900b600ac04384690fde201c0098bdf18122fac5e092791676385c38b85b910b6285c50e81d9132623147b38327024e2e6c05b83a300a218b40da8f46802721040258229003e0054034805b0056021c234880704f203e44ff812501d610842dc811d02ae2f8449f905f00260274028862d01be0e8c0f841578096055a08ecb3d0cd62cc207cc8490ea20e0c59940eb9082012c114801f002a01a402d802b010e03443f780eb00a218b43ca80f90aa2168207cc535214a0bb2075c27920be350c5968b311ece2ca2066cc3904da1a6445f8218815b0fdc0e88d7c810f00445ec8bf517ee19ac13c8d43005f210459a402b815a1fbc06880f9008a01a400a802f005630bc384402f80960a0c3b788830d2e03ac5d8402b8fde005402d846901a203e40158087080a012c034868d0da6220c6358fdd0f2e1e5403b83cd0a4a00bc03881f3019a065a056c8410057034407c80ad005601a400a805b003e477c08e8a0104ca05e43a8900b02d202120bcc011003e0054034805b08d200ac07c80ad23be04745008b5d109209940688bd9166a24343038b9502d34a4c110411d809608a466a811d17b222f459a4165964622f45a6411d8096335408e885b02af1d4452e411d88d21f4a07cc02b010e01a400a805b003e03e408e91df002211a45ae8c65009608a491480730cd6328c4a289631402285c42489390bf20994303810d16d22d4459a890d172a35642f58d4700a227da086c01108d22d749148db90ea2402c5b38311169e021465b8d5902f202f406f81c50219047600f811d0055051e5ec8bf70cd64baa08ec84104c903e6234804b01f2210414191df023a2f5c5f29197142e33dc805820d12be2bd208ec4690256047450088490ea21da41c785068257004427e895f24c104761418cd519c202da07cd1df08d2012c1148073140203e407fc66b03d903e607f8bd701f22cc207fc469041a03fc5f28af512be402a07fc4690ed203e4571895f165103e623480ff1a8500ae008808704a601a400a805b08d2007c0258229100e2f7c6048beb1c2e047493c8b3b01f2258c09380ad00560562093c01108d249e442d8a1712722cec5fa871714e62d5c5ae83251af2264c10b821d037612ac0e88888815b021c3f78f47030a02b2015c01100d2016c2348c09023a49e400f8b3b01f2258c02580151c2e2fac5ef80870452201c5b78127109e00ac2fa8ec0824f00445b7846924f2216c50b893914222cec5fa87170bca2d5c5ae81bb083a0fc208ec01102c903be273829c81d7012c11480ad02560a6c62c83df0f32051c42d85110ba21942043c7ef010e03ac62b8011002a007c08e801101d6012c3f7801f002a01a402d88830d2e03bc09381310cf603447418c0916de2c7457e8ce107c6286c50e89c5118a2aa47ae8a0c826300440988e83167504c60088469229648ac50b89391d062fac8b58b6e824f00440258229003e0054034938f0cd60d2a08ece8317bd03be0088eb701de3a0c70b40ef9d0600445b78b1d245a4d2a075c08701a24562043c7ef010e034402d8469009603ac852806f0a9e4f4a075c7ef01a21e52043c7ef015a220c043876f01a2016c23487ef0f2a0c3c07740878fde02b4441805b08d203ac043846081d71fbc4418069002a016c00f804b045203ac2fb40ef8afa191a075c41b01fa3a0c0088b1d15fa0e2c0de407399aa012c114922919462d940398b3081a700440258c0916de385c0c385d119c10346075879f00d2005402d801f009608a406980d1041603bc8ef8011041603bc01a8469023a19ac50b846519ee08340fa40ef802200d46048b6f1c2e2bf42e783e30dcd0346008804b0452007c00a806900b61e7c07580d302ae0d3c724811101a229cc5ef8c0917d62dbc5fa8e171782173c08e813107c61c5c2dc90ef1afa285c5088993082626740e583331c5e38ec07784d908be) (ReplayFast.packedGroup 6 0x4417281e5801a41ba06dd3bb107a01c40f280da83bf077c1b14371828a288a14ec29523560e5414e926c86df09dc1ca436d895629d4219435584ee0b041aa436b9c7e19cc39f43678d2e0a921afc795061e09b4038435b828620f419a837120f20522065d31f01961d2a19dc0ab1f5107464368d630ded052e109822d045e0da41ad814903220c7c18581d10ed2052a074c0e900ed07461b4822f045a084c1ad8191063e0c2c04381d102910c2e0288fcf059a09ea109c3351f6e0c2c02d419186b6084c0c7414593a233544d08a9510b24a2c71f85bb00ce0cec4bb802d0e69036e311805106be0d8c0a2801701b6064417b436381f60d7e311894686bb01442d286310916382c716435b907a050a0a6c893063e3ea450f814c86ab0d241a8c27705220a921a5c8a1081a103c20187c70bba16bc23390fd0f8212d206dcfd901b50cd619a883d168d0cd619a8148815701e418f80aa866b170c5a8408d863e023405a421384261d5c29f8b3485770cd41c3803880df2d640448b7080d701bc03582ba86930a041418070868f14342c68faa80ab2b0402a93cd149d0cce2fc88db03e10a1e2d4828686632284222432d85020a0c038831d1142287c412839524ed0a4e0b1829305450c8e2d482910e210c6602d88a101a608b41b7831f005e287c1ca89c8862317e481181ec86170dbc01741238962048a17ac02b09aa37444ce883f21be016a105c20b1d8107f6115808700ee05e40fe413b83ca04ea16fca4f103a0bec17a83d484970c6c125423984724db211ec2df04790c16220926485fb026c01042f9864a02dc04480d285df0564177883d00410a5e14b8275002d0bce3a9808685e3021c0e8c7530055072e0e881cb0b110bbe39581cf809e073a176c5b9140216d43d390ee85d70e2405b800d15fd0ba60d1801684d32c9c025822f1c4a0e245c08ae918520ba45bc82cf200209a2174c04b045e3894593838915d230a41b485d90c6e2dd40288de90c6216c47d5858d09c62a8478d8b7704ce42cc90442d783ce0a0c38642d18c62099c13e9208859f006430f400186520002056c67301590b268518640858b173401042c180d62a4a15fc63b0dc10af631d86dc857718ec349401d8c76007215bc63b0a710ac631d85348453199411442a58cbe08a2151c6630451036606c822882b7056c11442a18cfe08a214fc68104510a7632d822882bb0574114416382c608a214bc6cd04510a4e35e822885231ae4114428f8d6e08a2141c67d04510a0633c822884fb19dc11442778a6208a213ac6c9045109be299822884db14ac114417d885216aa000c00102f908fe945823e84d719ac18542678c5a0b12042c085004104ae132815881cf04ac034405f80be039a131c69d0b950986224906281df1b4c077410f8c5a043a12fc8931a31095e1b58fc88107224c04141c1959a0b22011c893004503d644980f4836b18ac2e941a38c36118a0cfc629004103ce0798cba831318cc015410b82161d220c1d3150055052e95a8086829346b40104143a56605620a0d17f0d4104e6919802a81bb2984010403980722a2a025c04b07062e04025838301ba09a208ed0d10382095a06ec04b0706309c712822f00960e0c1c48ae906d21d445bf813901b9012e98a9047164e0e3c571804b184503fe33382288097012c84c93148097012c3168b2a809703fc0a1801324362c9c117811d164a012c31c842304521a5c52b819f165a187c59840ff964e08bc712900101fe4c5208ec1430026486c593825d1c4a0144117836902822cc44af8279165a06d441d8d5b1a222cac3ea846b08de35f408e911b045105060a18013243608bc712900100a20da40ab81890b6237a40a48b2d03463c6c271858b0306106c52b89cb0451012e0a1804b045e3894800805106d2050431c86971d7e052c0c485b11bd2068c28784e30b0a4dcc9d69065099d050659393151c4a08bc07fca2501fe33dc4af827920fe03e207fc149045e3894593838f15c6050c98a8369144628ac66a88c50eba2ca402886310312068c07f8013184503fe2d28b27071e2b8c3188e2500a208bc0a1825d06d2486c705850d09c6161407f8c85257205040658b2a830708bc1b48e072572050406586ec81ff2c9c59292292456108c7bf86690f3e1c2c38680ff038a207c17f8478829308bc7128b27071e2b8c98a83690eba2ca40288631031213440d14143964e0e3c5718e25045e05240a181578c3e006412482568293060c1148b2704ba0e3c57193151c4a08bc0a4875d1652257c1308b2c8293060c114811d16622cdc593825d071e2b8c98a8e25045e052490d86cf0d3a055c51483cf12be27142388b290c0e1be20a4c229023a2cdc0448073133a097c9158a1112d22c9459882290e3e290459685c50296449476184b90c9e136419887a70f520522130cb311d1a0224039899d0e8644920a1c183262a2c9c1c78ae31c4a08bc1308e8d1f1e050c8234183a62a060c6104261965a2c9c98a8e25045e08a41c78ae304c22cfc3ae8b291846050e8008891028509867c58a250eba076459480510c6209842698ea51841098635588471c5d060e59b8b27071e2b8c98a8e25045e0da4025921b04c2055c82380511bd216c43188fab0a1e1ae42c2858d1e364674330870d030601c4263909682af2cb40ab8b312766)) (q (ReplayFast.packedGroup 6 0x6220c0c0330dc633544ee8a950c2e21648038181133615043ea8c82870f3a6c2dc809f14463e2c80387d51335027e0198cd513ba003451d89a1152a185c552832b0cda027a1c1c61303a90d2e450834b21ca2b021bdc627212247443ed430d91421f6c40d881d0b520dea159c61307b212447978016813f0df42cf8925013d015e1a590b30d0e1ef418e82b300ae1aec3ed42b38b622a6c1a5419ba59e07fc06c90b313ea1ef418e925080df04ac50089ff13424be4192806e82a3494c5ba409582562e2453b8b7123760c9c1f0819b1b320f0467581510dfe067423b82db0ae624bc186806100ca0acc47d8094838710a40e14339a1a64572190c217047905be10b872f0672158c4d0406380c6285c4e98939000d018e61f8a11194e27341f98a17127200a450e88c512d2286446787190642241c497816f05b2018c28b81d719061e3408d87e70fca2b647bb830d047a3cb21bfca09138a27fc6538a0119aa383c335879f03a1059e0928ca70b721aac7c58ce7035215640b341cd87fa005a003c2a9043a3da48598dfb017a001c39a416f925e26941be82d90cde07340b7860f0b721aac3274321939a0c8421d896e86f70c5c00b406983b6120403442cf914207ac43282ce867f0cfc618885e86f30c7c84888a1073a0c64139824915aa0064807437786162b021b9c8a108822b04848831f073a34cc0e0831901422b521a3c0511bd2475c1a385850f290be6095832705f10dc622080b686170c7c1d6830a86c720341ad435396560d4c136415d8256420c0c5832701122d9a046c15d1c9202321adc28f0c3616c4964870d05462284966435382820aec9678de900f21a7c4e440cd825603321a5c61b0b624b2438a870300310cee09591dc83bb2284560831f21221e7c72487d50fb607740594335851e17c217ec40105f90cbe0958b7f17da00cc61f427b84f62cda18cc1e30896126217ec395092d098e30d826285ef2f642478bda85d33bdc37b86f9069a018c24342c182f6121a14ec29d04ee0b02163c211195d0a6607e829903be2b4435242998c4630aa13dc38915f109b65768389165509a634b85ee82c70a5c06ac0d50546058c00b426387b20ba2126c391007108ce3558b8e840f08ec14482068087010c09740f381e62902117d1cb16d22cd426d886f05b61bfa116d001059d088e5dc93771f15084e77584da825720dc41c812a841f014422e41fd81ee0e040b4802f02ae2a2a0a1c14302ae38920eac28f0bdd06e60eb8fcc83231e4c00b41799616055c5a2416784461fb20a6c3290cb9052e9f48bf8829309b4114808d811a058c3ed414384d20e3c9834141870609a2052c03516862df44248d670149036e34c869d1789023e0f5862b011d03660ff832f0a4d01d67608eaf00ea35da06ac277054902ae3c687890fca147a04ec26d0f3502360ae82e515720362018c22f045a0cd4109814b06b632ec02d832503220c7c046807700620c0c0a080d50e92050c05585fb00d205e441e8079016a0cec0a4802b048a225c04e825104660bbc1b893b281570d6c04680d504561d240188303028208b41178191063e016c0a58213066a0da406d8051015601e405a833b103e091444b85930b5a02740a682510021053643681e5145202dc4e290e10dfa071417b40db86b600ac018830302820d6c06d87d5010e050c04680d5045601dc0a6833481b70d6c0438143011a035411580310606050403b833501b600ac008814d89aa379c0ec89d5029a179a06dc0d500620c0c1ad822f032205040a58213066a036c116414386b6023406a822b00620c0c0a08191066a016c192814b042608b41178143104e02ac03c802b26323a8c3cb80ea8287050c06a803106060d6c0438827011a08ac3a4814100ee1f544368a2503b242c4015414386b60644117814b045a035418f881f0fbe1e54126823281ab00c406a827d028503561178191045a052c845835b045e06441b4822d042607540f58031060627241a5809d00b6035487080b7001a288c233841b02821f5417d8875002e1a5c0dc82a2829b0d4c3a640d591420a048988323072900c61ad8031009f013c04e4031811a08b41178191063e201c19a835b00b6052c109811108d205340a082fd016e00c40b380d500f202d401582450e3e094407540d58e9219ac03b86ab0b7232ec0bc80d503b20b1c1078a23145233544cc826321de271471f827102e61ec4779416783220d6c0a58319045d00c61ad80310055035651280770d561d240bc866b1c720a62018c35b01360d6c02d8335064a023403b85b91326289450b82fd016e08bc1168213029606440a68141063e32ec1b481490062014456080b504f63f3c3a482d304220aa406a8e3f25163f8c0b3403180ee016c19286ab03fa00c40f581d50bf2056404790e085fb0d6c0468077045e08b4109814b066a016c0c8814d02821aac001414d863e224c393814c85cb09bc3ca4167874e0e4c1c6892d080e0a2471c8a251446264c255823b040d036e18f881f009e027418f805b0fbe036c03685a302ce02dc0f287d51569059e18f8395156a1f6c409816681b71f7c9d088130f2902361ad802b011a021c3a982fc811b08b41178191063e0d6c02d814b04260cd41b480ab00f23ea405a8eff103e4c6412293831126225c04685ad0282027406d90d30f2e) (q (ReplayFast.packedGroup 6 0x381202ec08d01ca0dbc114404d84fa22843098383051e1c3c38589551f4207a42d48a5109d6035c2eb4025825600045f68bef100e2f945998a6317ae02145bf9169004a1a74335826b001234e413c8cd51d0603b48054025825600045f6808522d22dfc5eb8bef100e2f945998a63009a09e48a08bb901f20d5c6a187c3015a29c45008a0b004a19c435986a90f3e15dc15c87d51a0a23145b38b4f1f9a0d147ee82e5011a0b8c05e805c809b2dfc5eb8bef17ca3a0c80580ed19aa013419740ed82562dfc5eb8bed1402288c42480dd12be2d3c9109256809b04ac5f68cd5001a34e45b386690d5201345a74085825600045eb8bed17de201c5f28b3314c60334042827922822ee44248a71140227fc74c87e119aa26640068ca716ce21c420d80e50b7205ca072c0b5011a43841eb4085825600045eb8bed17de2f940668e8320160c7c05480dd1092021434e837e810b04ac0008bef17da2f945eb80cd1d06402c05480dd109227fc6538fe3166628040068b67189a2bd43af85d914c600940428057104e20a43a08b4f01ca135c1ac402582562fbc5f68be513fe329c7f18a0119aa38fc4ee8a6326ee2f9c30b803310da21bc01280930d4e0b9c2a940a98c2a0c7c02883ad00f204a41618166810b04ac0008bd717da2f9459980cd19aa34140068b67016a023402b90e107b62d3c0c589a101da02141fc80a881db01e41858250815304ac5f68e3f13fe28246538c4d138a3f8c21781ab080e0ecc2a988e7122a13cc338821f10ae32bc05480c50c16151c089814b07ad015e05a808d255d000609580cd00ae000418190830ea22fdc5ec8a670cd61d8c5f980131d36185c0198a17143a192c3b58e83127233dc462900715ee212413c82210fee40045a88325208a17042df80f117020fcc23983071fe203b40bb821702e103c6449830b1f5100b6192871707260e9c255892d042e081a000c01f0256015c40380010ea22fdc5ec8b3517f22e0401683f31d06401c0788a01144609544af8b51247a33c423640f182562fdc1f98cd5001a34e461f8b690cd219ac3548033009a2d42000c7510001032e2df866b0a42194205ac2a10f760522057c66b0231027e13b80fe809b058c046879280030cec4038057019a2cd45fc802d0002280412a8e83075a401c18f8ead0586077c0878eff0412032a000c09f00ae201c59a802d14ce2f6466a8d05251638fc54a839311d23a0c803831f0002289467b8255009a0a6477f9301058e2d42000c0cd00ae201c59a802d013e401c30a8e83063e00345b4882b00020b4c2ac80ab16a202d47758c4f04a902ae1ce844104d21394485400180ae201c59a802d0bb2335454a8a6717b24a2c71f83a9013e34141c98e83063e0004279800d16d2401c3b5837d12fe24941c689e912b224744ee846904820a140558bf10c7a023426d80af083610f412a9239069e3bfc19c80b48157209c3d2878d094e02aa057ca09138a27fc6268b6914ce0e344ac88ef1056201c1ba84db0b2a2fc420d843d011a0d6405780f10c16342c08983d707be14b2000c69d09560004026860b06fd027e0668057100e2cd40168bd91d06401c18f8615013e280412a8299075a01e4161805102cf02d412285fc813f3a0c5338cd5001a4a2c71f8a9516d20e4c04f89a11d361cb442b8e0f0cd226d40b1409f94ce0c940a68b51093a0e74220890a805b299c5ec914904f22eec4248a0113fe282467b89d119aa341465389c51baa4a2c54a855907260df44b9809f104e20ac2dd8563042e000419e87690a4600b477b88550e69027e0928ca703524a0202bc0cd00ae420c3a8809e8297106c984409f803e04ac5fb8013112200cc04f8b8107e63a0c3e185f9200e16c46de880315621c4c18d8d1f002e07840d88cc90311027e7418083200d015e00f875100ad018e3ed818480af015c19d8e83019a2cd45fc8b81013e258c5008849200e17e42d8806304fa052c147870d038a441c1b1923c829709f42d885f9170206248eb829105a21c3491e81c5220d018e02b833b17f2027c50090070ed22e044b18b3507e6288c0ce8849128a201c7418253019a052c0318779045e0acc5a8923d064a084a031c5f907e61b8c0198bf100c630fa0a5c5b10bf22fe45dd81890d5601448eb814b04ce382c3449208813f2cd45c083f314ce1b8c66a800d1aa62a5461f8d3916d22fc43cf87b10cd2027c102829302da1f6c1af409f966a2e041f98cd51aa62fc40068b69187e34145338807019a027c5dd90070e660acc7f88b50813f335454a8c3f0f622a941d488eb1a0a0fcc75c8d530b7226841958733068a031430283cb02ce27fa02bc751013e3a0c0ee805714010776066838b0696401a02bc33b17f22cd404f88a11d0603340068b69200e015c0ee838a830304ac06686270b62424456083770a0a175c2c68eb101ae13b204fc75103022284066809f04fa0a3c7d09006813f2fc45fc8b3514ce03340c086131d060c7c450833b013e2514511900713362b041bb87d515ee21b443786970d5e106c7d08ab10cd207041548d3b073a285c50c8b511272233c1928eeb190638d428d409f9d36228466a89dd0c2e401c334899b01421f544028c8305a6190c04f41818ea23a0c18f833b14ce2cd45fc8bf117760e2c50089ff0302329c3558559070d0e2e424900706ee) (ReplayFast.packedGroup 6 0x4a2c71f838c801f0004007805b019a01dc11586a10e9200840278cbb00561c5c3a9802505de03ac00893b31b02289451186710ce6274c66a89dd02922a54641837d00ce05bc4bb9138804b017c05b875515161d4c38b807704561a843a4804f197601043d987b10e6600945128a23145224e46b88cd51332271471f83a9004e23ac02c80d3064a26841a085b926024e34072405999760df447f80b7010e201c03b822b0e92013c0948057005e00d4335807d01c6053c66c402588d221c420d802501ca38fc1fd86730b72284402c886680bf1d545458753010e01dc11586a10e92013c65d8327001a04ac4ce8a2301a63f8c438855910da04a411f8743005e00d450b85e721d624e402f8217191101061de84690082284465388710836039433585b9208a016619281188083215c707866900b900963d887b306fa1e941de880708d23f8c2ac83c9034203940678060801f00040c780010042033401586a10e92016c02787170ea61d540438a8b0c2a02a401282ef01d600440078705077a010450b8a191422274c4678ca71e66320c7f18e051ebe127c3538735043a0c82020c3bd010e17640278cbb152a4a2c71f83a700ce0e34496897d0082289451189d513ba3ccc64182dd19fa15bc25084dc80833f8c7028f5f0d4e02ac203843901a50096017875515161d4c043871700b6013c65d8779004a003c1de80410d3a383c38290ef142e1fa43f58745128a288c49c887108360164069832503560d641f3840701c20db4493821711ae0cf4157828880b305cc75485a70975003e017875515160c7c3a980870e2e016c0278cbb016e04cc193800d1fbe02fc5118a171fc63c3449c89931912084410b812b01a60e741398249001e1a742df855900b1003e2ec800f052e127403f412b801a25140f287451fe501fe754911513e900b6027800d144621c4001841b1d52034a012c7790eaa2a2c3a9880708d2013c65d8733004a02dc020802d142e284449c8ca71ec60182016c69d009e19ac65d8025016e1ec43d98717100e11a471f885b00660f7c0b88d7100c2288c51489c50256159403f817301a60c94016899282e71efc13093f4825732ec403804f0cd61a7403e83c7080e3fbc37d81c5022e129418280d280fb01f40e483c70df50186019869d0cd61ec43d98fe30ab20f1c0308407137e04aa0b8c9c3144a3f8c2ac83c7080e04ae0d086fa804b1ec43d9800d004a288c0198fe31e1a12247e1840680d704ac035416782560baa0b1c12b04b9051e0958146811304ac0444135825604d2023c12b008d05760958236829704ac184414982560832092c12b03e5044e09582a6821f04ac145410d825644c2078c12b17fd034609580d081bb04ac5d840cb82562fda05cc12b173902b60958bc2813f04ac3e8408582562c7a030c69d194e21c44b487b10f6619ac0338033130a101c71c81a501960462020c0e5011a0e5413a809e80671ecc16a402587d20c9c33980c325d1000600f812b00022f945998bed019a0094181801302ba3a6c019804116fe45a461f8f230f86285c05e89391ae2264c19e85b90422402c5dc8061112233242d8807b0592037c5b38d59169d018609583030026057474d8b3317da00cc5bf8c3f142e264c2dc8bb9019a196467b8e831ae224e42fc8be517ae037433582210586257c18a810d01721dbc98c824507ba0f540d7820e808304ac0008bed004a004c0198e9b02ba0c0c5f28041177216e44c98a1700c23a0c041900a80c304ac5f68e0f17ad01060fd8025825600045f28b3317da03345f78025010a02b402093771d362f9c019832f143228444678ca70f0e088c702851104fa0d9a020c001015a2ee4042802517de2f940668041133a28045118e831092402c2fc819f0b6237a402891d709a6022c2c5858500c21aac2dc92570bd20b8406f81b480c309f4152404182561de400080ad177202145bf80250dc62fb45f7880717ca2ccc5318cd5187e1e7c01b8e831092402c2fc819f0b620d1a01bccd51a7230fc2a5800d133234144ff8a0b19ee329c09288c5006e1ac44c18fc5080e0f244c089ab135a241c3da80611f9a0ae433a81d704b6181402040ad825600045f6808522d22dfc01286e317de2f945998a630bb202b49bb8e9b17ce00cc1978a19142228744678ca7118a1e1c7e28e05033a15c41f385090a3a19240a6898a815b04ac06685d900022fb4042916916fe00943718bef17ca2ccc53180ad12c6280451188491f8a06748058a3101e20e6c4d2860f021e0acc5a7842919ea04da087c12b16fe2fb45318b67237a0c9c07cc24f0236441a078c5d90dc609f41478575054602348de40ad82561de40668001010a2dfc012880717ca2ccc5f68a6319aa34140068d39187e2d9c2a5900b05662d3c1628ff102fe0ae42bb4085825600045f68bef1666298c04280ad01e24ddc74d8be70446035c51140f1804a00045f280cd1d06402c076cac121ca0dea056c12b010a0094450800117da2fbc5f28b3314c6033405693771d362f9c741900b158216c425d80d714463d7c702841b0d2e3aa47d08ab123de2b3495440d7806633544ee8aa50c2e024c3c3866d07261474321814d134102b6012800117ca0334741834b2015021601288a100022fbc5f280cd04fa01345dc8e8320160ddc1bd8fa115ea2f9c34b83cb1952)))) (q (q (ReplayFast.packedGroup 6 0x8c44b18a2317e22c5c5c091cb060201fa04cc06700c248a401d85d90dc602dc0068a2323720264051c00d1446251419383eb011e2d446758eeb13b2142204cc61b051e08b41ad81d50be20a041418123207203fa033c06124520024403877900ce42bc0068963144608c45c0819d045d019e03080010ef248a401d85d90dc6201c05b800d128a258c511806707d6023c5a88b8113b208ba047c00d1446258c0958435168601fe0ce857480cf16c43db8c5104c5018601d800100fe2384000803b00fe0054000803b00fe023c450828f0012019c04c80a3109217e40f680b71d7e07ac193800d07d21c3c4a28a230cd20a0c1a492e9063a02f409e80df160a002c3e680608147280400690ae80cf00ec4508001063e028c3cf87cd050607a484f85f900ce2122051c31f007622847d48a4f05f627240f6884900b2280203fc8a1051e4b2403f82830f99023e01d80010f6e01fc470800100761edc03f8009002a000401d87b700fe0a3c03180b70622022e0068cb080ff228414792c9155a0c741a4406980d2212203ec31f0662228487082df0f9a07a419182fc80d32804006936280cf3c0495f80b280c71edc186405f8baa0df43368856807700240ac80091da600240ac8009176600245d288070002002401d872b00be212450588c513fe329c5008d0519aa2cac06e8a5517522ddc0ae913d1c7e3f8c1f983571f8a0a3433883c90aee23941fa82b903a63fb202fcb7701ce2cac06e8a5517520fcc5a38429026e1d14155405981ba01360068b6080770024024803a807f023491c87970f2a0d7c172829b04ee10040e6403b80122cac05b80dd001a2ea45008849025649840348b46802b032c007c75d0171002641e8000800b04ac5a240018002013c00a8197000a004c0e780eb00b60be400488910606008465d80cd00561d545458753010e16c43138dbd10061c2c3898ab10cd20aa418d88231a3e1f5400b800f03c200ba00ac0010056000401087551516000400280090042020c179400f90be0cfc50b8a19017e030c49c88cf067a028c641400795aa0052002c00100561a8402d8021009e32ec00380d3064a001407b81bb026e15a43a2873310de248c61f40058002013c02d86a10056001c069812b016e0c9400480cd00421d4c043875515161c5c65d88a121222b043ea800f01d6001406b8a2310da3d7c34b841b25562ac2007cac10f3e013c007834b06f619a4074400780120334000802100561d4c04386270eaa2a2c350805b009e00ec05b806501ee065c01f82ef01d6004409a8c3f1902285c5088a1d13a624e465388c5000e06744368f5f0ae208f41948720807f013c0cb80f700b61a845458627007602dc0158717100e32ec026805900ee16e4355806300ba00bc02f8c3f1bbe285c5088a1d085610b44e9893903b22b0c65388c50736001c867892f007e0b642f481171c6101963138372807716c4403804f197600341f48a23007603dc450909115820e743ea886d10de1a5c20d81c10e15018e05b86a1009e19a4859885b024a1ef414a8a1714221f543f487eb0f32264c65389690a220cac25e887080bf16c402c879f00be022c22a86d10296175c25f84c505623e9c0af80ba80bf16c43cf8c510f66094c40387db002e017c3ca816d0b0e00cc386893107da071475582d880bf0c3c1f7405d8b6201448eb82671c16482202cc27d052602341a88190809b184c1ec87db00c600648bd80170bde1614642403b864e00342118963144621c4796886f0ad206742b982db043608742124027888207ac047839f0595001601380cd04fa00147d08ac1030207a414884c500e20e549554027809a033200ac31f073a27d4293827306ca124c18c810921a5003e13e805c8013007c0008749009e0024181866b0042033400981f50c2e287446283030e92013c335801305de016c17c90450b7201dc4038cbb00561d54545800f01ee065c09388670416087410b81b7005d003e18185b903f601da004c001031e003c06880010d4200840668807009e065c07b874900b632ec0158755001228945118a2b127233544628a95251638fc42c802507521ccc49888eb067a0d1416c832b0a290026015875515161c5c403804f032e03dc3a4805b19763f8c1468015045601dc23683c110e21564436802701a602dc20d87d500221d0c61f8e07030a285c50881d912d2010c33585b919b200244c985e9016217fc01d4043816a02340898e6107ae01c40ca80d5045209bc13b8042802b03dc3a4828d00563f8c3aa87530e2e013c0cb805b0bb2016402f8c3f142e274c00a80eb00221b3c7af8c8121b610ac24f84070e6a249c10e82170509005602d874901ee176402c80b71516201c00a86970d3a02d404682a3053e39240388e610636106c030cd9b1039005602d804f01ee30fc50e88c51436271450b89d30e92176402c80b7010e18541468a8b032e11b44388559002a034c20d892f12be00bc0a581d305b2019410e834d0e6a069c37d405f8bb2016405b804f19760bbc39980270d2e1a7405a808d054603fc334829f04ee219c03883251cc206f40694059851a013c65d8327001a366421183c1128a258c2bc8e4b049e090c053847a804f1ec43d9879f051a3f8c439886d002a072c20387d506fa00941b58a1d0b262314064400f8002003c0c74025952a) (q (ReplayFast.packedGroup 6 0x18c40468de900a20e8c2c682351e3601c40f3835c800700042b68009175200246228001107a2ea4000883d01ba000441e8b2b0076000441e80170016000c01f8b7700fe0204098808f020a11541b040818d8603ec681407f8c3620f42d8807f07b20fcc5768a55168e04dc2148745190e21ba03fc61b0d86078407d80510e1a01ac11a92e70279005e00b856d0001005e0008017003320f45d44017802e0062029c75d15d50066000883d1889005e000883d165600ec30d8001107a16c40058003007e01fc5d480190262014c28684e709ca005c0408ec7000220f4047cb7714aa132a040c6830d09006641e80dd015620f45bb8aed17560fcc00c8b470852321c4de40198b6220f430d8b77003221241f98aed01562eac0e38a5504a60ef4403834f04c60b4c2b3893913aa433c0408a23145633544cc88c5154a34e461f80930cda175428d83a711fe0f2449a814f0d5a0b6432a811b0a59020664d8e0507ce1a5c48f85ef09a607e467e401994aa28044ff8a0b19aa329c4628aa51a7230fc7e2839b0cd219b43cf85d506fa2eac7e68c51038a0064386407f800220f45d48001007600fc005807d022220f427785d90dc608b45d480dd00fe21245bb8a55168e183c0be8137134a17042df823b082d01fe67b8b7714aa03045a3400b8002002c001407d907a08c2005c83d175220f41d74003809a00042b68003000b0264000400380fa0204001800b033200fc01d80010e56022c00685f9144601fc00283d9016204e2002c00d12c60fac0028a6717022d4415a8939038501fe0068a2301161b8c00084ef107a028c5d4807f0d562f8a03fc00d1446022c21a8c9b0165000e000856d000601f60048b2a8007002c01d8001010220f406e808b000607b403f8154800717e41f4832703c622842d891d100c61c4c33481870d2e06fc9748003017a2d1c1cf813e80c71b0c30d871280170004005809a809b00240ac400b8016005400588e10016464c0058001009a4d8c045883d02a90136005807d0cd200ec000804d2456285c67b884926c620f4053404d8cd200049b1832701160fa497480bd107a07b45d4896d000b1d74002400b800220f406e8001107a2cac000883d176602a401d8001107a16c403e8669007e1b8c005808f16c2028c026400b907a22840318095259e1a5c15f8bab050e163c3cf909110ae28446538e0510e208540058b688153000441e8bb3000220f406e803b000220f403e8669007e2cac2ec8001107a13bc3718081011600343bd8a23042202a405591b90d5e028c3568ba9001a288c21a80b381660f9a051c111014502ce4d4860e815716c43db87db0886207c0d18107002d02a6000883d1752186c3af812b168e0de4586407d807e00ec03e80a911c2464c00a93630116003409c8155144602ac058c15107821d7411940ab83e2228419985a9057e2552054c07d11c201f48c9807d002a01f401d800926c6022c053c1ed00ff2ea43ae875f025605e203ec001107a2cac053807f0076000441e8bb300fa061c04780dc80fb0444000883d0b621b8c04c804d800201345b0922916ee258c03e84231e5a1edc3ed8f5a814f01fc01d8001107a00fc03181ff012a2cfc5968e8d0fc62b8a04acbb3030e025404580dc812b2b9c5b192bf0fc501fe000883d1656000401d807f107a02545d98001107a2d8404c800d14022124051c00d12c60c9c5bb8a5515da108c07c4095800220f45d98001012a026641e80dc812b00ec000807f010220f4914800d1446025434b8be2812b01fc30d85b10e1a071475f800d12c60fac23b8b8102562d0a040c9c7000101fe30d85b111423e5c38581e900321f3418b8aac80fb2d84006896314462ddc5d584230dfe11dc6cc87e719d60bfc10187d51b1e463a01fc009007e0562030c325047100fe0048bb300122cac004803b000200fc03e806117520374371880714aa2ddc5d08bab00fe21243af85f9030e2c348c585b1011a37a402882910b1a08d416b824b00e101fe1f98a0113fe282c66a8ca7118a30fc69c80930d623f144c1854b0102081449a817b0ebe0b62030c0091752002406e803b00fa00fc030800900022ddc4dd8bab07e6311414785b10c3601fc2148b47101a0f640ea833506b6068c27283490206089c91a407f80fe3f4203ec009175200ec0008061007e01f400480dd06aa1de439586e3100e29545bb8ba1006e21243af818723162c34046c5b102d500de01b8a0080fb1edc1aa808d051e0a8c07f8283069209bc1af82950fb644dc47b403f80122ea4000803b00c200fc03e8009046100fe3db8355072a00fc3ed829305020a741a4407d866201f487082830f9a0cb2030c00917660024030815880cf228418f831900c50186004806100ce01a2047c849011e2802034c01511c20554034406780c2002401d85b100ce0374595922900022d8400689631402288c42485f9030e2ddc21183c11b3211d434b87d505fe0b5c879406781ba0004033808f9656003405b4067914216c45008a231092061c96781ff0d2e0a0c1a4886d0f9a1f5468b4061900e018404a806711c2201c01d800900c2025403392291da6176437180b7001a2804511884903da055c1f5808f01460ab204ad07b19da0252033c00900ce2caa03fcd5d0cd22572033c061245200ec2ec80090dc6019c04c90af001a) (ReplayFast.packedGroup 6 0x33411580770e921a8402d8cbb009e000401884ef0c5a003c0b480f7032e2a2c800809702c202dc00a80eb1ff64eca00ac0151446335469c86690cd6035200ac717000200c4403828d10e621c468e8e77080e0f9c20d846f0086009433585b9142e284450d899312d227140a6864d0df6144c1a6400f80420334000803102521d5401c400b88d21c5c1a7880700ae010433585b9015e1ec43d98a111c7e009442d8171066e264a004d0810012002c00c8000801700240008003009600c441e800b002a464c15d838908d20d3c024800e802b00243db800b000200c402582bb063e005c27d400b801220f45d98001057600c402580090006005441e804900062ea40058a23174a2e849d98baa802b20f45d9883d01ba20f415d80490029005e6e687da802b1edc15d8079048e0c7c77f8051277609e478380b7001a27045118015174a036c33581d0802b02748d0807104de4ae409d400f802a09e40859363001a26744e08a231e1a003c5dd8b9522922fc46ad85590fca0f9c478878109e23df416086fc801f1d745c793b3172d002600082bb0712012c01880cd200e001609482248007000401880030012016c0fe809b00560084000803106d20b3c02d802f070a2a2c066800505e50026001800100620da400782cf049a002459a9097002e411a002c6130b620d2c560800506f214142af82cd013d002600083690006003c01882cf049a0e2457b800900a6005e2d8861b158200141bc87390a0900260008003001e00c41b482cf0011003e0a180308007003c001809a801f000c3a4802b0d42016c0008031019a0084007802f070a0e0454580f700361a7400e82f3000a185425d8c8d0bde169c00b401d9d5200b41b8401b80b60004017838101ee0e14545803105e6001430a85ef04c20a5a007c36901fa3b046bb858b001e419c15e400f9d8235dc2c58297001e05a408e8a8a801f03f47a5801b016d000e0008003001e006641e826c800b139427389f51d51000e000804b00623d2c0018b3520d612048234003800200c40258f4b01fa000c0028111001e0da415d84810032042c00a92610002012c2348807175219ac5af800d14461d745cf84350d96003451189c10dd60684174401982ea0c7c07e82970bee3abc4fa858d09d215fc40f87cd02b6031a00bc1050579003e84480cd000a0004004c38904490016000804b00620da403a4003809600c4568801b05762c92000c04d0002026400280032106004c18180010012393c00781870052011c4248b47229a0ffc4ff400f8012394c001800f00f6003c31885b1002e002400280031122008c76991d70d8a4ce200bc009000a003c001801300020224769801700d100160028003001e224402286c10046420c00c801d005207b42d8820100c606cc866402981162d8200ec56100050066001800f1122011401192290d82420c1818001214636e40048e532592341c334806b03ce219c1088072801f008c001908300260c0c0008807001e09e44248a0119aa00a401b801d008e044400c80a5064a350c3358bb70b720bda014c303015a03c406585b90e3e01ba00ec2791092280466a83030e5600fc01b840b154a011c3d487a701e6006402f83a9064a23ac00e85c105ee123c0148bba803b0c9475e8d05082e031412c82570a31003e0008099001e008c0019083060600240ed805916ed003e007803a803305945a1400f800202640008019001e176401180032106004c181800917561c7c5a3806116ee00749308059974a19ac6a1401d80a2188c0019083064a0004011801306060fcc52a8ba50cd634e49748867142e02f4108899301de1dbc02c87cd1e763b44039873d01f604b473084c1003a083a02cc5bf0b8202f4311811100da05b415b930100b2239420b81f70626488c06340738f9a39540384061968e0c94181922900e62d844a2896323ea2ddc5d28eef0cd6047c974400f8046003c01dc00100fa0062007c00300260224181800112be00ec4248a0119aa01cc0078146807720f407340238006420c000802300fe00ec03b80d3011e0c0c2dc801301d60be4015848f128a020401782f500c2021c0418a8a810300ac04080870ec20214545408f8606013c3a4866b00260bbc07582f900561c7c074403b801200ec769408183d6224c2d8863103fe4b3c2188acd0d8a200c36d92668077002401d807f0046000c0098303010601ec0428bab01022ea2042c44f139102066dc80810b720402040c1f1091e25144ce875d171e2d140c98aea8077002406e807f00123b4c00183030026420c024803a807f09e45ed8a6b177a19ac34c85b91092280467b8cd5133243bc6ea82710c9a150c2bb402380120564001807f210600fc065875f0046021201fc0f5007d01fe0fd800280b3139472b403f80260224181803b84f2212401bca011a0a00345248b6516d62d8c014c69905d9002e02c8b2a8007013401f803b0dc6000439588070016000c03f801511c220f40aa8b7717522ecc42489ff141233dc0148ca719fe04847e28567006e0402014c3f3140227fc5058cd51a0a329c4628aa51a7230fc01489cd1f8a0e6c336890703720df203fc003001600fc01d8001107a2cac41e8bb3107a037441e8ba9107a2ddc118883d1c9e1b8c3958807174229540be8b47002e061c57688490fc61f8401b40178b62))) (q (ReplayFast.packedGroup 4 0xe141c08a8b01ee0c7c450800300ce0cc402a88a10f9a043c0f489f5022a126a001c00900160034001802b0d42008438b82f3019a016c000802f070203dc450838515160c7c03b8cbb009e00c41b480ed21222b04313806501d602dc19383e9000e0284334827d038216e4355841b04fd001e0008369114200c418f8319000d0036005809b0016016c000800d02d22a2c001802b001200c40668021002a0bca006c00d0016026a006c0091142002c350805b009e000401880cd0042009c05b800d14460bc445080d9259e003c20d8697002221d2005c00900162cd400b80010eba2ca441e8352802f002c84440158c560234133868900b9003e450819a801700240008389057605040058af7160200041c482bb0282002c450831f00620da40078067066209ec00a816714461d747af8aeb0836043c56040158882054a007c00107120aec0a082190017228418f80010062272430481eb022a27d2004c00300121a843a480770456003c01780350136016c000802b00620334010875300421c5c1c080f71976013c00a80b7001603ac17793b3144633540a283370291005638b8327001a0fa487589c1144621c468e8495047e25c450b854513a624e44c985bd086e085c39a8343018600ca007c00f0012026a007c003001200ac01082f30042) (q (ReplayFast.packedGroup 3 0x60018001107a3902001c01f0003000401880030606004c8418089000a224400381630282060c07b80eb05de02dc1c0871f005e428c03b85b925f2284461f4007800a000c00080f5006100160008005000e012c04d4007800600040188369112600f2002c0032106004c18180010062033474d80050096058c0b480f701220be45458381142e00bc10580770b72264a002c0010062000c009808906d2224c2268005005600843aa8a8b063e262424c810d031a043c00381ef1a3100160029006800f0c7c44981ad04be1c9c928812e800b00040189083057603341c480048007000401883690012002c02d800d005e) (ReplayFast.packedGroup 0 0x302b200040018264800320fc00040039082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438344 : (runProg 6 (evenMask 217) (s2438344,get4 s2438344 0) p2438344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h52 h58 h59 h61 h64 h115 h122
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438344 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2855 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1510,Z4161,Z1510,Z1510⟩,Z2231⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3261 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3943,Z1019,Z1019⟩,Z1619,Z2362⟩,⟨⟨Z513,Z3443,Z513,Z513⟩,⟨Z1168,Z4031,Z1168,Z1168⟩,Z1838,Z2470⟩,⟨⟨(R u6 Z653 6),Z3663,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1387,(R Z4096 u115 115),Z1387,Z1387⟩,(R u71 Z1993 71),Z2710⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3881,Z872,Z872⟩,Z1537,Z2257⟩,⟨⟨Z368,Z3310,Z368,Z368⟩,⟨(R Z1053 u69 69),Z3962,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2388⟩,⟨⟨Z551,Z3506,Z551,Z551⟩,⟨Z1210,Z4047,Z1210,Z1210⟩,(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z695 7),Z3722,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1408,(R Z4113 u42 42),Z1408,Z1408⟩,Z2038,Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 (R u121 Z2982 121) 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z3907,Z921,Z921⟩,Z1561,Z2280⟩,⟨⟨Z427,Z3335,Z427,Z427⟩,⟨(R u70 Z1091 70),Z3981,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,Z2414⟩,⟨⟨Z577,Z3570,Z577,Z577⟩,⟨(R Z1293 u58 58),Z4063,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),(R u52 Z2598 52)⟩,⟨⟨(R u71 Z732 71),Z3759,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1440,Z4129,Z1440,Z1440⟩,(R u57 Z2083 57),Z2786⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3184 u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3924,Z980,Z980⟩,Z1581,(R Z2324 u105 105)⟩,⟨⟨Z477,Z3388,Z477,Z477⟩,⟨(R u7 Z1126 7),Z4015,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1770,Z2434⟩,⟨⟨Z619,Z3614,Z619,Z619⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4079 u42 42),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1951 70),(R u52 Z2657 52)⟩,⟨⟨Z772,Z3808,Z772,Z772⟩,⟨Z1482,Z4145,Z1482,Z1482⟩,(R Z2191 u59 59),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u52 Z2865 52),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3863,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1518,Z4165,Z1518,Z1518⟩,Z2241⟩,⟨⟨(R u71 Z311 71),Z3294,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z3948,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1628,Z2368⟩,⟨⟨Z522,Z3470,Z522,Z522⟩,⟨Z1178,Z4035,Z1178,Z1178⟩,(R Z1848 u116 116),Z2479⟩,⟨⟨(R u70 Z668 70),Z3684,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4100,Z1391,Z1391⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3885,Z882,Z882⟩,Z1541,Z2261⟩,⟨⟨(R u1 Z377 1),Z3316,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z3966,Z1057,Z1057⟩,(R u1 Z1659 1),Z2393⟩,⟨⟨Z556,Z3521,Z556,Z556⟩,⟨(R u57 Z1225 57),Z4051,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,Z2511⟩,⟨⟨(R u7 Z703 7),Z3727,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1412,(R (R Z4117 u42 42) u115 115),Z1412,Z1412⟩,Z2045,Z2762⟩⟩,⟨⟨⟨Z141,(R (R (R Z3075 u58 58) u59 59) u64 64),Z141,Z141⟩,⟨Z929,Z3911,Z929,Z929⟩,Z1565,Z2287⟩,⟨⟨Z450,Z3353,Z450,Z450⟩,⟨(R u70 Z1099 70),Z3992,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1733,Z2419⟩,⟨⟨Z590,Z3578,Z590,Z590⟩,⟨(R u122 Z1308 122),Z4067,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u6 Z1923 6),Z2606⟩,⟨⟨Z746,Z3767,Z746,Z746⟩,⟨(R Z1453 u61 61),Z4133,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2156,Z2794⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3211,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,(R Z3928 u115 115),Z988,Z988⟩,Z1587,Z2329⟩,⟨⟨Z484,Z3415,Z484,Z484⟩,⟨(R u71 Z1139 71),Z4019,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2439⟩,⟨⟨(R Z628 u69 69),Z3620,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1375,(R Z4084 u115 115),Z1375,Z1375⟩,(R u7 Z1965 7),(R u52 Z2661 52)⟩,⟨⟨Z781,Z3820,Z781,Z781⟩,⟨Z1488,Z4149,Z1488,Z1488⟩,(R Z2196 u59 59),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2888,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3873,Z845,Z845⟩,Z1529,(R Z2247 u42 42)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3298,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3953,Z1035,Z1035⟩,Z1634,Z2379⟩,⟨⟨Z527,Z3481,Z527,Z527⟩,⟨Z1193,Z4039,Z1193,Z1193⟩,Z1852,Z2485⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1395,Z4105,Z1395,Z1395⟩,Z2005,Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 (R u121 Z2974 121) 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3897,Z895,Z895⟩,Z1546,Z2267⟩,⟨⟨(R u1 Z385 1),Z3320,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z3970,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z561,Z3546,Z561,Z561⟩,⟨(R u57 Z1234 57),Z4055,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1892,Z2548⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1420,(R Z4121 u42 42),Z1420,Z1420⟩,Z2054,Z2770⟩⟩,⟨⟨⟨Z187,(R (R Z3103 u116 116) u123 123),Z187,Z187⟩,⟨(R Z950 u115 115),Z3915,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1570,(R Z2300 u61 61)⟩,⟨⟨Z459,Z3375,Z459,Z459⟩,⟨Z1105,Z4000,Z1105,Z1105⟩,Z1745,Z2424⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1328,(R Z4071 u115 115),Z1328,Z1328⟩,(R u70 Z1938 70),(R u52 Z2649 52)⟩,⟨⟨Z755,Z3776,Z755,Z755⟩,⟨Z1462,Z4137,Z1462,Z1462⟩,Z2161,Z2804⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3932,Z998,Z998⟩,Z1599,Z2343⟩,⟨⟨Z496,Z3425,Z496,Z496⟩,⟨(R u71 Z1148 71),Z4023,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u52 Z1805 52),Z2446⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1379,Z4088,Z1379,Z1379⟩,(R u7 Z1973 7),(R u52 Z2665 52)⟩,⟨⟨Z789,Z3829,Z789,Z789⟩,⟨Z1493,(R Z4153 u115 115),Z1493,Z1493⟩,(R (R Z2219 u105 105) u123 123),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2900,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3877,Z856,Z856⟩,Z1533,Z2253⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3306,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,(R Z3957 u42 42),Z1043,Z1043⟩,Z1638,Z2383⟩,⟨⟨Z537,Z3495,Z537,Z537⟩,⟨Z1200,Z4043,Z1200,Z1200⟩,Z1864,(R u57 Z2493 57)⟩,⟨⟨Z686,Z3706,Z686,Z686⟩,⟨Z1404,Z4109,Z1404,Z1404⟩,Z2019,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2978 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3903,Z907,Z907⟩,Z1552,Z2275⟩,⟨⟨(R u65 Z405 65),Z3327,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3974,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1717 u42 42),Z2410⟩,⟨⟨Z570,Z3564,Z570,Z570⟩,⟨Z1274,Z4059,Z1274,Z1274⟩,(R Z1902 u69 69),Z2586⟩,⟨⟨(R u71 Z726 71),Z3749,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1424,Z4125,Z1424,Z1424⟩,(R u57 Z2076 57),Z2781⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z967 52),Z3919,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1575,Z2306⟩,⟨⟨Z471,Z3382,Z471,Z471⟩,⟨(R u7 Z1118 7),(R Z4004 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2430⟩,⟨⟨Z612,Z3608,Z612,Z612⟩,⟨(R Z1346 u59 59),Z4075,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1946 70),(R u52 Z2653 52)⟩,⟨⟨Z763,Z3799,Z763,Z763⟩,⟨(R Z1478 u125 125),(R Z4141 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,Z2808⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3257,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1002 u116 116),Z3936,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1611 u64 64),Z2357⟩,⟨⟨Z506,Z3433,Z506,Z506⟩,⟨(R u71 Z1155 71),Z4027,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1829,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3644,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1383,Z4092,Z1383,Z1383⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨(R u1 Z795 1),Z3837,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1499,(R Z4157 u115 115),Z1499,Z1499⟩,Z2223,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2857 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z808 1),Z3860,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1511,Z4162,Z1511,Z1511⟩,Z2232⟩,⟨⟨(R u71 Z308 71),(R (R Z3263 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3944,Z1022,Z1022⟩,Z1620,Z2363⟩,⟨⟨Z516,Z3445,Z516,Z516⟩,⟨Z1172,Z4032,Z1172,Z1172⟩,Z1843,Z2471⟩,⟨⟨(R u70 Z661 70),Z3666,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1388,Z4097,Z1388,Z1388⟩,(R u71 Z1994 71),Z2713⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2910 u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3882,Z873,Z873⟩,Z1538,Z2258⟩,⟨⟨(R u1 Z370 1),Z3311,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z3963,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),Z2389⟩,⟨⟨Z552,Z3512,Z552,Z552⟩,⟨Z1214,Z4048,Z1214,Z1214⟩,Z1880,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z697 7),Z3724,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1409,(R Z4114 u42 42),Z1409,Z1409⟩,Z2040,Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z2998 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z3908,Z924,Z924⟩,Z1562,Z2281⟩,⟨⟨Z433,Z3337,Z433,Z433⟩,⟨(R u70 Z1093 70),Z3984,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2415⟩,⟨⟨Z578,Z3572,Z578,Z578⟩,⟨(R Z1294 u58 58),Z4064,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),(R u52 Z2600 52)⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,⟨(R Z1450 u61 61),Z4130,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2086 u42 42),Z2791⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3198,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z3925,Z982,Z982⟩,Z1584,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z478,Z3390,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4016,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,Z2435⟩,⟨⟨Z622,Z3615,Z622,Z622⟩,⟨(R (R Z1372 u89 89) u123 123),Z4080,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1952,(R u52 Z2658 52)⟩,⟨⟨Z775,Z3811,Z775,Z775⟩,⟨Z1485,Z4146,Z1485,Z1485⟩,(R Z2193 u59 59),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u52 Z2878 52),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1519,Z4166,Z1519,Z1519⟩,Z2242⟩,⟨⟨(R u71 Z312 71),Z3295,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z3949,Z1031,Z1031⟩,Z1629,Z2369⟩,⟨⟨Z524,Z3472,Z524,Z524⟩,⟨Z1181,Z4036,Z1181,Z1181⟩,(R Z1849 u116 116),Z2482⟩,⟨⟨(R u70 Z670 70),Z3686,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1392,Z4101,Z1392,Z1392⟩,(R u71 Z2002 71),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3886,Z884,Z884⟩,Z1543,Z2262⟩,⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),(R Z3967 u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1661,Z2394⟩,⟨⟨Z558,Z3522,Z558,Z558⟩,⟨(R u57 Z1226 57),(R Z4052 u42 42),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,Z2541⟩,⟨⟨(R u7 Z704 7),Z3733,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1415,(R Z4118 u42 42),Z1415,Z1415⟩,Z2048,Z2764⟩⟩,⟨⟨⟨Z161,(R u122 Z3090 122),Z161,Z161⟩,⟨Z935,Z3912,Z935,Z935⟩,Z1566,Z2289⟩,⟨⟨Z451,Z3357,Z451,Z451⟩,⟨(R u70 Z1100 70),(R Z3993 u42 42),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,Z2420⟩,⟨⟨Z596,Z3579,Z596,Z596⟩,⟨(R u122 Z1315 122),Z4068,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u6 Z1925 6),Z2607⟩,⟨⟨Z749,Z3771,Z749,Z749⟩,⟨(R Z1454 u61 61),(R Z4134 u115 115),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u122 Z2157 122),Z2800⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3231,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z3929,Z989,Z989⟩,Z1588,Z2332⟩,⟨⟨Z490,Z3417,Z490,Z490⟩,⟨(R u71 Z1142 71),Z4020,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1795 u115 115),Z2440⟩,⟨⟨(R Z632 u69 69),Z3629,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1376,Z4085,Z1376,Z1376⟩,(R u7 Z1967 7),(R u52 Z2662 52)⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,⟨Z1490,Z4150,Z1490,Z1490⟩,Z2203,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2893,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3874,Z847,Z847⟩,Z1530,Z2250⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3299,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z3954,Z1037,Z1037⟩,Z1635,Z2380⟩,⟨⟨Z528,Z3488,Z528,Z528⟩,⟨Z1194,Z4040,Z1194,Z1194⟩,Z1857,Z2486⟩,⟨⟨(R u70 Z677 70),Z3697,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1400,Z4106,Z1400,Z1400⟩,Z2011,Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 (R u121 Z2975 121) 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3899,Z896,Z896⟩,Z1547,Z2268⟩,⟨⟨(R u1 Z386 1),Z3321,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3971,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨Z562,Z3547,Z562,Z562⟩,⟨(R u57 Z1235 57),Z4056,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1895,(R u52 Z2554 52)⟩,⟨⟨(R u71 Z720 71),Z3742,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1421,(R Z4122 u42 42),Z1421,Z1421⟩,Z2059,Z2771⟩⟩,⟨⟨⟨Z188,Z3158,Z188,Z188⟩,⟨Z951,Z3916,Z951,Z951⟩,Z1571,(R Z2301 u61 61)⟩,⟨⟨Z460,Z3376,Z460,Z460⟩,⟨Z1110,Z4001,Z1110,Z1110⟩,Z1746,Z2425⟩,⟨⟨Z607,Z3593,Z607,Z607⟩,⟨Z1330,Z4072,Z1330,Z1330⟩,(R u70 Z1940 70),(R u52 Z2650 52)⟩,⟨⟨Z758,Z3778,Z758,Z758⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,(R u122 Z2162 122),Z2805⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3236 u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z999 u116 116),Z3933,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1601,Z2345⟩,⟨⟨Z500,Z3427,Z500,Z500⟩,⟨(R u71 Z1150 71),Z4024,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u52 Z1819 52),Z2448⟩,⟨⟨(R u6 Z641 6),Z3635,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1380,Z4089,Z1380,Z1380⟩,(R u7 Z1974 7),(R u52 Z2666 52)⟩,⟨⟨Z790,Z3830,Z790,Z790⟩,⟨Z1494,(R Z4154 u115 115),Z1494,Z1494⟩,(R (R Z2220 u105 105) u123 123),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2906 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3878,Z860,Z860⟩,Z1534,Z2254⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3307,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,(R Z3958 u42 42),Z1045,Z1045⟩,Z1639,Z2384⟩,⟨⟨Z540,Z3498,Z540,Z540⟩,⟨Z1202,Z4044,Z1202,Z1202⟩,Z1866,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z688 7),Z3716,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1405,Z4110,Z1405,Z1405⟩,Z2022,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 (R u121 Z2979 121) 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3904,Z913,Z913⟩,Z1553,Z2276⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3328,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z3976,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1719 u42 42),Z2411⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,⟨Z1280,Z4060,Z1280,Z1280⟩,Z1905,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1427,(R Z4126 u115 115),Z1427,Z1427⟩,(R u57 Z2078 57),Z2782⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3920,Z972,Z972⟩,Z1576,Z2311⟩,⟨⟨Z472,Z3384,Z472,Z472⟩,⟨(R u7 Z1120 7),Z4005,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2431⟩,⟨⟨Z613,Z3610,Z613,Z613⟩,⟨Z1354,Z4076,Z1354,Z1354⟩,(R u70 Z1947 70),(R u52 Z2654 52)⟩,⟨⟨Z766,Z3801,Z766,Z766⟩,⟨(R (R Z1479 u89 89) u125 125),Z4142,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2181,Z2811⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3258 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1003 u116 116),Z3937,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1612 u64 64),Z2358⟩,⟨⟨Z507,Z3434,Z507,Z507⟩,⟨(R u71 Z1156 71),Z4028,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1830,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3645,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1384,Z4093,Z1384,Z1384⟩,Z1979,Z2704⟩,⟨⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1500,Z4158,Z1500,Z1500⟩,Z2228,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2858 u115 115),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1512,Z4163,Z1512,Z1512⟩,Z2233⟩,⟨⟨(R u71 Z309 71),Z3292,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3945,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,Z2365⟩,⟨⟨Z519,Z3446,Z519,Z519⟩,⟨Z1174,Z4033,Z1174,Z1174⟩,(R Z1846 u116 116),Z2473⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4098,Z1389,Z1389⟩,(R u71 Z1997 71),Z2719⟩⟩,⟨⟨⟨Z35,(R Z2911 u116 116),Z35,Z35⟩,⟨Z875,Z3883,Z875,Z875⟩,Z1539,Z2259⟩,⟨⟨(R u1 Z373 1),Z3312,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z3964,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1656 1),Z2390⟩,⟨⟨Z553,Z3517,Z553,Z553⟩,⟨(R u57 Z1220 57),Z4049,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z700 7),Z3725,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1410,(R Z4115 u42 42),Z1410,Z1410⟩,Z2042,Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3909,Z925,Z925⟩,Z1563,Z2283⟩,⟨⟨(R Z443 u42 42),Z3339,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1095 70),Z3986,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,Z2416⟩,⟨⟨Z579,Z3574,Z579,Z579⟩,⟨(R Z1295 u58 58),Z4065,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),(R u52 Z2601 52)⟩,⟨⟨Z739,Z3762,Z739,Z739⟩,⟨(R Z1451 u61 61),Z4131,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2154,Z2792⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 Z3201 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z3926,Z983,Z983⟩,Z1585,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z480,Z3412,Z480,Z480⟩,⟨(R u7 Z1129 7),Z4017,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,Z2436⟩,⟨⟨Z625,Z3616,Z625,Z625⟩,⟨(R Z1373 u123 123),Z4082,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1958,(R u52 Z2659 52)⟩,⟨⟨Z777,Z3816,Z777,Z777⟩,⟨Z1486,(R Z4147 u115 115),Z1486,Z1486⟩,(R Z2194 u59 59),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2883 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1522,Z4167,Z1522,Z1522⟩,Z2243⟩,⟨⟨(R u71 Z313 71),Z3296,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3950,Z1032,Z1032⟩,Z1632,Z2376⟩,⟨⟨Z525,Z3473,Z525,Z525⟩,⟨Z1186,(R Z4037 u42 42),Z1186,Z1186⟩,(R Z1850 u116 116),Z2483⟩,⟨⟨(R u70 Z673 70),Z3689,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1393,(R Z4102 u42 42),Z1393,Z1393⟩,(R u71 Z2003 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3895,Z886,Z886⟩,Z1544,Z2264⟩,⟨⟨(R u1 Z382 1),Z3318,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),(R Z3968 u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z559,Z3524,Z559,Z559⟩,⟨(R u57 Z1229 57),Z4053,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,(R u52 Z2542 52)⟩,⟨⟨(R u7 Z706 7),Z3735,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1418,(R Z4119 u42 42),Z1418,Z1418⟩,Z2049,Z2767⟩⟩,⟨⟨⟨Z163,(R u122 Z3091 122),Z163,Z163⟩,⟨(R Z947 u115 115),Z3913,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1567,(R Z2297 u61 61)⟩,⟨⟨Z453,Z3372,Z453,Z453⟩,⟨(R u70 Z1102 70),(R Z3994 u42 42),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1741,Z2421⟩,⟨⟨Z599,Z3585,Z599,Z599⟩,⟨(R Z1316 u89 89),Z4069,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1926,(R Z2620 u59 59)⟩,⟨⟨Z751,Z3773,Z751,Z751⟩,⟨Z1456,Z4135,Z1456,Z1456⟩,(R u122 Z2159 122),Z2801⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z3930,Z991,Z991⟩,Z1590,Z2337⟩,⟨⟨Z493,Z3422,Z493,Z493⟩,⟨(R u71 Z1144 71),(R Z4021 u42 42),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u115 115),Z2442⟩,⟨⟨Z633,Z3631,Z633,Z633⟩,⟨Z1377,Z4086,Z1377,Z1377⟩,(R u7 Z1968 7),(R u52 Z2663 52)⟩,⟨⟨Z786,Z3824,Z786,Z786⟩,⟨Z1491,Z4151,Z1491,Z1491⟩,Z2214,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2894,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z3875,Z850,Z850⟩,Z1531,Z2251⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3300,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z3955,Z1039,Z1039⟩,Z1636,Z2381⟩,⟨⟨Z530,Z3489,Z530,Z530⟩,⟨Z1196,Z4041,Z1196,Z1196⟩,Z1858,Z2487⟩,⟨⟨(R u70 Z679 70),Z3701,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1402,(R Z4107 u115 115),Z1402,Z1402⟩,Z2013,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 (R u121 Z2976 121) 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3900,Z897,Z897⟩,Z1549,Z2269⟩,⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3972,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2404⟩,⟨⟨Z563,Z3550,Z563,Z563⟩,⟨Z1269,(R Z4057 u115 115),Z1269,Z1269⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3743,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1422,Z4123,Z1422,Z1422⟩,Z2060,Z2776⟩⟩,⟨⟨⟨Z189,Z3178,Z189,Z189⟩,⟨Z952,(R Z3917 u42 42),Z952,Z952⟩,Z1572,(R Z2302 u61 61)⟩,⟨⟨Z463,Z3378,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4002,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2427⟩,⟨⟨Z609,Z3595,Z609,Z609⟩,⟨(R Z1344 u59 59),Z4073,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1941 70),(R u52 Z2651 52)⟩,⟨⟨Z760,Z3787,Z760,Z760⟩,⟨(R (R Z1476 u89 89) u125 125),Z4139,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u122 Z2163 122),Z2806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3237 u59 59) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1000 u116 116),Z3934,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1609 u64 64),(R Z2351 u42 42)⟩,⟨⟨Z503,Z3428,Z503,Z503⟩,⟨(R u71 Z1152 71),Z4025,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,Z2450⟩,⟨⟨(R u6 Z642 6),Z3639,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1381,Z4090,Z1381,Z1381⟩,(R u7 Z1976 7),(R u52 Z2667 52)⟩,⟨⟨Z791,Z3833,Z791,Z791⟩,⟨Z1496,(R Z4155 u115 115),Z1496,Z1496⟩,(R Z2221 u123 123),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2907 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3879,Z863,Z863⟩,Z1535,Z2255⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3308,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,Z3959,Z1048,Z1048⟩,Z1640,Z2385⟩,⟨⟨Z543,Z3500,Z543,Z543⟩,⟨Z1204,Z4045,Z1204,Z1204⟩,Z1869,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z691 7),Z3718,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1406,Z4111,Z1406,Z1406⟩,Z2025,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 (R u121 Z2980 121) 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3905,Z916,Z916⟩,Z1555,Z2277⟩,⟨⟨Z421,Z3331,Z421,Z421⟩,⟨(R u70 Z1086 70),Z3978,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,Z2412⟩,⟨⟨Z575,Z3568,Z575,Z575⟩,⟨(R Z1291 u58 58),Z4061,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),(R (R Z2590 u113 113) u116 116)⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1428,Z4127,Z1428,Z1428⟩,(R u57 Z2080 57),Z2783⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3182 u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3922,Z978,Z978⟩,Z1578,Z2317⟩,⟨⟨Z473,Z3385,Z473,Z473⟩,⟨(R u7 Z1122 7),Z4009,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2432⟩,⟨⟨Z616,Z3611,Z616,Z616⟩,⟨Z1365,Z4077,Z1365,Z1365⟩,(R u70 Z1949 70),(R u52 Z2655 52)⟩,⟨⟨Z768,Z3803,Z768,Z768⟩,⟨(R (R Z1480 u89 89) u125 125),Z4143,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2183,Z2814⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3259 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3938,Z1004,Z1004⟩,(R Z1613 u64 64),Z2359⟩,⟨⟨Z510,Z3437,Z510,Z510⟩,⟨Z1158,Z4029,Z1158,Z1158⟩,Z1834,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1385,Z4094,Z1385,Z1385⟩,(R u71 Z1988 71),Z2706⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1508,Z4159,Z1508,Z1508⟩,Z2229,(R Z2853 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2859,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z3862,Z814,Z814⟩,⟨Z1513,Z4164,Z1513,Z1513⟩,Z2240⟩,⟨⟨(R u71 Z310 71),Z3293,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3946,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,Z2366⟩,⟨⟨Z521,Z3469,Z521,Z521⟩,⟨Z1176,Z4034,Z1176,Z1176⟩,Z1847,Z2476⟩,⟨⟨(R u70 Z667 70),Z3675,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4099,Z1390,Z1390⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3884,Z878,Z878⟩,Z1540,Z2260⟩,⟨⟨(R u1 Z376 1),Z3313,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z3965,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1658 1),Z2392⟩,⟨⟨Z554,Z3519,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4050,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z701 7),Z3726,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1411,(R Z4116 u42 42),Z1411,Z1411⟩,Z2043,Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u52 Z3072 52),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z3910,Z926,Z926⟩,Z1564,Z2285⟩,⟨⟨Z448,Z3341,Z448,Z448⟩,⟨(R u70 Z1097 70),Z3991,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,Z2418⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨Z1306,(R Z4066 u42 42),Z1306,Z1306⟩,(R u6 Z1921 6),(R u52 Z2604 52)⟩,⟨⟨Z745,Z3763,Z745,Z745⟩,⟨(R Z1452 u61 61),Z4132,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u122 Z2155 122),Z2793⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3208 u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,(R Z3927 u115 115),Z985,Z985⟩,Z1586,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z481,Z3413,Z481,Z481⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2437⟩,⟨⟨(R Z627 u69 69),Z3619,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4083,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1962 7),(R u52 Z2660 52)⟩,⟨⟨Z778,Z3817,Z778,Z778⟩,⟨Z1487,Z4148,Z1487,Z1487⟩,(R Z2195 u59 59),Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2887,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3868,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,(R Z2245 u42 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3297,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3952,Z1034,Z1034⟩,Z1633,Z2378⟩,⟨⟨Z526,Z3479,Z526,Z526⟩,⟨Z1191,Z4038,Z1191,Z1191⟩,(R Z1851 u116 116),Z2484⟩,⟨⟨(R u70 Z674 70),Z3690,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1394,Z4103,Z1394,Z1394⟩,(R u71 Z2004 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 (R u121 Z2973 121) 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3896,Z892,Z892⟩,Z1545,Z2266⟩,⟨⟨(R u1 Z383 1),Z3319,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),Z3969,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z560,Z3545,Z560,Z560⟩,⟨(R u57 Z1231 57),Z4054,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1890,(R u52 Z2545 52)⟩,⟨⟨(R u71 Z714 71),Z3737,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1419,(R Z4120 u42 42),Z1419,Z1419⟩,Z2051,Z2768⟩⟩,⟨⟨⟨Z164,(R u122 Z3094 122),Z164,Z164⟩,⟨(R Z949 u115 115),Z3914,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1569,(R Z2299 u61 61)⟩,⟨⟨Z454,Z3373,Z454,Z454⟩,⟨(R u70 Z1103 70),Z3998,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,Z2422⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4070,Z1322,Z1322⟩,(R u70 Z1935 70),(R u52 Z2648 52)⟩,⟨⟨Z752,Z3774,Z752,Z752⟩,⟨Z1457,Z4136,Z1457,Z1457⟩,(R u122 Z2160 122),Z2803⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z3931,Z994,Z994⟩,Z1593,Z2339⟩,⟨⟨Z495,Z3424,Z495,Z495⟩,⟨(R u71 Z1146 71),Z4022,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2444⟩,⟨⟨(R u6 Z635 6),Z3632,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1378,Z4087,Z1378,Z1378⟩,(R u7 Z1971 7),(R u52 Z2664 52)⟩,⟨⟨Z787,Z3825,Z787,Z787⟩,⟨Z1492,Z4152,Z1492,Z1492⟩,(R (R Z2217 u105 105) u123 123),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2899,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3876,Z854,Z854⟩,Z1532,Z2252⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3305,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3956,Z1041,Z1041⟩,Z1637,Z2382⟩,⟨⟨Z534,Z3491,Z534,Z534⟩,⟨Z1198,(R Z4042 u115 115),Z1198,Z1198⟩,Z1860,(R u57 Z2490 57)⟩,⟨⟨Z682,Z3703,Z682,Z682⟩,⟨Z1403,Z4108,Z1403,Z1403⟩,Z2016,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,(R u122 (R u121 Z2977 121) 122),Z88,Z88⟩,⟨Z898,Z3901,Z898,Z898⟩,Z1550,Z2272⟩,⟨⟨(R u65 Z399 65),Z3325,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3973,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1715 u42 42),Z2409⟩,⟨⟨Z567,Z3563,Z567,Z567⟩,⟨Z1270,Z4058,Z1270,Z1270⟩,(R Z1901 u69 69),(R u122 Z2584 122)⟩,⟨⟨(R u71 Z723 71),Z3746,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1423,Z4124,Z1423,Z1423⟩,Z2061,Z2780⟩⟩,⟨⟨⟨Z190,(R (R (R Z3179 u58 58) u61 61) u64 64),Z190,Z190⟩,⟨(R u52 Z964 52),(R Z3918 u42 42),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1573,Z2304⟩,⟨⟨Z468,Z3380,Z468,Z468⟩,⟨(R u7 Z1116 7),(R Z4003 u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1758,Z2429⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨(R Z1345 u59 59),Z4074,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1944 70),(R u52 Z2652 52)⟩,⟨⟨Z761,Z3789,Z761,Z761⟩,⟨(R (R Z1477 u89 89) u125 125),Z4140,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2165 u105 105),Z2807⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3247,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1001 u116 116),Z3935,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1610 u64 64),Z2356⟩,⟨⟨Z504,Z3432,Z504,Z504⟩,⟨(R u71 Z1153 71),(R Z4026 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,(R Z2456 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1382,(R Z4091 u42 42),Z1382,Z1382⟩,(R u7 Z1977 7),(R u52 Z2668 52)⟩,⟨⟨Z792,Z3835,Z792,Z792⟩,⟨Z1497,(R Z4156 u115 115),Z1497,Z1497⟩,(R (R Z2222 u105 105) u123 123),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2908 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3880,Z868,Z868⟩,Z1536,Z2256⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3309,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z3960,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨Z550,Z3501,Z550,Z550⟩,⟨Z1207,Z4046,Z1207,Z1207⟩,(R Z1874 u5 5),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z694 7),Z3719,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1407,Z4112,Z1407,Z1407⟩,Z2034,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R u121 Z2981 121) 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z3906,Z919,Z919⟩,Z1560,Z2278⟩,⟨⟨Z424,Z3333,Z424,Z424⟩,⟨(R u70 Z1089 70),Z3980,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1721,Z2413⟩,⟨⟨Z576,Z3569,Z576,Z576⟩,⟨(R Z1292 u58 58),Z4062,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),(R u52 Z2595 52)⟩,⟨⟨(R u71 Z730 71),Z3758,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1434,Z4128,Z1434,Z1434⟩,(R u57 Z2081 57),Z2785⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3183 u58 58) u61 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z979,Z3923,Z979,Z979⟩,Z1579,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z474,Z3386,Z474,Z474⟩,⟨(R u7 Z1124 7),Z4010,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2433⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨(R (R Z1370 u89 89) u123 123),Z4078,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1950 70),(R u52 Z2656 52)⟩,⟨⟨Z771,Z3806,Z771,Z771⟩,⟨Z1481,Z4144,Z1481,Z1481⟩,Z2185,Z2815⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3260 u123 123) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3941,Z1013,Z1013⟩,Z1617,Z2360⟩,⟨⟨Z512,Z3441,Z512,Z512⟩,⟨Z1163,Z4030,Z1163,Z1163⟩,Z1836,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,Z4095,Z1386,Z1386⟩,(R u71 Z1991 71),Z2707⟩,⟨⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1509,Z4160,Z1509,Z1509⟩,Z2230,(R Z2854 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438344 ok2438344)
