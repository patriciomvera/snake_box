import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138548666662936) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 7449747535) (lf 131407277777063)) (node (node (lf 117110136316053) (lf 126458467762266) (lf 117110136316053) (lf 117110136316053)) (lf 252230719546621972) (lf 51682885648406) (lf 69826438324303)) (node (lf 4093878293) (lf 33539064504349) (lf 68725987057741) (lf 1153058409375531192)) (node (lf 29140078370853) (lf 56630687948871) (lf 9371954918371161129118) (lf 3260685))) (node (node (node (lf 1679517) (lf 1474612) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 1712209) (lf 128108608659625)) (node (node (lf 118208171548823) (lf 128658296356966) (lf 118208171548823) (lf 118208171548823)) (lf 3422871575) (lf 136904298930391) (lf 131407411994831)) (node (lf 6375612447) (lf 1135011022429913244) (lf 123709890928797) (lf 17181941980)) (node (lf 1026915284316102818) (lf 14027382921) (lf 9445746397716005126304) (lf 3277079))) (node (node (node (lf 3422740499) (lf 128655343566906) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 6107586579) (lf 16712016041)) (node (lf 101715631349897) (lf 101716973658265) (lf 1794139) (lf 130857454665904)) (node (lf 14966841503) (lf 139650795946142) (lf 53332690001999) (lf 140204310388927)) (node (lf 95668787273890) (lf 58829979623499) (lf 15369789635) (lf 3350935))) (node (node (node (lf 46730922074131) (lf 123159530176596) (lf 46730922074131) (lf 46730922074131)) (lf 483379) (lf 46734747664404) (lf 130857655943338)) (node (lf 120407060603027) (lf 105016045559979) (lf 999920078253867162) (lf 1728691)) (node (lf 6644129827) (lf 55531042021443) (lf 123710025195679) (lf 17249050849)) (node (lf 8560081976655523119240) (lf 1679437) (lf 125909316706469) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 1376296) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 7449862223) (lf 8781695141208057757862)) (node (node (lf 954862087519248530) (lf 139652607492186) (lf 954862087519248530) (lf 954862087519248530)) (lf 103915996995749) (lf 122609976533143) (lf 13503516619794991923246)) (node (lf 10537361557) (lf 68723570810925) (lf 105180088500219139439820828) (lf 8389615675)) (node (lf 10773348923201055662114) (lf 15503777987) (lf 53332690051105) (lf 3211535))) (node (node (node (lf 647199) (lf 125356405981236) (lf 647199) (lf 647199)) (lf 1433647) (lf 1712333) (lf 16712016103)) (node (node (lf 117658348617879) (lf 136355146301546) (lf 117658348617879) (lf 117658348617879)) (lf 34088618868758) (lf 136903762043033) (lf 140203773452495)) (node (lf 4228112407) (lf 4228341807) (lf 139103053717661) (lf 2089087)) (node (lf 1368103) (lf 14027366537) (lf 6913040483) (lf 3277083))) (node (node (node (lf 10134659219) (lf 1736788) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 14295916691) (lf 7449960491)) (node (lf 7969822190145161576584) (lf 101716906541208) (lf 4501428942933745877066) (lf 1007715)) (node (lf 123705863954585) (lf 6644342851) (lf 69825498701855) (lf 1153061708850118846)) (node (lf 1384489) (lf 120410416455883) (lf 15504007331) (lf 3227975))) (node (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 121510599237781) (lf 7181475917)) (node (lf 120409073901723) (lf 103916399583387) (lf 1810525) (lf 16712130775)) (node (lf 12013838499) (lf 14295802051) (lf 140202833862863) (lf 3187075)) (node (lf 1400875) (lf 6241755205) (lf 1044961022799544484) (lf 3309935)))) (node (node (node (node (lf 17716936713) (lf 123156577386536) (lf 17716936713) (lf 17716936713)) (lf 368683) (lf 16040730831) (lf 1908841)) (node (node (lf 47830433718291) (lf 136354475212896) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 9076770979996205891734) (lf 16040943823)) (node (lf 14832378013) (lf 103916399665309) (lf 123709890977949) (lf 8255266907)) (node (lf 99517413499043) (lf 127007486173379) (lf 53332488618016) (lf 3326223))) (node (node (node (lf 1695919) (lf 139650057355316) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 5839167571) (lf 1908965)) (node (node (lf 252219172996694036) (lf 139654620758136) (lf 252219172996694036) (lf 252219172996694036)) (lf 3825639449) (lf 16711885013) (lf 16040927409)) (node (lf 10805829783) (lf 69823216705567) (lf 9298167940976811278492) (lf 69827176546366)) (node (lf 56628003282983) (lf 14564335753) (lf 7181492323) (lf 3227941))) (node (node (node (lf 10403111059) (lf 1867876) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 14698569923) (lf 61030076801067)) (node (lf 50031738740763) (lf 1531963) (lf 4501428942383386017818) (lf 811059)) (node (lf 123156108132504) (lf 15235326147) (lf 69825364451407) (lf 141304359002361)) (node (lf 3837174991453258285064) (lf 129207314784459) (lf 1876069) (lf 3342673))) (node (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 8117540287063797563540) (lf 8389435469)) (node (lf 981886983818403986) (lf 102816351084699) (lf 53332555816989) (lf 1144050661371723990)) (node (lf 15235080355) (lf 125908377182403) (lf 122610245099679) (lf 3260675)) (node (lf 129204361732267) (lf 13758980293) (lf 1892455) (lf 3219847)))) (node (node (node (node (lf 368669) (lf 136350717116456) (lf 368669) (lf 368669)) (lf 499757) (lf 14966972615) (lf 66527500738601)) (node (node (lf 5838725143) (lf 128658162139236) (lf 5838725143) (lf 5838725143)) (lf 846776247694688404) (lf 14564384981) (lf 16040911023)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 139103053766861) (lf 8389615677)) (node (lf 125905692598437) (lf 14027382981) (lf 123709890961617) (lf 3277077))) (node (node (node (lf 1812111379) (lf 119859250413626) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 6107619411) (lf 15638241449)) (node (lf 101715094462613) (lf 8120639513) (lf 15101272217) (lf 15638077617)) (node (lf 12819095707) (lf 140200551866527) (lf 53332690034775) (lf 141304358953183)) (node (lf 96218610196643) (lf 1044953874094915720) (lf 7181459491) (lf 3309867))) (node (node (node (lf 14161240211) (lf 2064508) (lf 14161240211) (lf 14161240211)) (lf 434227) (lf 46734814781461) (lf 131407411765419)) (node (lf 87421711769747) (lf 4501284810151336230938) (lf 121510733373595) (lf 2023635)) (node (lf 2885984291) (lf 15235375299) (lf 105784551419033653416149022) (lf 141304358969569)) (node (lf 101716168319113) (lf 129207314768067) (lf 6778560549) (lf 3342687))) (node (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 29140480991253) (lf 1761367) (lf 1957999)) (node (lf 6241361947) (lf 846779546229620890) (lf 68725718605853) (lf 1153058410315186392)) (node (lf 1351717) (lf 125908377247941) (lf 140202699579551) (lf 3227913)) (node (lf 102816082649251) (lf 14832738501) (lf 495453140528414758) (lf 116558433779736))))) (node (node (node (node (node (lf 548883) (lf 139648178307096) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 7449731147) (lf 131407143297191)) (node (node (lf 117110136348821) (lf 128657491050586) (lf 117110136348821) (lf 117110136348821)) (lf 270245118056103956) (lf 47834259308566) (lf 69826438324271)) (node (lf 6241361941) (lf 68723570860085) (lf 68725987057693) (lf 8523849851)) (node (lf 55528357437477) (lf 1468220762757849154) (lf 9371954918370892693662) (lf 3293453))) (node (node (node (lf 1679533) (lf 116560312827956) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 184723389923404) (lf 16712016103)) (node (node (lf 118208171532435) (lf 136354877866086) (lf 118208171532435) (lf 118208171532435)) (lf 34088618967078) (lf 123709622509721) (lf 131407411994799)) (node (lf 2080595991) (lf 1135011022429847708) (lf 139103322218701) (lf 17181941948)) (node (lf 1026919682362613922) (lf 15638143175) (lf 9445746397715736690848) (lf 3162395))) (node (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 14430150867) (lf 1925227)) (node (lf 7969714099905612644488) (lf 136901614280873) (lf 52233044189211) (lf 140753461969072)) (node (lf 8191210140627843104918) (lf 1144019321196232862) (lf 69825498701911) (lf 140204310257855)) (node (lf 126455112851618) (lf 58829979607107) (lf 15369789603) (lf 3195205))) (node (node (node (lf 46731190509587) (lf 125358553464916) (lf 46731190509587) (lf 46731190509587)) (lf 417827) (lf 414377900465750036) (lf 129207784521898)) (node (lf 120409073885339) (lf 105016045559963) (lf 999920078253801626) (lf 135255098540210)) (node (lf 3615787041520735256611) (lf 55531042086981) (lf 123710025162959) (lf 17249018081)) (node (lf 8560118005452542083208) (lf 630859) (lf 128108474179749) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 14027448523) (lf 9076843046387410583718)) (node (node (lf 954862087519273109) (lf 125359358771296) (lf 954862087519273109) (lf 954862087519273109)) (lf 103916265447589) (lf 9076798002144061571270) (lf 13503584176538449985582)) (node (lf 12684861595) (lf 68723570810909) (lf 123709890978005) (lf 8523833451)) (node (lf 95119098552483) (lf 14430101703) (lf 53332622934096) (lf 3244303))) (node (node (node (lf 148439304618014) (lf 126455917625396) (lf 148439304618014) (lf 148439304618014)) (lf 7449485359) (lf 15101206733) (lf 136904835915945)) (node (node (lf 117658348609682) (lf 138554169589866) (lf 117658348609682) (lf 117658348609682)) (lf 34088216215574) (lf 15101272277) (lf 140203773452463)) (node (lf 6375596055) (lf 4228341791) (lf 9298167940976811344076) (lf 69827243663455)) (node (lf 2751782947) (lf 15638143173) (lf 7181475939) (lf 3178785))) (node (node (node (lf 10403094675) (lf 1753174) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14698602707) (lf 7181459531)) (node (lf 7969822190145161560200) (lf 136351858458792) (lf 4501428942933745877018) (lf 1007699)) (node (lf 123705863938201) (lf 5033746499) (lf 52232909938767) (lf 1153061708849987774)) (node (lf 22542605918217) (lf 129206509478091) (lf 15772442819) (lf 3195211))) (node (node (node (lf 46732801187861) (lf 139652204838996) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 119311307415701) (lf 7181475885)) (node (lf 120409073868947) (lf 105015911276715) (lf 53332555817045) (lf 17114783975)) (node (lf 15235063971) (lf 15369543875) (lf 140202833862815) (lf 3195139)) (node (lf 58827831861283) (lf 630853) (lf 1044961022799544484) (lf 3342703)))) (node (node (node (node (lf 17717067785) (lf 125355600674856) (lf 17717067785) (lf 17717067785)) (lf 3288703013) (lf 13893198023) (lf 66527500755045)) (node (node (lf 2080579607) (lf 138553498501216) (lf 2080579607) (lf 2080579607)) (lf 846777897163571364) (lf 9076798002144061472918) (lf 16040943791)) (node (lf 12684861589) (lf 139100906021045) (lf 121510733455565) (lf 8255266875)) (node (lf 125905692565667) (lf 127008023044291) (lf 123710025212113) (lf 3178773))) (node (node (node (lf 13825851550) (lf 1523770) (lf 13825851550) (lf 13825851550)) (lf 7449468967) (lf 6107603027) (lf 15638241449)) (node (node (lf 252215324504653832) (lf 139654889193596) (lf 252215324504653832) (lf 252215324504653832)) (lf 8120639541) (lf 14564368537) (lf 17248936145)) (node (lf 12819112095) (lf 8523341871) (lf 9298154428528259072156) (lf 69827176415294)) (node (lf 6912548903) (lf 1044953874766020804) (lf 6913024067) (lf 3309861))) (node (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (lf 11879686313) (lf 14698569875) (lf 4501501008774590709802)) (node (lf 50031738707987) (lf 33539064487963) (lf 122610379350219) (lf 679987)) (node (lf 123156108116120) (lf 13624729795) (lf 69825364451359) (lf 17249067261)) (node (lf 3837174995301750325256) (lf 120410416439491) (lf 6778806341) (lf 3277149))) (node (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 837768498751226002) (lf 990910679573217428) (lf 8389435437)) (node (lf 1286173) (lf 855787295844221098) (lf 51133398294605) (lf 2039929)) (node (lf 12013887651) (lf 14295867589) (lf 140202699612367) (lf 3326211)) (node (lf 102815948431523) (lf 14832738507) (lf 61029808365639) (lf 92369177608216)))) (node (node (node (node (lf 630829) (lf 138549740404776) (lf 630829) (lf 630829)) (lf 11879686315) (lf 16040714439) (lf 15638257893)) (node (node (lf 10256777031044749778962) (lf 136354743648356) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 846777897163456660) (lf 136903762043093) (lf 17114718415)) (node (lf 1302559) (lf 139100905971869) (lf 139103053766813) (lf 8389369917)) (node (lf 125906229469349) (lf 14564253893) (lf 9445746397716005191888) (lf 3162391))) (node (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 5839151171) (lf 2040041)) (node (lf 101715094462601) (lf 31339638497305) (lf 136904298930329) (lf 17248690353)) (node (lf 14966579355) (lf 105015844126878) (lf 53332690034767) (lf 141304358953151)) (node (lf 127004935774371) (lf 1044953874766020744) (lf 106993846205060452603936802) (lf 3178801))) (node (node (node (lf 7748434236364146507923) (lf 2080894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 51132995510293) (lf 129207851638955)) (node (lf 102815008792731) (lf 4501275802401721630746) (lf 122610245066907) (lf 2023603)) (node (lf 6644080675) (lf 8338874188302428700867) (lf 123710025195735) (lf 17249067233)) (node (lf 128105521160357) (lf 981897982156300482) (lf 468429893160960036) (lf 3309923))) (node (node (node (lf 117110136283283) (lf 139652339056726) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 47834326425623) (lf 69826438324327)) (node (lf 2214830101) (lf 855786745484361882) (lf 53332555767885) (lf 1153058410315186360)) (node (lf 29139809902627) (lf 1026937276964839618) (lf 9371954918371161194702) (lf 3178765)) (node (lf 129204361715875) (lf 990906280989769924) (lf 468430992672604198) (lf 117657945423896))))) (node (node (node (node (node (lf 548899) (lf 98967321215016) (lf 548899) (lf 548899)) (lf 1053944579064430763) (lf 6375989319) (lf 9076870068535266394310)) (node (node (lf 810733705035423890) (lf 136354072559706) (lf 810733705035423890) (lf 810733705035423890)) (lf 270246767524872212) (lf 51682885550102) (lf 69826438291535)) (node (lf 6241624093) (lf 68723570860077) (lf 68725718556749) (lf 8389615723)) (node (lf 55528894308389) (lf 1468229558850871362) (lf 9371950412022486253726) (lf 3326221))) (node (node (node (lf 13691617436) (lf 117659824472116) (lf 13691617436) (lf 13691617436)) (lf 12684992677) (lf 1712335) (lf 1908967)) (node (node (lf 86871620378770) (lf 138553901154406) (lf 86871620378770) (lf 86871620378770)) (lf 34088618967062) (lf 16711885015) (lf 140203773485263)) (node (lf 4228112411) (lf 1135011022027194524) (lf 139103322218653) (lf 16980345020)) (node (lf 1026919682631049378) (lf 14564335813) (lf 9445746396616225063072) (lf 3195163))) (node (node (node (lf 5570256915) (lf 138550948364346) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 14698586323) (lf 8255299691)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 51133398278171) (lf 1153052362061512880)) (node (lf 1318945) (lf 5033730115) (lf 53332690001951) (lf 140203773386943)) (node (lf 126455515512999) (lf 12175256455500821782594) (lf 15772475619) (lf 3342661))) (node (node (node (lf 46732801122323) (lf 126458065109076) (lf 46732801122323) (lf 46732801122323)) (lf 417811) (lf 50583239688212) (lf 1071985919098699946)) (node (lf 102815008776339) (lf 103916399648939) (lf 990912328639266970) (lf 17114800375)) (node (lf 11208532131) (lf 1459221259950268482) (lf 140202833862871) (lf 1157564759124410592)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 127558718603460) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 117659019165736) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 14027448519) (lf 9076870068535266164902)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 8191327264458147414166) (lf 16040943847)) (node (lf 14832345243) (lf 11658617006051033448476) (lf 123709890977997) (lf 8523833435)) (node (lf 99517145063587) (lf 15503843527) (lf 53332622934048) (lf 3260687))) (node (node (node (lf 1433759) (lf 128654940913716) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 1843409) (lf 15638257833)) (node (node (lf 1253401) (lf 139653681234026) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 136904298930389) (lf 9372022478413690945710)) (node (lf 6375858207) (lf 8523341883) (lf 8265136760400524181660) (lf 69826438225983)) (node (lf 56627600613411) (lf 14564237449) (lf 6778806339) (lf 3211553))) (node (node (node (lf 12013707411) (lf 1785946) (lf 12013707411) (lf 12013707411)) (lf 167129056133164) (lf 14430134467) (lf 7181459499)) (node (lf 1269787) (lf 136351858458776) (lf 4501428942933745811482) (lf 1007667)) (node (lf 88521290514584) (lf 13356277955) (lf 69825364451415) (lf 1153061708313116862)) (node (lf 2066251531580122365960) (lf 120410282221763) (lf 15772442787) (lf 3342667))) (node (node (node (lf 10182836931263069331474) (lf 119861129461846) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12148170899) (lf 121510330671253) (lf 8389484621)) (node (lf 837756402579759250) (lf 105015911276699) (lf 53332555817037) (lf 17114783959)) (node (lf 11476983971) (lf 117111747289283) (lf 122610245099727) (lf 3219847)) (node (lf 10994736874783114616866) (lf 761933) (lf 125909249589412) (lf 3252619)))) (node (node (node (node (lf 11342651529) (lf 126455112319016) (lf 11342651529) (lf 11342651529)) (lf 401453) (lf 14966972619) (lf 57731273498665)) (node (node (lf 5838675991) (lf 139653010145376) (lf 5838675991) (lf 5838675991)) (lf 846777897163571348) (lf 9076798001593970114710) (lf 17114718439)) (node (lf 14832345237) (lf 139100906021037) (lf 139103053766869) (lf 8255135803)) (node (lf 125906229436579) (lf 127008023109831) (lf 141302345490653) (lf 3195157))) (node (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 5704933443) (lf 16712016101)) (node (lf 252219172996677640) (lf 3825541145) (lf 136903762026649) (lf 17248886993)) (node (lf 14966595743) (lf 8523341855) (lf 9298167940976408625308) (lf 69826371108926)) (node (lf 6912532515) (lf 972891882010476680) (lf 6913024035) (lf 3162411))) (node (node (node (lf 14161207443) (lf 1917034) (lf 14161207443) (lf 14161207443)) (lf 97318457409704) (lf 1744981) (lf 131407411962059)) (node (lf 10404224882845128286226) (lf 2287666513556575436826) (lf 122610379350171) (lf 67076786634802)) (node (lf 1335331) (lf 15235342531) (lf 69825364418639) (lf 141304359002337)) (node (lf 3837174995301750308872) (lf 129206509461699) (lf 6778806309) (lf 3342685))) (node (node (node (lf 117108257235091) (lf 128657222615126) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 972894631594852500) (lf 1639368545190641708)) (node (lf 1946378261) (lf 855787295844221082) (lf 68725718605909) (lf 136905775325369)) (node (lf 15235113123) (lf 15369609413) (lf 140202699612319) (lf 3350935)) (node (lf 129204227498147) (lf 14027432133) (lf 61029808136231) (lf 102264782405656)))) (node (node (node (node (lf 147339658756124) (lf 139649252048936) (lf 147339658756124) (lf 147339658756124)) (lf 11611234469) (lf 16040845519) (lf 136904835916005)) (node (node (lf 87421443301523) (lf 138553766936676) (lf 87421443301523) (lf 87421443301523)) (lf 4228276263) (lf 119311441764505) (lf 17114718383)) (node (lf 2214846487) (lf 851282596235411612) (lf 123709890928845) (lf 68727664771132)) (node (lf 125906229502117) (lf 15637995717) (lf 8302034753247350751392) (lf 3211543))) (node (node (node (lf 5570207763) (lf 125356808634426) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 5839151123) (lf 16712016041)) (node (lf 119309428007063) (lf 66524279119913) (lf 16711884953) (lf 140753462165712)) (node (lf 12819095703) (lf 139650796044462) (lf 69825498701915) (lf 141304358756543)) (node (lf 127005338443943) (lf 1044953874766004360) (lf 15504023779) (lf 3309873))) (node (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 50583239802948) (lf 130857656139978)) (node (lf 120407194837147) (lf 4501284809600976371738) (lf 122610245001371) (lf 1859795)) (node (lf 2886000675) (lf 1613893) (lf 123710025195727) (lf 17249050873)) (node (lf 101716705222793) (lf 1053955576194228418) (lf 128108474425541) (lf 3178861))) (node (node (node (lf 99516339658901) (lf 123159932829786) (lf 99516339658901) (lf 99516339658901)) (lf 270246767524986916) (lf 52232641372183) (lf 61030076833871)) (node (lf 4093911069) (lf 1548349) (lf 68725987057749) (lf 1153058410315055288)) (node (lf 55528088969251) (lf 1630279) (lf 8265145767599913156766) (lf 3195149)) (node (lf 129205167055019) (lf 5436465223) (lf 495452590436827174) (lf 125354526933016))))) (node (node (node (node (node (lf 141841429446674) (lf 102265856147496) (lf 141841429446674) (lf 141841429446674)) (lf 1053944578930204834) (lf 7449731143) (lf 9076870068535266394278)) (node (node (lf 954848893111279762) (lf 138553095848026) (lf 954848893111279762) (lf 954848893111279762)) (lf 101716973740197) (lf 122610110881991) (lf 69826438291503)) (node (lf 10805813403) (lf 68723570860061) (lf 68725718556701) (lf 8389615707)) (node (lf 55528894341157) (lf 14430036163) (lf 1843297) (lf 3162383))) (node (node (node (lf 385055) (lf 123157382692916) (lf 385055) (lf 385055)) (lf 846773498580123812) (lf 15101206735) (lf 15638257833)) (node (node (lf 117657945956498) (lf 139653412798566) (lf 117657945956498) (lf 117657945956498)) (lf 30789681332246) (lf 14564384921) (lf 140203773485231)) (node (lf 6375596059) (lf 1564735) (lf 139103053717709) (lf 140754468700348)) (node (lf 1026919682631073957) (lf 15638077637) (lf 1859683) (lf 3244315))) (node (node (node (lf 3025491222364862709779) (lf 139650460008506) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452263) (lf 14295916739) (lf 7449960523)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 50033349713947) (lf 140753059315888)) (node (lf 1297054836638056472) (lf 5570601027) (lf 69825498701903) (lf 1153061708850118878)) (node (lf 126455515504802) (lf 12175328513094859710530) (lf 15504007363) (lf 3211591))) (node (node (node (lf 46731190542357) (lf 128657088397396) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 121510330785941) (lf 8389484645)) (node (lf 120407194820755) (lf 103916399648923) (lf 999919527894007962) (lf 16712130791)) (node (lf 11476967587) (lf 13758931139) (lf 123710025162911) (lf 3162371)) (node (lf 8560118009301034107016) (lf 663629) (lf 127558718603428) (lf 3285391)))) (node (node (node (node (lf 13020446866) (lf 119858042454056) (lf 13020446866) (lf 13020446866)) (lf 4094009387) (lf 14966989007) (lf 9076870067985174806694)) (node (node (lf 1677910035) (lf 128657893703776) (lf 1677910035) (lf 1677910035)) (lf 101716973625493) (lf 9076798002144061571222) (lf 17114718443)) (node (lf 10805813397) (lf 103916399665325) (lf 139103322218715) (lf 8523833403)) (node (lf 125905424130211) (lf 15503909063) (lf 53332622835744) (lf 3293455))) (node (node (node (lf 1695903) (lf 138550545711156) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 1728595) (lf 16712016101)) (node (node (lf 18143619768341) (lf 138555109113976) (lf 18143619768341) (lf 18143619768341)) (lf 3825639465) (lf 123709622493337) (lf 17248936169)) (node (lf 10805829787) (lf 69823216705583) (lf 9298167940976811344028) (lf 69827176546398)) (node (lf 3154452519) (lf 15637979273) (lf 6778806307) (lf 3277089))) (node (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (lf 11879702701) (lf 14430134419) (lf 7181262891)) (node (lf 50031738724379) (lf 136351858360472) (lf 4501419935184131276826) (lf 811091)) (node (lf 123156108132508) (lf 13624713411) (lf 52232909938719) (lf 1148553160883421374)) (node (lf 3837174995301750325284) (lf 129206375243971) (lf 8634112179769926238370) (lf 3178833))) (node (node (node (lf 10182981046451145187346) (lf 123159664394326) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12550824099) (lf 990910679573217476) (lf 8389484589)) (node (lf 981871590655615122) (lf 105015911211163) (lf 68725987057755) (lf 16577781975)) (node (lf 12013854883) (lf 125907840311491) (lf 140202699612375) (lf 3227907)) (node (lf 102816082665643) (lf 14027432139) (lf 127558718357668) (lf 3187075)))) (node (node (node (node (lf 11275534473) (lf 128654135607336) (lf 11275534473) (lf 11275534473)) (lf 368677) (lf 16040714443) (lf 66527500754985)) (node (node (lf 5838659603) (lf 126459138850916) (lf 5838659603) (lf 5838659603)) (lf 828761849185206420) (lf 123709622509781) (lf 16040911055)) (node (lf 14832607389) (lf 139100906021021) (lf 121510733455517) (lf 2072701)) (node (lf 99517413531813) (lf 1035945575865442498) (lf 141302345490649) (lf 3227925))) (node (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 5704933395) (lf 136904835899561)) (node (lf 88520954929301) (lf 8120639529) (lf 16711950553) (lf 17248886961)) (node (lf 10671579287) (lf 140200551866543) (lf 1826911) (lf 572024230268092478)) (node (lf 6912598055) (lf 1044949476048404616) (lf 7181459523) (lf 3195179))) (node (node (node (lf 12013756563) (lf 2031736) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 51132995624981) (lf 131407411962027)) (node (lf 10404368998033204142098) (lf 4501284810151336230954) (lf 121510733439179) (lf 2023651)) (node (lf 2617548835) (lf 14161633475) (lf 69825364418591) (lf 17249067257)) (node (lf 101716168335497) (lf 129207314800843) (lf 55531981545509) (lf 3318163))) (node (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834773) (lf 990909030104334484) (lf 1639378441197944876)) (node (lf 4093878299) (lf 855787295844155546) (lf 51133398294557) (lf 141303956185305)) (node (lf 8338730055520019054755) (lf 15369674949) (lf 140202699579599) (lf 3178761)) (node (lf 129205167038635) (lf 14832771277) (lf 495453140528414790) (lf 1245208)))) (node (node (node (node (lf 1417373) (lf 102266661453876) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 8781650092566125297862) (lf 15638257893)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 4228276247) (lf 15101272279) (lf 140203773485287)) (node (lf 4228128799) (lf 1135011022429913260) (lf 139103322218709) (lf 141304224522429)) (node (lf 810742502202319010) (lf 14564335815) (lf 9445746397716005191840) (lf 3227927))) (node (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 6107586627) (lf 1908905)) (node (lf 101715094446217) (lf 66524279119897) (lf 9150593986187843240088) (lf 140753462165680)) (node (lf 14966579351) (lf 139650796044446) (lf 53332690034719) (lf 140204310388959)) (node (lf 127005338427555) (lf 1663051) (lf 15772459235) (lf 3277117))) (node (node (node (lf 29138736029715) (lf 119860995244116) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 50583239802900) (lf 130857656139946)) (node (lf 102814874558611) (lf 105016045559987) (lf 999920078253867210) (lf 1859763)) (node (lf 3422904355) (lf 46734412128323) (lf 140202833862875) (lf 141304224751841)) (node (lf 8560118009301034123428) (lf 1053962173398221003) (lf 128108474425509) (lf 3309933))) (node (node (node (lf 117108525703317) (lf 125358956118106) (lf 117108525703317) (lf 117108525703317)) (lf 270246767524986900) (lf 51682885648454) (lf 61030076833839)) (node (lf 6241394717) (lf 33539064504365) (lf 53332555767837) (lf 1121531562716496056)) (node (lf 55528894275619) (lf 56630687883331) (lf 9371954918371161194654) (lf 3244301)) (node (lf 129205167022243) (lf 6376005711) (lf 135805726957799) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19044cd4ab982ce069255bc16f02da0bca55ac39b0bc92ace2e08a9c956312f437f4aaf843a0bca556c66710cd2aae0da85b50bf12aa61ba85ee8bd3063c2f448d191a200aa553c1f705ed2a960ff82f2891b1b642464aa3870e1242550c26905e5285e3748a16953f1ba437f4a9d86d6179254dc38709152a662b7874e952f10943604a958872217a549c3750bc92a4611f865e9437016450d491984c20cb416c433f827a050448c433d867e00b419e4a538a06294c38e4a8f866a155c3994a8d8d9a09f2292c5290a4e00920edc5230a4a00920ecc1db03b20ef2545c02100460c72544c6130bf52a1e14b82930226021a4fdc63d13f52a160c785e695071a7419b874895031d5c53fc6e9094a25d253ec62f0bdd29ee19d8a7984761afa53bc23b0d8529d6221849b08e529ce27084e306ae0f72538c5a90b5622823c3c7ef0f0d29be1a783dc8fc71fbc3f14a6d84b609f2535c6e50eae1be2534c70313e1299e26b86e294cb07fc3314a638d1a1812530c68d0d81297e1ec865c94bb1a7c3a3491f830a247a52dc65b09cd2966369845e94af16a430a8a18945b12645164a558d5e1972529c0fd0b1929462d8867b1425293e2df85e4949b127c2d149f7801601444fb4a4b8e161cc2524c65b05f528b63778a2c948f06141404a458ea628c634a8a30948709cc371497b8dce25ea520c1bb0c0d28fe1348992947b1bb42454a3b8c6222e251cc443091528de37687468f171e2c0154a358b7a28ce30d85e494631bac3a34a2f887214e44ff47af80561e343f387af028d28b622188c89457002c07589f694531c24181871c8e7f1cfc32e49538dd2254a4f5c5a913d5289e1938732922b173448a4a2584b209f2511c3270e9128061be8a00943b017450e4a2180f60a6250fc2cb01020b3a50ec35d08e9286e50686e2943306142ed46578cae0bea496c92d0055285e25286fe942b01a41404a13836617e2508c2590da9283e2e2865c941b002400585ce94170bf438e4a0988621202503c43113fd2816218845c940705ac3714a018cf217da4ffc095090127f617e872493f70b0c37d49f98862117a4fbc3dd09cd24de376893693eb1d4c39049f38cf617da4f8c5430e5d27be13082a493db19ec2fc49eb836617ea4f4c435086e23524f3c6230eba1bea4f2c75d0e41278e38989e184c21b524efc5150e411dae3f8876a91b3236401549dd812a0a9a4edc25905490f1632983e307892576034895c93b318b4302477b8ef600724ebc43113a91da612f87678ed21d9a4eac06908bd274e034827e92b3112c4ac49d180561a243c787d70fd10c861a783f106f50c7e190801f063d273e22284e0939b1c0c38e49cb80a602924e4c699037e181a4e3c91b07b526a61ca89a8938b1bbc0068393138718144e0c60b0d3207024dfc3f906f526f6247839f092923a628d88e8937712e42d149b9871a18124dbc6950d7926d6385872e9367189430349b186d617aa4d7c6c7047a1af24d6c18f1357170c2f341b98372078a4d4c6970c09269e1b885e4934b06542f349a3865a259a4d0c2250049267e17e8722933b1a3c486499b897a1c024ccc6d7127d265e18c8722932b16fc32f49938b7e1b8a4c8c19b0c6610062df85e687ff0ffc20047d98a3e1c9a3c8c7d90eeb00ac3ba8790931f0c0c16c498d8dbe197a4c5c6850e5d26261898724930f03ac17d4985804a0de42f649838b5217ea4c0c5770d521d1a4bfc38f0c0925f6122803292f7188c37c49798a8e163c200c4010e5d25de374891892eb18ec37c45fd8cf617f24b9c51d12e30dcc23747a38fde1e8a4b7c141068125b639984090e6125ae13482f492d300ac06b87890f4b1fc43d249678a861cca4b2c47f080e1cba4b1c31305e9258614885ec927f066c49f495f8ec21c824aec43108c1256e3aa872092b315b41eb84e692af0db423749498dda25224aac6950e91254e24d86fc92a3129437c494f8c7a24f24a6c53d0e65252e29b848e9293110c24b8565091d251e2b88494928b0c4c39149438336179a4a0c4450a16138249fc6330bcd24f616186fe92771b5c2f3493986ee17ba49bc56f092924d6277871c92670e3c493493189621be2497c51f0e4124b63c587c98fda1f22495c5b10da924a62178460924f110c24c8490924b1d8c37c492384b60c0c13e49218b6610ec36a491f84b20abc140491d87f2009248dc3f30e412466221849b091d245e20d890e922b07fc3324913837618ac30549118dce1b8a487c2490065243637287570e8d242e37082e709c124260f782f6920f1a6c3a98746920b1d4c391490380ba117a480c0530dc523fe08b82f491fb0bd40a084e091f703ac27048f9812a0a9247bc1b3054523d617a86db0e9123ce2ba8573006523c637585c50dc523be032845e91a7001c0c388d291db114c475c451001d23a628c8024862f0c5c473c3150049239617c88e384de2386138800e91bf1a3c32f48dd87a2009246dc6a70d4a00ca46cc7890edb00743b6877c8ecf1d9c00348d78b960f6433148d5800e234e00e87670fde1dea468c7870fde1f3a467c3150e4923361eb857309bd232e196873091930e3c24548c7836a06dc462c00700561dac3f8878891871e2401548c186a20d3c32e48bf8376182a45ec1790bd922ee1b885ec91730ddc2f248b7810211d245ac2b31041) (q (ReplayFast.packedGroup 6 0x151c5cf47798ef220825b9c72108422dca031c78711862e1c5ce845f08ba0d8c1b0877b00c61daa5c7c62512fd0d7e3c388c3170e0d7c5ce845e86bf019c030877b06be1daa5a5c5af0b5a1daa4cfc54314111de63bc884e92d316f42df888d0cf6223a3bccb4b171e1de440d88b312d2267c4004b9d886a10dc3b5499f80d20aec387825b09820a04196827a92f305b4100496990360abc26089691035252e046894a92d31c3c05688cb065a0732465c2ff17221c3c0bd827b173a0cc4197872d04551de65c78b4b0ef21c3c42d47798ef2216a3d5c43110f51de64cf88cb0ef2201440c47799196267c15e88568467129c1c7849084571eac0a38978839b096c140806900ca0bfc5c887310e6615242a3822b12d21e1c46187770f761e9406b82dd02ba004412681cc845708ac1178233039a0b7406b87a70ef200423b8c22b0466073a2ddc22f11b10d2636a8461069216ea13dc7330a8e15243988b9102f6096c3b8818102f6061412d84fb170e2e0c3c188c30daa1a0c343822f0b760d2416b827b08c11dc64778771086a11745d0c3490da91dc63b8876f0f521e2c06b822f05b92e765c8872f0e6215242a3832f12d31e1c3c588c30ef62e1c1af88ef0edd232e2608809173a15242a388cb0e5a2e4412d87230e420bf427482d905ae25a4477c43711dd0d7e21a835f08b92d261528acd1692026a5cec25b0e660cc41978b9105fe25e43d58b9d028d1eae3d587ad0f0e2e1c5cfc3ff0b15267e40482af10122bdc4cf81850cf20b4439187210a360c7411188510c5e1afa5cec72305fa274a5cdc5cd03ea197a5c9c0950fe52e4612d830100d609fa5c7cb4b171e1c3c5c888b2971f2d2c5c98b8f11662c3c5cbc5430a6e096c57b872d10f2206c45782bd10d20a8c0d98b96973316f430d85e6972f28b44524b95830a29b25c9cb4b171e21a440d88b3161e14dc2a1887912ee0234157825b16b92e464ef886a971f277c4244969845e25a25c6c41514dd2e2e31785e4971318742f24b8789fe13ec3b64b85857a0bfe12d82fe88b30a0436784590bb52e0e0bd818113d12e06275843313a92dfe21a84370ecd267e4cf8a6c96fb16f430d897e96972d2c4274b7b88821dba5a5cb4b10b52de633b801d0fc12d2e5a58b778a7a21325bac49b0dd21be250ec18514392dce274858a943b176c50e828096e316dc5b7c43f0da92db60d881ad11892dae2de861b11712da61ae85e485ff0bfc0c0827c81a3110421f80d111892d9e4eb88028c97192c2644b65865a2cca5b1c1170a592d86275845e96bf18bc2f34b5d865a0a925adc5bd0c3a1b9c3024b4b96962c3a5acc331065e23625abc4390da92d5606988d496a70cb442d400786ca001c3e24b5184b61b525a7c6e50e952cf659e80d4969b1dbc3d34b4b8e1e1c544444b498f3e1e2a5a3c6e7168b18a437d4b4389f62d061b1845c967f16a436a4b3d8f4a230a59dc58b08421af259cc439090125e62c6897909f62362402c2b70566201259bc70f0e1a20e259acb35166e21f42a6886e966f14f42a1886c966b225443d853911112cce13082a2966307c43304b2f912213bc4424b2d881e10641dd4b2b874a0eac3604485812a1212594c2b9056e1fca593c89509de2222592c243048e05da591c1bf0c1d2c860ff865e963f105432e4b1d8c4a181258dc7090e0a210258cc13f01512c5e20c839693db16c44f64b15961e20ca589c13b01d92c464568667113d2c3e196873293d7227c40e89eb114d2c360168582961717342bfc26b0dc515ee2bf802f0af52c263848703108d2c1e22385cb0dc52c162e3860496070a5414d826b034121fe44584ef10fd2c0623a811508dd2bfe13684490dc52bf6383870910712bee10d865e8fe3002413687f095f316a40d986d50bf611ec15347c182ce1f024e2c1851245244e269865c8fe301ec3f7c297052a08940d047ed89621f9e31486fe8fb70f641ad47d789621f2e31a86fe8f8308740cf47b78b8e27123dac6e7122500763e0801c800f1f04003402b8fae00aa3c0c7e70f011dce3f387728ee31f9c3b8476f8fda1dba3d8c7ed0f611e7e3f6879e8f2f1fb43cb47798fda1de23cdc7f10f951e563f887b68f1f1fc43ca478d8fde1ed23c2c7ef0f3516ee3ed85ba80571e3c01547818f1a00aa00ec78500391dfe3bf801c8ee71e0400e40078ee6001a3b8c771000d1dbe3b780069437015c50d49f788a627da515c45314552a262d48a8893471c3c4d145fd8b6217f24cdc2c713352556375895492c709a44b149c98b92272257bc70f1195244e2e4891295eb1c0c3984af38c6a285a55cc21d15710cfe374833e92671bbc4994a6f87e229ba578c1170a6a2bbe011832495db0f5c26f4aeb87ae1972574c6bf08221b1a573c3d7083d2b9615888f895c70ccc3984ae1802a032a4d4c6ef135125fe377897e95bf1bbc37147898e062b44340802b0f121df63f8877d0cde19b400e4add83de092a56dc3f10bc92b6609d82f495af10e442e4ad583ee0bca3c3c78700552b4e37685650e9517d62fa82a295a3140c567c30b0e392b3611a823305452b2e19a8ac98a921cca563c10304fd1e0e00e87d70f052b162a68ac3887211fa42fc4ef10bd2b0612c809505620a9a55fc5a910c51dae3b58006931b26341794abd83fa0bca55dc05d04fd1f0e3f887c29337) (ReplayFast.packedGroup 6 0xb22621c6810f0d310619a82a502561cca049c33501260a9261fc6330bdd30f62228476987714f4386873309960c9c06682f498731b643a349698a8a25a23dfc261054d0c363b987bf061930de2ba84de95931c3c1988ac8986b041408089f89867129c2474c318e1a2c52617c333159a1cc2616c1fd0cbd30ae2eb84609853116c1404c278d1a2e3a2e9c6d50ba61172612c14102760bda587c70f0a6e2c3a611c5ad0b5e1d9a254c4a9058e1bf2610c1b3039d307e33985ad0b5e235260ec76312eb12dc4ba40c78196031c098814e983700c419d4c1986c60d8446a4145828a163260bc41509c904d609a814e97b3125c5ec4c15858a304e0408294982318ec1de4c0f86fe0e044624c0d86320c6c012491d8e461c8418c831b1239268639187210bce045c4d04c0b885a0eea604c34d072d301e21685a4980b0bd410f82fa98071b4413e4c01826a0532469c17f11a5298e2e28a6297ff16bc12e86d497eb1db45fa4bfd860609fa5fdc13701492fe62e38bf78b92003a5fac405025a230a5f9c2a504620a9a5f8c373172d2fbe318893897db15444c54b95857a2e525f5c68d0c0d2fa63638be78442179a519c37914652f9621984ca97c7012404247d98ec21f625f0c76117ad08360ac820d03d92f7e0ad818897bb212c2a6884c97b72f6c4614791888a142c23945598f2215625edcb4b0da92f66221847297af143c3904bd5803a1f425e9c853145a212a464c49f11911f9e37387e697a3140c183871c84271c3c39941d383a60744109824c979f16fc45c4bb5976a20825e6c4e104f611da5e5c4e913f92f262db8674978b10cc22e4bb9819a0b6a5dac12710b52eae1bb8b97888612642374b87806e026a5c2c4450a2a11ca5c1c32b1185049e093884e82c305845da4a9f897a1f2a093c809024e1c3c1968bb8910b110c2228b34903312a454f47d58dce1f523f6c43108fd1f5625e87e68f1b129446446498dce1fb20abc53d1629049e42c81570eba049a2ddcb1309c9130e53a827b139d0c0620983dc85ff0c0426f415782ae0bfc40c82af0985140610f865e8987224440c8b830b76221217fc1570e1e140440882bd05fe13043ea88610c920cc4197878c85ff1c3c17f84c28fab115415e84c10fa9140640281570e1e0cb42804b838e1e0cb45d548cb82f22e620abc157109d0d7e2e686e282af1c3c0ab8b0e869304ec02d43018276139213dc109009602120bdc10908ed055e0ab8455172e14f40ab832d109a14dc387825b0a2a273c066817a845706cc59941cd84b609ea0bdc9fd05b1055e427815716ee20240e6884917022f1444284ff09f605ea0e6c8490456215a0abc157039a08ba15dc679119505ee03482bb0e1e1ccc19783310e5e096c5c28281030a05ec1af878313161a045c1834884f70c04563422f8e1e2c3a0e6c4e904b614dc2a181cd1016203422584e1019a151c2a4870f065a1cc416e82d9041e08bc5c388c282af1c3c587825b0a92151c2a181cd1032202c402832d15ee23bc5a48b33159a01a44ea88c30502055c5ce41cd839a212426088570a8e15241af832f04f5073642484c110ae0cb40e64bc58e1e1ccc1978331178a215a5e3c17b05012f163878b9f06bd09ee03482bb0e1e096c13d828086bf01a415d825b170a0a040bd835e919707a432f422b8e1e1ccc1978331170a2f1411541cd857a1c3c46581cc978b0af45c84baf860a084416b4b5d84c22d72093c12710412ea603c8118964f1ccc19783310e3a162c5cf830507ce2362407c6310bcd1f4e311897e8ef317145c741278ef2049c3e98b2714511f4e0938779101e0abc3e9485f89fa217a3e9c1270ef21f4c407c8110b76203a3e9c1270ef22ea419684c390fa0b44584830304b628a416c84c30e650bfe1818a6d02f6096c13f82ff172a21f451483ed09f21e0c3dc87df0fa62ebc5b8867497530b443bc8b09065a2ea25e1c44308e9254e08880ca8b7713bc51441278b76207415781268247048c01f80d6824f049c2dd89530ef12f061bb847492a721ac40e844512a52efe2d486150bb52ef602e8bbb896211ca4a9ca2909d20c0c4358b95113e096c5d947d3807200f416d86d5045a2ed22ddc12709820b443bc8b090b76204419682af04b60c0c51483ed05fe142407c82d88a1314243b987d28fab0c0c12d8a29158e0fb428487d505fe00722ddc1270ef20b44584832d1776202c2808733055a150c406880512a62062280c7330a8e152456883031452140412d8a6d05ae1cc410b85ba97770b445848bb8975713045d5458f8846163a5dcc2af17532b4439985470a9228a428082ff0eda2ea44614bab84b60c0c5148ad105b21ccc280854917552ede01b843d09012ed632681ec976709fc02e837708ed2ec61bb846e975f29b417f817b11a92eb61b8846e9757096c17f827f0ee600e43d480d6824f1de40938ba7112925a608f858c824f1de41688b09065a2e9c4b4873304b60c0c09382d892d325a45d4c73104b60c0c11782d692d32044157896d0f0e28a4282850705fe1dea324c81104b60c0c44882bd172a222c16b87310c9207a433c89690cbe223a5d3c4fd1451259632881ec8aab15544b24ba5880e11fa5d1c55513151e3615e825b060628a45c28a6d172209fc1f6817b00ca115c3bd877f0ede1b543d1878d0b6e035c0f682da973f))) (q (q (ReplayFast.packedGroup 6 0x21a455688629b730e4c0074db78726183a487c41d0282243a6dac6970d3200ca6d9c7b10efd36c61ec8d549b5f0e540194dad804a0de42374dab895e356c2394da9833a17b26d3c38b091936963498c4384a21b020bac6610cba05d410044938d06310a246c48d0925368e35b822696c310cc5b048dd91ba13826d0c445139e237626f80e311b9367e374849b14712b5618a8ad498030ae43fb45a58b4a30042cd48398e261c4441c4d9d896218ec535492f8e461c842938c0c8ebf1d7c49741fb83f600ca4c2c6e103220c6414c431b9b3a0c6418d89849b3b1b8414c84670e49366e35a859e9b330be409c80ee9b2f14dc20c872f0c1e19ec4394d95862e1c924c2c6dd1309364e3a989f51b231c8c18a85249b1f0a4c50f8298995b1d846564d8d8886212a6c5c73112da27426c4c0ef004a04e418a81f305e5361e1778d4c9b0b0ab414b88049b071a4434980329b031a44019493589822bf449a4d7f80ea33aa6becd7d1026185c44b4d7d8c26186440a4d7b913a186440d4d7984320c326bbc435086e231a6bac187043209f26b9c6250d2e0e342974d718a2e144c0124d6f8dc2111c2248297031a003a3d6c0810f59069611281a49adb1d6c5694d6b8aea00ca6b4c4891631304e36b88b8976f1d8c53f47ad98260a5c1128147822e0c8a07dc43108be16345db80fb015e051c036878f0f59359e20b8d658896139c49b84df1ac7043468a4d618092029256cc14115b1357e36d86df0c162c1412381c09abb12ac2394d5b8a3a14840124d598a2613926abcd5711661c1c4444d578e061c344434d558cc6197412182009a9f19746a786609aa71b5c3a0865c9aa31a3c32e86610e92353e2e68d4d848208026a5c519181a1c8a624c6e718910d2636f86dd027e0d226a4c00d07aa080a6a3c6ab0e9d267e04680a3133e209268ac1371a29351630f86069a87038c17c4d4183ee197a69fc38b091534f633d882c9a1318fc6844d3b8d361d1a69cc24f0d8534de2d586d49a6b10c44f04d338146003a698c13d00b5338e67181dd002d34be1968261055534b604e800e9a57086c12a41e38376078a694c4a10915349e11282f282bf057c0f64d258e661cbc264823508062742691c66710593486130881e9a3f0fcc1ee4d1d907a06144034d1b827a0cea68cc4e709be04340764d17803e14d268ac05101d9217e42f886109ea21f2689c32109ce137c08683f90a69344608983249a1f10c436a4d0d8482197a685c3b907760fd41bd4d09802a079257cc2470065183630a8af8824f09d4093460982120092297c60d0c1114ae29580210a5d2ebe3848bae824f1ca40934bd18e122f425b8c71116e12c7e20e8b1e93e716c44f949818dda2602653c699194d2fb63868bec84671bbc1194b238b922c8a48cc70f123129962e68a6499171a7c6454d078dca216a0b0c21102c125e611f8978991b059c6464bfb80a22fea4dcc9b90065341603a805a9a0709846304b6989fa2da45024d01801206545434cff8382182a67ec05d08c933ee13786e299f31bb422186e299ef14f4277858a99eb00240424cf38a8e262a678c08105820a5a677c6eb0dc533b60b381a099d712cc2394ce981020a6249bc44b126d339e16084b301022b824d9c6eb0d2a26ca118c68715ea08c46704ae584b22b92672c00b0109338e6088c09077533862d485f899bf1ccc094c12909013376283871c99b7174c1b24cd988a21b8a5d2c409174923ee22988fa99af065414c4cd58d0e2bd25e2c4f51789334e1ec84de99a30d541cb4ccf81d60be2666c43914212f5607d8bd50845332e25e84b1011533261a8837a998f1ab43604bc781d61392480c1c703c1015602a89008fa309745e3460d8dae1832065c0c901960124055458f803a1db43e888c3023e163a662c08108e5330e1dd8c0907792a861898aa0998309a41498cbf861e0c440124cbd8a861cbc23f8407070932ee19b81fd0d4e32e63a786d70cbd32de36d82f505f6045c10f8024996b0b0c16280169963110c6584cb38b8617b2658c49b08dd2dee21f8b7a995f1bbc1c78933171e2c145fbc09f17ed32b639081db19570c543914b3d89a2132409280f9167932a621684ab0b35329e3138ca5837a181a651c01d0fc219d2650c5d51805305e2228c17139d327e12c8b3e993b326c15182a5036602543ff4c9b90e608ac41b4c99822e043417b4c978e1a15343974c958966030a649c3f107b5324608580ec991f147c4af4c8d843a0802512c2b31449322e2e286eb0c1d321e14a8299058606825b6c6ef0c1d234e1b1836111a51dc62d48c870ee22db2644c483080a12025b6cb6d1186073c10a876c8ee306c43b885f8990f060c0be88d4990b05fc12e828092f712dc4bd4c838c7a2492640c5c50d4630b263fc7530e9131f62a9873298f310e463c4c7b8cf6292a63cc54d090131de386854d0e6531d63a9874a98e710e429c848098e313f45024c6f89be31b620e865c82431a942b9874e823f047c090873298d71d3c357874a98d3097c36a4c678e0a1c72632c265086e1b52631c31305313186382892a98bf13d462ec7070e39316e3ae897a98b310cc27a845e98af1d8c4bd4bc3893a2f0a62ac7b10311314e20285f698a307f43324c4f84920d02626c1fd066e0bea625c75517ad312631586fe988f10cc22f4c458c7a) (ReplayFast.packedGroup 6 0xe9c28b8445006200b4124823b14de139c076873b0c4a286a39dc73b0d8537761fa83f9064226fc664800b08a2377470a84e7067a1144006800b0e7a1d0c3918c0d148538a650288629c2b0fd44df83a706420c9c58d8e291c2a0fd44df84510642002c728cddd09cd38e64348a0510f138a60058ddd08a2139c3a2c1410e7a1d142b98a7700653776086813901d92c7e358822687eb18c41fa48eb997e0a621face291c722c7c73188eb1caa0fd472848eb9cc614dc7148445163e23ac1fa832706ba092419b82411c4e32047298e610b4e1b7c07583d105f20eac65f847300f2009418a86110c7e295c6ee8df89cc70fd44758b1f11f6334c0074e29963e23ac1908e29121e398632e86610dba0bbc2724e53849223040074e2989be138c36e82ef0cc52c7e4758e290bba389c7298141163e00ca729c8eb1c52177471383f519a62bb6729800f08a62bb40194e538272003c22984e09c53394c1fa88eb1c5238e41a183f511d638a471c8e53088a23340194e5f888a138471f8e209ca70fd44758e291c7211141ae82491c4e396446085a707a2003c1d584731c7e273c19e823b0482184439e87211ca639760bc8e5b8bb62142714c3211c52396401988ed09be2c7c20e8cc90046353a72cc2491662353a72bc8fb1c9e137a72ac033082a2f1e2298bc6944309b451048eb8c6223aa64dcc9b1019394e03d8079063e089c01247f59c2e20dc4ff87f49c0b215463d885291d723ac70283f51ba603ac728c369001d393e1a7800e9c9b347440f4d3d9a7a20aa725c8ab0cf6229271ec2c1052938164758dd3027238fc2228e209bcf1adc31f81a3063e089a475ce3d064223ac6f387210e7a381471483409c8f227c45685ab1bf123ae1fa8e3d1c0a391c1938ded1c2a0c8447d88eb09bd381671e832107ea0c9c19b88ed09ca137c17187251c09392645a88569c7b0fd471e8e489c8f0c847148e469c930c8471483430642391e0198e458ae623b426f4e4399221c92720ce410e1e1c2c4204e41908e1c4c4564e3d86420fd44768e3d09bd38fe0258e0096372c6c4228713115538f611d8249074e1b0c39e833c9c6f114c0074e358922160a6f4cde90bb638b2711c1790bb516ee010802306450fd61fa85bb1c7200cc7118e351c6e38f271ac5c30bc638d271ece230b76374c1718725088a0fd453784df1c7200cc19b8e3b864e3812711c3f50b7638e471180329c73050409c89ce9c47388c71bc5cd1c4d388e01685bb088a00247118dd28b7718c42dd4e3584de0914719c1f902ed38be19b8b23867200ca2ddc5bb07ea00341ae837b0642008c1ce8b23028200cc19b81f912fa09bc71789891c6605dc31f81a69c671b7439282e309c938be1938a651c0b37b470a4de9913e37a44564b2394ca09bc1938de709c6137c07482ef0dba1b64019897d04920cdc0bb8b2302f23812716c89718f62262702ce2d1bdb37b471745bb801a002470286dd0bba0dec19080210b76137a702c6311c0938c6584870f108938ae47b87f29c4f09246864e0587ea0e9c1ce800d06ba0dec1908e290042389c004803301da0924271865d1c56139436c844b1646160c4af8179064e18447028b091c5f38344594e0594e23812716ca710c2238162ed8e05113d38ae00480ed09c600cc11d82490e7a1b0a713ce271c53050409c84e29c4f0024019897d01da090427286e102ed389641e86671081380608480ec87eb380422283f5005e002460b8e2381da0424710c3ab08e5263e12d898e9c3f05bc3714e1d8b6217e270dc8670b62219270cc44b1479385e41b84311069222e44588629c2b14dc3998b1087eb00c41378e01182e0bbc1fa85c30bc618cc30d8dee87eb18ec1fa4e1394e238462ed8667105a382e0c2881687eb380460b82e30e4a0c9c1fa8e0b0a6e10545328e0f96221ccc706c7030e1622aa705ce01182e0b8c1fa844509be0f5c3128725064e2c446fe88ab18f622926fecdfd1c06382633388549c0f22a444d8667115d381653887310bb6380e44c867b112d0fd660b80e3088a00bc006857307ea0f24209840b07560ebc31f8a3d1c061d6c2cd4e03804a053c2398a1f019609ec0c88cc09c0318c47004891916621ac44888949c03003419083f51be937e66fc88309bff00c46f74dfd9bda1cc2588cb1111650fd62b9869b07e937ee40a8a19112d37e640e8a19113d37de12a87650d8537d6018802f0681295e44e88a51036295c4174df3916621e42a188929be317244884a7194e222642d888969bdf07140bb4ded8e061c14456489189fa117243bc8770a8622426f5c6f10dc5222e27e888a9bd316ac2ed4de789c60b8c3924de584b20a8a6f1c25911ed378627e884e87eb137c222837b07ea0e7420f4ddf8dde12426eec7030e65376e01283d10cb9350e65f8d429bb304dc02880aa9baf184c6704cd388a2334a5c1c329170537560d8867f0bf1318e1348c629ba7111460b8a6f09c92aee55d847683c706340f14dd183ea198a4ddc42d1375373e34f874e9b9b1b8c6e5c26b1b9309b40074dc78dbe0a5a307c5bd0c0a183c31081c09b8b066c31085e69b87363424e8cc49b83065c14d4bc381022f0a5aac5bd0c42181a067c0cf16a932be3128cae9b7f1d4c4974dbd8f46035263fc69d18fd34fe24c8d3e9b7711d458080848b2f165c2ca846e955b)) (q (ReplayFast.packedGroup 6 0x1244024c049001d02162e681fb0cbd0136026820506ba02144df846d1ae239ec31f83a70c4a16ec01688970cf2348426c86550cb227ac6e48dd10db6003c02d87ef013a0b3a6e8c26b032237ba690ca1f001e039c2738537027e39d4136805a943f17346e848978eca1b0c10d82210446197c36f8299176a21646f388428b771d946c186c30436093c44b40858c7e021209ac2ff07a200b406489cf027e158402d81351bed032606e80e71cb9021602682050c4a0e741d783ab1a4216ec33c82ff064219542398a1f010a14dc2b085711cce39d2042c4e10212012c68a812f091a03243788dc9010916ee69082050c4a0e9c1d5804d1d020dcc2dd84729d0300b41bd83210046137c2b08df69a4308146c18d209baf06cc6eb4d21840a189402683ab05be1844745837308e62b9c1eb8e810b9a196c690803303860094127824a9d172164584835d06f60c8401084df09ca197458985370b4e00d458a817c9ceb2ed4422884716121cba4f8c85b1096213c71889f08b770d742dd85611cea27ae5da89ea9d03197c0fd8e771cfb07c40194e77970a009273ac08300f6397609a802495cf137c74484e4809b0814026839d074e2b9c34789bf1ae2216472e857509a62cc40194e5d840a0b7c312868f137e35c431f846d06ba31ac36b86db0cbe087410f829910ae379e40287f513d720f44038e4d177e20fa3fac85110122714410404d8c7e0e9c1d582050d1e013436b865d0cbe0f4419084730b761ce436182371a5516ee2708609009604d65cd800e809b0eac16f82050d1e1d2409a86df14aa197c190817308e60134007413585be081463585750a6e1a3c3a4863f07560e9c73e8859073a38641d786110dc6169c2e68d21026a16ec16580cb0fea0dcc23980251c7e379c32d84e48feb0d74190866109ca07a406689eb0e121fd24f5c2071cea27ac72e45bb8b76397e2398e5b80f6003a2ddc37b0642008c2dd84e5034237ae71f82989a4300841bd8473170b01e400749eb85b6385442c420784b23482102c35d0c223a0472082070dba1b842228453137e0dec19080210046189431f820509c614dc58a885a840b03b4016800f040a07140bb817914e2396a103ce791cfe397c1d58b8506f6008c19084e500422c4c00482070c4a283402b8e810c7e0b7c0e18deb027615b401987210d5e39da0bec89f108e22c4453881d10d609840d982b70daa176c21a89eb19c20a8c0be876b080e2e0a5c2cdd3170a3a2609d8e3e9c4b199c4524e0f962214dc7078e251d0f0cb44224e25865a3892742c3ab074e166a72fc4df1cbe0c82741c185105d3a0673c89f51cff14544df4e7d8abe1d6c2cd8e7b8a1626fa73cce7110b1397e26f8e5f005e29ba73bc6b7049539d641e882904b6385416d4e7390c621c44458a049ce338244284e3b8aba107a16fc63b05bd36061348e7285c7090411d822685bf0b8c1b582de87eb1bbc24542e385be0da41714343856620a2171c2df06a20d3c1a183f505c623a46c08de983ee198a6c0c2e306860fd44748625074e0b7c1a6834f08a20d7450d83151cea18441a08327048208ec113817914e237a2171c3f507f218941a182df069e0d341d38e7507560d44228835d0c22360468984e70a220bbc01288d705c538b64358a0510f5388e20f803285c70bb417182ef0dc61bc45888a71064e39c4716823b1c46089a6c0c34305be0d3c1a683a71cea0d440a08e3b1c4e36044604e75866e0ce401985730d36107a16fc63f05bd39be36682a49437050450d4e2b8dde29de47186e2902709bc00742df9cde0ddc1fa83f90c4a0e9c1ce88131cde35c428a846d0a1611141d583430eca29dc7158e710de20d0409e80e90282286c35886e305be39ce13781a28d631b7c2e68ddc85bf07dc371865f0d620b7a738c341027a05042464e2b9ae209a465f88eb043a06446f1c2f91bb303ac00748139cde0ddc1fa8e6f0a160d0c28b8339029e0cdc6b8851508da0eac1fc832706ba0e741d78e191bc6089410e863f102609a414a82f9059e376464a4de386720cdc19388eb10252b9e2b986a515cd204e30886250c7e295c40981f70d1e225e33083d70065204e7158e13112e204c6f188289c3315bc70c48eb84d223aa737c3f51cdb18c44df4e6b85de139a734c13d006532ae65588e885bf0bac16f82269ccf1bc46e44e5188a23942732c2b711ed37263718b0b1b91394600583d91ca1398e28880249ca721a421888789c2f045408b8298849309243a343438c620d0a39dcbb5106a385c22e43438e760fd41a184d31cb2394a72ece4d0bb5394e0a0833a86870d0c19e4e15860620826eec05b001d0d0e1fa873b074e0ebc1d5834307f213a41ae868f11820dec222846d0a2a35c45cd868f121a189431f83271bba0cec68d81330272030c167800f00b61fc412b8e151c57201442b4e1590a638ac47c8c9a9bbb18fc312868f064e1844120823b1c4e1b0c2d386df0b9a003c6f387f1055a38546ee86cd0e1220fc47b88069c2b2114452822b1035377638e82fd1cba0a621a1c39d08960d0c376856f0756122a1a1c73b07ea37740a084d31cb20d0a6eec44b0e760e741d5848b091a1b5c09e8e27068529de1248a768e771cec19e4745891a3454273473b8e760e9c3a2473b9bba111450d873b0675286e017813914de139a39dc3f51bba) (ReplayFast.packedGroup 6 0xdc16f804d07f2349c318837a9a4f13546b88d239a4623846024d2384de07cc17d4cb9896a3312637c56d0ae200ca61bc55d0ac200ca58fc2690dc50d9e75a888e83f307e43974037806e0d3c228836709bd27ae6488dea8bbb366c2ce4367806e0d3c228800b06ce177427282ff1c85177601b834f06a220b41b58e7886cf00dc1b385dc91cf208c0c2880a904b1c941b688e68bbb00dc1a7845109ca038c412803708a20d3c27280e306a220b44f5856f0abe0bfc2b98033074e18942ee45e3963e368a2eec5dd06a20d743088a7106d23ac40bc83670d3a00940f7824f0d86089c39c82e70dc517761b7802503de178c34e824f0d86089c39c82e70bb92c9665f82f2963f360417949eb806e0d3c1a8882d0c4a27aa55bc84b140f212450387f693d70dac29b89ea905320a4691882e954b0adc4044a498cce222a207c40f083a1b0a4f5cb111bda26d6749872e905b114417f8c6f1ba200ca2eec5dd0dc505c63728757150504d61788662806f18ec31f89b505be01340b8882d13d618c401b83a7026927ae53284dd12b904d609a88a905d31b7c26e8a48826b0ba41f88321062e27ac17484dd11c20bec0fb81fd0cb20094089800f026a39524dac171009a0b7c4da8a1984de2a924dac82d009a0b7c4da49eb9216003a4dac8a909ba238417a42e989ca0ba4331495d84de39b2485c57504e203ac6268e54905b18fc4168171009a00dc46e81f709c203a426f83d705be242c179898d1b022c7a485c8fb1216089400785cd16422c9401948cf8d1e32e2416c04d02e200dc46e81f70bba197c2f18b1f02e2013401b84df07ae138407488dd03ee177432f8af90bc623ec4858089001d205e12a86c282e318fc0b841f98cf621520b8c1f90c4a05c43188aaf0c2214dc1ae8e47102b29c440a870b113220b450c8816902b29c439788511a7a176c0c288150cf6205a0fcc625009a233c1378631006e2abc16f835d10ee18fc0f982f305fa0c540fc48a394e221447088e830bb507e64288a570cce0eba0b8c63f009a00dc4678625155e0b7c1d388a313ea39d4071826f11e61a740fc82f3064a093c12586c302e23aba451c04d04de00dc16f820510ee1b5c0f98d271145233e02680371cae2e34454cbc7001d228e026803704de1b8c61b88a30ae61ce41d38eb2914709bc26f887714de07cc6ff487789be13841f880e30049209646780248fe703a417d441f84e21b8a1f0c7030e5d0ebe4548899105a3aa440b41a7837e00ca044c1f302ed00de31d845308961114217804d155e0b7c1ae86110c620dec1d38321073a008401183e107560ebc3128ab70e421c9417e89f513d618fc65686af14e2069c0078155011203a4271853710a22124429884b0bb637bc230847f0902085c01b837f11a90226222844b0fe6114c044814f083d1fce5388df9114622a443b84db8cf626d220fca71089637e420f8827105a209469e85431369107e222844b14e21b8436c842f0dba37ec705841f09b60bec0b68d97011a030c4288849144a212c4ae81850fe5382e37086dd1c6606a44288a2513da382a55bc4450c620c84229804d156e29940074ab785be01343188625088a0dec0118aaf0c7e069c22583ab00420e7419083a706ba184471b8ab714e239cc7588e131d073a0c40d4ab7864a2ada754c18514492ade75686e10dba0bd455b84db1c66166c3578e3a9b2f14dc240887510f61c2c6cb4e6d83fe0bea557c04d05be09a47368ea907f211b46b88cbf155e23aa754c3ab1d513ade1bc88ea9d5339b4222847300f6020c02682df06e609a465f802505e607cc0074e6d9cda3aa275ac4fd10cd3aa6318804d13120b7c7548bc7001e299473c4eb3806638cc59282390d853ac62ed8e729d5f1ce43714e739ce62272756c0e90ac2138a719ce3300653aae3478dda9d5309a41f88321197e178c179896b11d603ac30481f31c9d2c360188b0c9d4f11145738dd314de3a960178e3e809b18ec0264ea39bc221226ebcdd711493a8614c8293058a021a74fcb091d353a7674d870910653a6e74c871c918b09b44624e999c2a20ca74bc849140a212a74ac4af19893a4e42a867b10a53a4657b88329d1f014400749478896251a746c845107613f441a48918f56224243bc87711611eae3d5886a9d17009403f8daa98df0f5c6374c6d87ae31b2742c83b0a8620da740c3d70aba137a6fbc8491bee216273ac4e109ca15cc5374e6785b60b5c16ac12501ad08b613082d483db0b6c16c822d03d919563848654986f15d401782df18d61b6461b84e107e229bc34780c89cbb348401248c5859609ac007432985b20b6c194832b03d6231271ac0e1001d37de4278c7110951cfe39f84de809b18c40264def88c2040c22e4de7859e1fba6ebc4fd1119374632e82430cc5373e57b883c9b931a9c5984d218d4e07c432f4b138dd6373a102c74f09be05d620b8a6e809b08140268e7f13d618fc0ba49eb8dba1114390832114a905d6102839d0756013473f89f50e421c94357876102ea0dcc6068897976a20ca0bace7f06f60c84010802309be139417f865d02ea2c4c02886d7006238d2026c20506ba013436e842f088a26fc1bd83210046189431f865d0cc629546aa868f0d2207ec44b85611d09225e4488679112e210c41e88071bae20fa44bc67915ed195618182da8b77)))) (q (q (ReplayFast.packedGroup 6 0x380215bc45b1ae1060e22284ab0a16250465485dd1d02334c3578107025e00dc0a6808508e2006603a800e800b214c00c86310ed20014428880917c200dc142861103060adc424445b83ee116c33042b7909e1b3436585a90c862d0c15b84e90b1e162c34283fd0bed0ade38b85890b5220144108d75030a0adc2ed458f89d223a422f858d0b16082c5ea41838306212222dc4d905f1060e142872f0d0e060a142c3d1085214641fd41839316213c39584e909f613fc2c4858f030608645df845b100a0a14410472b8b1a162c08f87870f9e0f9c211467787a2164621483fa8b13303439240058c6221440028808825719cc2c7400582560064308800510d22184381867114a619cc0d8898b0b1d0e0e5e88b58800b34f40024361905e3a0c6ba8bbf056f0d8433b42158f9e108a002c12b0032184400241d580960a62002c5a90e5e1a1439987d110b2213c33880050e7504ae3b48019109234f42d4873310b204ac3e8884a82571ccc193898b0c2210b423e8479000a2c544108063997e09a400dc2f505e6038c3e340199bd604ac4298809056e212430881b10b522f8403180190036060c10a8bbf03aa0d8442785430a8e15243b887870f1610dc3bb87c900220e0c03085f708be1cac2c486d5008202c2031c61117c2018c427412b8256214a23ec03708f904ae4048c691bd60adc308812b10d2224c0318183042a3082095c6730ce21c0c30881b102562184281c5470a92230c3c3876d0f9e140c211871d01fa1642095c6730e0618440d885a90982018c09544058b961f6a031c1b10b52150c2a3854900c61f7c3c5412b880a25b40954c699bd631a442c41b183621a1c670436390d20d8c1f68e3898d3212430882310ce61c0c2c384c1080a25b415b86730c2216a4260812a8f8f07dc012447d87a214341fd40058b5219c4339818511ee176c3b6877b0efe0d843e3800516fe31a43b744058b5219c4118872d025a17dc202870308fa15626f5c63110a12b8e3438ae299bb0f441fd48f7861633723efc7c900091d1622284ab0e891f7610e8cec8fa3282414f8d0e8e7713f45298b270e751da63b4885488fb155c46181ad0ed9018e2a48062825723dc0d98263025506b62838c350e39001600281ad070617ea095c5fb055211f40958dea8ed3214c3088a51101119de15e86770fba1f7c3c1806b0fa21da41404df9825e041c0a64def8a1632a26f5c0630ab1366e41f867b1081365e03d8c3c9aab365c11285bf032a30341e88d549b2f06744748724916f12cc22288b6874712541d1848e999311140418cc8917b22f449142bb85ae0aec3984d818606096c16b4d3d8e06216269dcd71139d34e61ee8bc69a53395447d43ab87563912693c5731a75348e17a84d518d532ae6558720999f09c46674d17931206744744cc99ae211da1cec26901d60e7447d4c6d870e0d6a5b6c04908e92af607588fb180a0bd42738d711146045c1f9853494af17b40bec7c102fa067a48ec6931859239e7138abc91471434731469187ae1a4432e47458a1611ba39dcd790e391ae6184871c8bc730146b843ab87a6003a1d3c0231a2d0e7627383f3197e0b7e4b582f90482080a104c225064905f611282f6816f17042e1800e809b114401980e909cd00de312804d0c6200dc1fc817d016e0eac1ce84e905be082470c837b06ba18445b687530c7e1d3448e8679114508260268631064200dc1fc837b08a205f405b84e70016146c1d380ed005a143c1ce83ab0e8a23a466484e90412235c10f8d80841318fc1bd800d06ba184453882090e7624746068da302f2176c35c43a7809a18c4190803707f20dec228817d016e139c07488e9062a0e9c1ce82df0c7e178c39148a394e230dc7148a0511ce176a2f1c6af1146178a05bc03707f20134318837b08a205f4689851106420eac1ce84e906ba02dc3a28e968d7338a443840b7809a00dc05b84e906ba3a5a05bc03707f201343188cc906420dec228817d1a2614440128de907560e7416f835d091a11442738bfb001a184431f81c310a21ae435789bb016e2c947098a56986f203443988750366387256ec6e91a511ae622884e701d21ae461b8add006530de2138e3a8d731ae41278e22964b23ac134821d16492db634788c0955f16c42fd48a383de388a026c369006e14541bb82df06ba18440268aaf0c7e228c6b881f716da1b7c2e68dd918092db66b8866309b2348a448c21f0cc505f631d817c902b090c11f8b6c82fb224469c82df006e135461b88e9102a31bc4848d3d09d2184463686250c7e29c4720853706ba26d4435845d086e05f2484c3151211205669c8037186e23a469e88911a4e135427482df102934e601b8c3711d215cc2ba8753074e00cc34e8d38902b14dc1ae861106d6189431f88151c8226d4716481594e20c544b588151bf130de01b83f91a7a30dc29a81171122135429b82df06ba18446cb856f1bda31b458886250c7e383c4b58a570e5e384c7014d97806e34f461b88911a4e13a41ae836b1c7238247394c37806e0fe428880250b26165461b8891049e1b0c33c8c6d0abe37b429b872f162131b61b58d269123349c1a8800d006e134c1fc835d1182235c6368dd10cf230dc63780331a7a22446aa801f043e14d46c0ca550e4522462ba853709d207dc474889107c238e269ec3691a4f) (q (ReplayFast.packedGroup 6 0x1a3c00d802107a22af475586610dba1b7c6c38d228037001422d802501c6006c635850106722c8200dc73d09a6006c36f8a548a0300146358e2f07ae23b4273445b8d1e1b5c36d86910cba38bc1f9801a85d3001434782b705d21d4c1d58d270e8e1d242ba845b09a627d222dce5900650eae34786d70cbe087c48242e9800a0ba415b868f1736068c18f83a70756075469387470e9215d4171803283ab1a3c01186d70db21cfc348865f1a420f6407d81d500650eae00282e9074e0adc18f868f1736068c0118da303e20eac4798cd315da31aa1d5c68f0dae1b6439c869119a61384064803285d31a3c2af875b085a1d1c36186d715f50ade002868f03ee197c33083d71c5e1b5c1748c6a80c718fc0314183803e3322039ce6f0e39018e039850300c6060c0124063800a01cc01b85030d1e018c15b845b07561d1c69386b488b7140c222868f08ee23346cb845b15ce15d41ec8b42856f1b5c28082b6875700143478b9b006e0eac0908c6b0d6b15d423ec4d31b9200ca1d5c8b7000a1cf4728800f059e1fc215bc6d70db6197c10e8d8e80c72e6c1348063197e382c15b833706720eac01944058db60a521dac56f146d0a6e7558817004907562ba874c8343114420240738c7e001434781a10cbe1f6c039801f16b233b414d81d5001209ac1678a8683ab003c13681d4853701cc00f80050d1e068432f8ced0fb62d64010829b00fa0ed41358b210aea032427086d91b0a31ac115c32704550ed603e8e3511da003c270826d0a6e15bc02d808d1096282442441a18fb601cc00f8b5905361b5c36e86df0b9a18fc0d0800f03ab01dc6f341a1803e0684002807d18721fbc14c800f055a042c270805b0a6e02344258a090902218c432880b0d961b4c30640738fb60a6c01b800500e63aac01286d707a2337435a8d5080e70014039829b076a18fc0ea43b58d1e2e6c46241d5802e0014347847d0fb600dc36b85cb03aa0c9c594822a83ab0014635874915322c5c35a83b480e71f6c14d8005112e01cc0ea8eab004a0c8c36e86df07a22b9c71e41d58d1e2e6c0cb89690d22197c32e8d21043e07524b4c2c10b9638646e34073909200143478037053619dc0128b9b0fb601cc462c6910cbe1974690821f043a07561ec800f08a607543a1c0330aea138207dc6d90e86384c2704073800a11f444b82750dae1b7436f85cb1872003c03987ef055a212c1158859064e3784635884f12d214dc07d8a08845708ac42947db853600143478269118a008400f80e300c61f6c62683391cc207fc6948e1187b2003a581c0370d1e3aac01286d707a2337473086b50e91231614d80370cee0094002868f173607dc1878e0b11ae003a14dc0050536225e3a98d4a8fbf027c007429b88fa0e9c002868f0c7e23143ef84bf022a045c711865f19da0b3c14d44bf874e00147558535097e205e36b83d11aa11f7e31f83a7000a225c40b84bf00420b3c3ef44bf8d6a18fc00b83a7006e00143478eab0a6a1b5c36e85cd0b960f443308d8718d62a6458b83b5897e0ed2462c63f08fa001470888c4845720cc1158808918b0e9c5ac868f1c42045408b8b031c46197c67688c50531388e36f85cd0342385a710c3a716b23aac19186df0b9a068414c8e1980e6003a708c00508fa18fc1d388971c22205e1348e17074e1a3c75585350dae10a454188169c2318fc23e83a7112e09a4002868f1c2e3aac29a86d70dba17341e8866103fa361c0908d6b18d5361e39e8d8709cd30e62b7800f013e0e8a23ec00508fa30e2083c10709c130e63ad868f0abe1d1c36d86d7187228dc3a68d531c4e197c1ec8e1309c238444244e1381920bbc19d4e1189d2228c10f821d0532017422f8431109533ae03f8cea9c1f09ec6e94e0b83ee333a701c23f02da071a700c70f16a137fe2228dfb896611ba6f5c5190e4133ae2228cea9b630f4418b4d4b9a961c826d0c48306fe231c15349db8566276a6a1c1ff02ed2a6e36d8a9b1b950b5612d8303124609fc0bf820d007a07b416a8d809a6312cc6624897834205ac0b38896800b001442d408984de0222670c26f05f132a612082f498db07bc1794b31830a0af422c4a0d8d262cc222cc4590da9107e506841e98d3136c42a4c21962a2f86387883297ab0c5c39346af806e111428a89cf09be1c946698721187a0f44357860901920c5471f427984f2118223ec42b08f9001631f8004977f11142374b218b9a1a445904b59801a172c6d84b43801e2c8601986930109075613681d4957b0f445324959864e0bea4a0c271157a34c401948978fb60f4433147df804a32fc08a829a8fb709a46a180248fa30c3c12981f7032e089a3e7c5cb14bd1dc673586608ed3112c0758271157a256417d85710e8b07f4019473b8b9a2c822eec2711579001600288568b1f1a4401943839ae23682095c5cb07b231b2002c63110a21da400285030256145439080370e4a162461e87610226009418a8896830735c42228cc901063882095c8530ed200142c781830a0634f41c1872f0d0a1a1c427882110b22b44338812a870734f44c58733064e216403186710ce6213c1c188328b1f00dc3a241838306214a281c3d108520dcc28983fa830734f40c1880883630a7436a41838c2206c43b480050a6e060c42c884f0ce619c4281445b939e334c6cb8c3d0192) (ReplayFast.packedGroup 6 0x1792576c4bb15d92c0e25d82c50e010a1e143814712c2228a576c2c70e01228e3b184b7085a1be42cd86d717d2228a54fc5bf16d1268e6e88c8d0cc50a1e4198287109e212c4d1885a95332124581884e950b0b1454f49a58f4a1d3a3f2c119026605422f5cde11d350a1e4b08a6b097a1d5c5a786e5028e258437d890d0d361a744ce833b02721f943ab8b4f0dca258437d890d0d36267414386dd08a611444d2800e850f04e450d84e109ce0fcc1ee85c10dc60a1c2f547e585921f9436e845308a22a1400747e589c2139c1f983dd15321f9250bc763096e2d643804147828e1d8c4b08a170dd2128437c4a17828e285c576896116b32d643b1842d1376166c0608c1107760d3473d4b5992c22d0e3b1842d0b46166c088814d005e338c3634aed896e051a50bc1470ec6258425b870094070ac43fb414790b2051c4ce8e70828f213c42c8aed1406051c50b8849160713f45814a1788961ba416284e1094a2fec2474a03909e2af44b08a16810f012c0848086828f051c42749bf858e1bfa0a3c4e916062af4374896116861bfc225848b074e051c65a8a9b070e26fc60883f70a6a045470b8a03190d2d0e2528abc9663095c369890305292ca674d885896073a7c42c4aed909e2af6419885910b62c24196896710952a660058453100e139a533c75d1a95296e12281c68cef19dc4004a5590d62d9c43d457f8b8615fa521cdcf113d287e222850b095a11ba509c195196527de1358d0092d30884111829892c318ec002490b82ca003a46ec4450a1612b401b846e919f002c05248c590f619ec43a486790ce19ec43548a19c4a228244cc4df1ac6139a445c095056a0a9a26bc8e909ae287a416c1930bd9205e2d88852901b21244108a150fed201e20b83dc8feb258439247e5801a170452147db9a1e212a3d2c02f18351d0e20d8d6680a301444fb84e707e6138239fc6a515d50c8e32f821f06451ade1e880c88d6b21144348d3510f11abe3768d3e8cef21a443c89d7105d19163a989de8c1b0ce400785dd88a617722fcc65f03ee0e0a2f1c5bf0d21001631880048bb30fcc27345a18e123602280c27106cd12fe120866109a61c8223ec7530d1e01cc3a34005800a215a238c6ed1531116e3898b50850b1a74019401b864e1d32002c01b050a00141dac9f511d20c5448243618ade0d821b3c4d50bc50d8e2fd82a10da90a6e1b388aa8037001414d8285003618fc1b1856f0c2227d44ef8a7111d2265c419882104b60ed4431887111321c4c68743b590aa1c4c12d83a304b62174598880c86c718fc002829b050a277c308801b14e227d4474899706c22414103884b05fa0ebc1b187130747343c4244363840e20f441f8835100e207c598864514250d8622586ed076a0e8c6938c6b0d3a39a2174c02f00621a6c19d874c856f10f43b5429b800a1d4c142c01b1cf1075639d800e81f70c0c5ca406389c238fc23b401b80360ba44ef82b7000a018c00d82e901f60eac2ba855f0ae600dc31f80331642068c18f822b088a003c0ea84710535075618f868f03aa0b8c3a440fb800a0ba4142868f0036018c35787470e9a1b5c7138d530cbe0f641b080fa85d300143a9806305d20c7c3ad801b006e18fc1b185730aea2c840d183ab045600cc2818445001e116c012847181c201e423881190966054222dc1f11b450eae2ba857308fa35c21b1c01b0a060ba42228037000a1a3c1b18cd309c2032471f8c3c86c700143a9806305d20d86274845a85d3001400d868f05aa15cc2ba873d05d2242c1158b4285d335c426a81f70e850b563478383197607dc33088cf07ae2c8a15bc01b088a001415b8d7111ba242c11588cd0aea2d0a00dc63f00350a160108023053501ce1d580728457172c1ec882c820f1b740758a5b199d006e031800505d2006c039c8e913e9006e03182e90036201401b80050d1e01cc33b8025020e0a141158748850b18440028063003601cc17480370cee00940838b590d1e1d6c35b8285001e2c842e685750cbe31ac0f4832710b2081c74e8e8d1c2a1c2416b428581e62014394803508a6038446684e509c215d42b7873d0066212c16a865b0dc6095c42c82851d390b56402884b0452190c260865f0496169c0d4845b1d1a214c2fc85fb080e1a2c1bf87e50f4a1e543b5826705aa2274434881b06c60d8216ace8d11161c2436a8d0f0ce60b54411445b9d3a2162083c6d908b6157c3ad842d020e168222dc8050dda212c103885908b60a16746888b10a61c242d48d0f0c1a202a039c06300360ba4002868f09d2116c2808285097e043408a80730e9114062e6865f0cba05cc53344bf800a018c00d84e905d2116c5ac88050d1e003c2298285021a04540398c6b153214dc269884b14aa1b7c02d808d10b228243fa883480e713a45ac800f08a6201434783271a9a197c36f805b011a216474d871900e50a16274806305d2006c5ac800f08a60014451845b100a12fc61c828488b72014376828590b2081c74b8e9b10a2176438c870904fa207a00dc06305d200dc002801b0ea60a144748bd48037018c17480050d1e006c58180e308b61cfc28085730d6a001439f85010aea15cc347873d0e8a1d0e32f86df05f51cfe590833912b9116e36b86d90d2224743a1401b800a1a3c4518af108b6006c69386b59c5e1d2200dc00508b6))) (q (q (ReplayFast.packedGroup 6 0x77436348a38c7634a445146c5989e1b141a04a499a6a0304603850d09aa32da409c693199e204a4c3c271130d26560fe8994942b1d8c35f49518dae30b248fc025049e1afa487c6d9196e1382362c23b0d89219e11e82370cbd1bce2df8de88b9f135c07485dd12ba003a26bc02d005e243a1b0c6f30dd201443ab836112a1107e433886482d720bc12c882f1002041e1588a1480a31bcc08380510a6e05ac3ae8a7e86a318f4711416b90b604ae26b8b14820f18ec37984a50dd2112c65586ff020e09a465a82c50dc604ac1a8838b070e247c6f68e1f083e21642e78571006605ac52482fd053529261348ea101c61a4a48fc44b04d21b8c1af800f01d6370c2b88d690066016c146869282570b1413484a50dd2112c2df857f0b82387c007856d0ae203ac0198693197e0a2c6c341078de61294374863b0dfe32ac08382c9025639e4655863b094a1ba4225858f0ada15c448f8a271566003a513c5c319f5247e225827101d6027c019805b00e21a4c5788209178e29bc53e469399520be22c7c48f0916027c1c380b719f6003a095c6f3094a1ba431d86ff020e0b24655844b1c520d7c09585370d26003c13880eb013e016c02e858f103a20c448f889e8b1f163c42c46938b960f64637869318a1163e381858e8257112c689848f02561f7a3b4c6c70d7a08f412a410790b6041c5ea86f314fe1d7473c41078de61ba431e84a5127a112c711835f14fe1d7442c8703020e14dc2b880a50b1f289c3b440a5801e029455141079bc2003c47d8af10896123c6f0800f01461da4083858f0482333a14dc71d14920a6a0f2c25103c90d7e137835e97ab216c379863d1c462f54374844b094a38a46f68e1f0a6e26d270fc44b0916123c6f0838b1c3d38a63748d7f13260dac4714819858a2062712cb5d1065388e16388189c43080c17b4e1f97f6347e2738d1f09c10d461dc83511a1531a663488529c2b214c4048a5110a9384e39283cd062d382e2f2872506de0c5a6f5c34d0bc93786225848b091e0d4c5fd84e69bab139c07185349b9f1b943ab89fa9b8703ac36e81071b86139a6e4c099141134f669e872e9b870f4465f460d8aea18326d1c5bf04d206546a14d89833a179a6c3c37514f9345e2df8d171b0b17b401b85e69b0330141014d7f8c5e293a6b5c5751acf0ce43a54c4d8672359a0eac1d504e203ac6264d6781d225740168575121e18326b2c4bd137f19044df490f87b201320eac6a703fa07542e5877187b21992395c573024304841eb86a5122a23b43b846f38de6243c3958cab8eba32aa6b1c27115b23014688805a8e57216442588491aa6216c429872b109d357e39786790e751cae38184fd12ce150c5d183330e5533662e58cd8956318ec5584d538de6243c37281710eae349c6b58d529ab300b407484e109ce0fcc57883a70a6a0be408a89411ab20f7400682029ab30f640ff800e9aa71d5c0b88b23169d354625b86350e0135166a288329a971d8c25b842d0e0232d46614d498c6e250a6a3c7090e1e22ca6a2c0510abe29ea487c857121e20ca598c6d514162cc2487c051121e29ee29b822f10b5243e028863b0ae615d43ab86e5121e348c019490f921e29ea25fc4bf18fd34fe2d488509a6b0b243804c07896e301a694c5610aba26be01987630c7610b44d74d258802323432f4a9995322162691c7570d3a1d22682c5bf1c4d2f563ae862f17a929ae31d84bd14d534063ad868f085a1af227fc06b09fe117a3c4c06b08bd1a0e341878886531c4c1944cdd80123372676c587024d1ac62e586b099d71d844cb81db0e41338e3868d2486530984194494181d625024f8c72913e133766c480f085bf09a416f42318c2608c2664c75305d12c960118b24997711b475346b18dba1ac2659c5b11ba92536386894c992700346af4c6b8ade359254dc6e1153530e628b8cea83ab1a9c0ea412b88a204aa32ac25b0ca9306e7288cd2931f1c244c74be9889235fa464c6ef11912f5e2de8d44977f11e46e14a678892341252ac4451ab128ce3758d46905b170c41649a18a2a2efa4cfc2751c911bd60188d488cff16f451944d78e5238c215dc34f192506de33f81b71c39075e2a184da828f00e40f640bb94e21b52045caa9181901460a3805112c21d744d0808b0b7e0a1a045c75d0e461c84474821f11ae29fc1118ae9072e1afc34982251cfe022c4cd84bd038a1be438083b90dae1b6436d80bb017e198c0bb84d91bb9022e3ae87210e4623a410f88d71cfe299c103850f14fe088c57483970d7e1a4c363822505fa146c274808b10662d4c26b86d70cc613645da86db0db21b5c35f86c711ae2f5c37a83b903ae05dc0078d8300b6212415d8827133e20c215dca550e1e0aea5ebc7010762079a26bc6fb0df20b241d881e1038e135c2e68e1e934301443ae8bd700a2299c3ae8147134220cc4cd8bb4934301443ae8a7f00a2051c720896110662d4c4d04bd58e460a1c39086d711d21be411182250d8e0e9453e49a194ce1d744f28bb509d223a412986bf0cf220843988a54828f01445338a8112c21b943a886f9169e0c9c25e8146850f37ac4d0414790961fdc572882080a70cb47024051850e112c374814712c21294247848b07160e1c44c805300a229bc5cac0b70bc9014e2df86e30bce014c0b4800e96cf06544d54b5994de) (ReplayFast.packedGroup 6 0x93c28b84e9016e1a746ce85010c8a06fc19b81ef0e9e092c36b86db0352179458b82fd04121b041d782cd0bba0ec40f38a5f1c0d0ebe2598e07075e00541dc885106fa20ba5aac0b716212cc6012824f165502de45080b6963306f400a81e095130e6436045018c4a001205bc0b714e618c42808b551b2d140605b8a730c6215cc2ba80330d3a002c00485370c8a2a242748d710a02093c58d86c108423a6c5984a898c621a740058009088a2a2461e8ae707ba17bc01184291886067a572cb1900b52a26005864501d62f1c138833705ea2b6c1ee49158d2a189429748a186ee29ca165c0c5192a005416540b794e618c405b88b8905f2a2445043af875e2144333882e8d4b184c42845e98d4a24521bfc6390bd10cee10388b5104220cc5fe8858856f215c42988b510a220cc4108c8510961fdc242838115ca27fc1bf82b717050816375820514360cea5aacaed1ae12d1620983531a3d2c462228dfb16212c5e19b8c6c87d30d4c58b43e587d20f942c54b43915616ac44e4b318b16224a498c38906b5245662680328d6f334c35b46a58d4a0f5c48a8930962311145e646b789be1adc2704b0d83d2399a57cc66104361b02577c1d500652bb60ce85ee951b0cec10249ab84a6065c0f34193832626aa38cc8591d36208438487191a3a2a32575c0e71a3d2a465488c8a950f1a543a74a738c8a39e252fc3af18ce2274417c82f1d062892280c3370a02003a524c2530d8128ae0de8b54942b0e241d9489991320f7468f80211a2918762de86e30c3a2bb44bdc27112f526e60de852e934f09a4475830f043a0be24d0c6e50eae2d12488c6951219032e48880ca8bbb11144d0846f1b760d9c2ee497b934e003a498c4450ae61a941eb8aeb09ce172c6ec4911829e043c08884728fab12c44a741a18342365c007478d8c6a24c2351c26d12211a463518ca488a31b9c3c6417188a20f6468c404d8d8a1b9c02681710eae35aa306c0e9067215d4016802f0c1a135c228826909c22bbc1d38e2082e3013436286e70eae05c46938032890f0b143ea428d8d56003c1c48b04837f0cdc519404d8d8a01340df85c70b92171414680e90282180a146c97b19561b1431181bf0b8a17242e386df0dba01343738bf901d622540188699161a1a4c4c3828d0a5e25f4348428d8912121c02d828d0dfd261e56d8af11a7125ee1e486c4928323a457848958682135a348c23f130d180e016800f04e2135a11ec9c9006506fe02685370d8a1b9c3118cab083208f413789c9006615842b880e9028225740df86791a7a21ac43d889511662da4588423d8d8a1b9c0268623083232ac4768b430d221a346a08ddb01c608f43018a5f001d08f648b823d00651a4636288ed168632ac0268691005a15840748603001e25041a982ff074e2bc41018c2492831b14026869101d2050465586e70c4623b45a186030ac2106457c84e5171a2e2473c46918dce188c20c89170d22003c0198243130d1a4637386230832002c01986910d3208e450a44198832107430246918b0636e45594603827e05046b145d98e06216a26bcd8105f508f635181fd0cca261c7084239847a08e43034243847e090c303404d8d8a01341e4c76312f501363628cab009a1b742e485c517f203ac47d84d709ce0e9c01883c91455135e07585d911f5013636286230dce135c4e4804d005e26e2026c6910d8a1b9c31184d7139209bc655804d064e245c0748941085e2edc6168a87149229cc1708cbf061e10a412a8b310c061b02598cded0dce181c33c817705162f544358895115a22cc44f84fd0b562cc2539c26f00120be40b38ea10042385c5394a49952629240ca8535022a23aa543c009058606345434c2d8c461b9c302860b0cf205942f38b1117ab37b43984bb789ae0134655826f0d8a1b9c311891701d21a4457782f902ce2d7c73c4aef95e229cc56dc02115dd1a4626b86c50d1a1cea26bc6c50c461b9c47684d70d2e2a8c30284e70722376226bccab009a1b143738623122e03a426b8ded064e250450d84e704e2003c1a986050cf22e243988b1089af32ac36286230d221b1437384d7122d28ae29a8203022e333a0f9c1f305f117662ec8a2a92831b145a18d5889af03a426b800f08a6250248bcab312fa245c30349418d8a2d0c27084e715e20fcc1ec8535001e045413886931281013636286231956177456d844b17f226a4576804c95b732ac2ee86c50c461b9c5fc8adb005e00c44dcc69713712b6e65585dd0d8a188c373804d04de27240df80330d1a03a460282f505f6059c56d8021022e29ca56dc325150e0b14053815302852a1e5588a86809b32ac2ee86c50c461b9c56d800f08a22edc57c8353009a139c34c80e30c0e14d411c83f70d812ede26f84e101d22acc1a9800e95f332ac1d386c50c461b9c3058605001e1a6457c8451040603a45a18af105ed2d0e134891096072a4c0124aed84de37c256dc5cf190200ca3f9c389192506fe30381bf02da1fcc0194ab38c162be43024aa3882e104c3024a4989c62b6c53946c59aa61b123acc6e50eb225d250bc4e701d60bb405b86e291471d8c31e8aec8d8b0d845db81dd86c235141b084b70ec618ec21687010d8a07746a58b030aba2d0a362c6c50ac204cc2d141dd86c212dc31d87630df21c0421688a3142e15746618a490c76)) (q (ReplayFast.packedGroup 6 0x80a03ac855109601d41da809d10a616c421888970305068612c8d0e82e31e1c3b38097191103ae2de8dc4816f017463140a980b602a436286ab00c62432054c85700c603ac05486a7016e212c2258471064e06844b0823b0dda00b44198b210d8205c44de808d013e30044f741a18b8a389a054c0eb0342258434e805b016e02a4425847104760c9c42488531066091473c88590d822c6c1308e65109e202427e8e9b033617bc1d481e0834302dc054884b0d3a11c412286ed17ae39e20b8c02d02e2003a075c0b7066e1a74238884a816f02dc02d80a901d625840d088490862214c42c884f10662a7c6818854834303ac054809d029f2164218884f09fa2144419870904c2174a075c0b700b602a4018806303aa0cdc34e80050e9e1b5c36c80eb029e179453783f91ba9053e0188b5909bd03ae0ea8e7881c319b46bc40bb8bce066401240b780b602a423c80630dd628cc0df86ab048a2f5c0578a33048a17144d940af963602da054c06300ea1a74002875314f21a743a9874c80eb2914031c06311e501ce27e8a5313f21fb4504858b0b1a0ff4057406380b615bc03a80730a6e018c0ea8849109608a4218884f106621644298261174e13f4384892101c2174c529838101521202039c06300e61a9c3a984be80eb02742b7884b00c6171435385370fda0df4548406380b61a7403186c50dca348c3ab862314f1018e2b7884b00ea15bc02d80630a6e02ec4248b1b01c2214c5048855070208a42d8884f0d6a13f42c68a5313f202be08e80af0f5d02ee42a805b0a6e1a7403a800500c61d4c44b8849086202ec2d880eb029d060e419845b1041053e413845b107502ee415883f04b6116c38980bb0b4e0a1a075cb730d79018e2b7884b00b614dc42482290fda2824427806309fa31c42c5858d07ca0ff4211811d11a1018e42c833700c627d203ac05b0ade15d42b985370dd601d430d85bd15660df4070884880eb01d444b8e7881c31fb442540c98c32202205bce7116861ad203ac6eb0ae615bc02d850113920a3406480751092081c05b82071092210c4208837103e20f472685ab1a1e289458d82fd120901d634e8251037a01d407081e107421b02070c69d1572092c39e86be8193002c02d833701d609c463f89870d2502de42a88510e2616ac3ed40a993fe026404b88c30f1e1f0c036846107ca0d92051c5c11c15027602d884880f316ac22d40758c5a26e2031c8e909aa242202dc05b0abe1d6c6f7405b815235c405b868f0a2e2e6c3e7806300f2140c322844500ea0274070800f019209b403d805b027a1d3c36b83230cbe3234510409d816e018c32285e880eb02a46b880b70d1e2e6c3e784e900c601e46ce85010a06191422282d501c2003c064814f10ae01d437684990146123a03ac09d0e9e0c9c0998d1b116a01d40d087f7012a212a03ac4b300ea0b2a04ec6d70db622e432f81c7116a323410d809d059a077c38c409d813a299a0a7c68f0dd62c4c2e28a630266346c4d9865f0382323410d86c10742079c16680750441038605b8d9d0a02018c054868f1ae200cc21283d715f102a622280b7119a018c03c868f0d6e00ca031c0791b3a140405b85030d1e1914222802d03aa060c03184e90a2e35c40a78e5d0f9e28340f8824f1642169c36b86df0b7e1364360800f0e9e1084193820501c201ec02d808d015222dc67387ad06ba21641568857006a35f44298851109e326c2ed81790b1628842a2854105fa1c7436586cd1b41038618f822701c2068a102c499147a123c1cc8b6c81c30384259807514ce2b8404682ad0343081c15240e190ae02a402d805d0675018e031844500f2138405b8cd30d1e07540168e3f0a0611142398b3101c208220c1c02d00621bac58985c5122d018e05b81d5005a111403180798aea15cc01980b7040a02dc03c8d9d0a02140c34784450342247c041818308e60e9435e41a1888a01e46988d9d0ade02dc28085030d1e1ce458581a106d2003c136807b08e62cc40708ae48343111458581d50ade11dc6cb81a115ce0a341f44079816e23cc03c82059ae2134c506407980f2367442b40798aea02dc03c8369075605443228205063e0adc20283ad001e17341d84405816e01e43228205063e0ddc1ae8503004a07c469082270b4e17140bc885110a6184c2ed43ab97d2082215bc503049e2c84012800f187205441d64079816e0eac2ba8573006608142b78537016e140c6ce84451bfe01e40128d210b8a16fc23b805d056d0ec618f833b00ba046426e8dd0875b03845d44079816e08142ba844508ee2b9c03c83d904132c8400742058aea15cc57780b681db002c1d840b7914202dc6b882091b3a14045768a72816f082405b8d9d0a02111426f84e11a6220bc537802f006221dc65d8473075a08145468cbb14de00bc1b983771b3a1b6c07682cf080a1fc464840ed94de00c401780ed01c2393c0c689ea81db0094076819704a600244804205888a137c5378031040921de6ce8445041202dc26f882f14de10940ba83730a0209a472b8877197e06445248d8e905f08246ce85010c8a365c5ca8e788bbb109435e4221802a3252104c8a1041202dc6ce8501088a2d546b88a73032617942f785c10442003c1d8869b152d0ec65758032875f2d1427342098c8a2d54274820916362ca2104cb551ae2) (ReplayFast.packedGroup 6 0x166c2d1811102990ebe37486e7096e18d421687631a96354465a86bd08360eea146cd8d08e501b608b85cb00d90a1e08b85cb0bda01b61fc834f1122009201dc7070866317c22e821902020fac3bd8773003a1e643e287e1007601b413b8287051a1b5201dc0030076336a143c45d07d623bc1438766873b0fe42984323895a1e42027c3c9109e013c19185371222216a191c04f0646188c42d87570d2a2cea027c717009e1ca41d7839d080a0fa442844058be214dc2a18bd287d31ca438b83af0e061b9c33383e887fb007c29843e98e5e2c5442a867904d217141d8c73b07572c1c57f800e81cf0f244d083e9109e039c5bb885a81cf039c42c83b10756013c73843ab8896188c37383aa876326841e483e9109e0ec442543e987d2212c25287e687d3121c3248a068763150c42d43ab94c60e4c1d543238dce0f2419182c301ce213c42c84fd0faa2122191c4e913ca216427483b107d20c8c27786230dce2134222847308de0ff403d800f076f171c1db43fd888a09ac6f843238c460c8a1f4c4b107610ede1a689c2876b2164277884c876313a41e483b100b61d5c39082ca876313a44f283ae80c7018c1d784a518b50ebe0318859009e188c37383ad90a20e3c5318e0887571b9c2e28b0b0d46003a031c063090e1fda031c063009a0f2459a80ad156d0e9e3ae894480c7121c1d380e7055a0cec0318832874f2af41cec3c9109d0e6e2a687ec83731eac02d81b880eb01d442a4381864e0bcc19d41b9870206e442e433b96a620ca027c04f032a2e62027c5bd0c46013c19d8deb16b50cee19d804e870306e454a414590b213d442440a996a62cca027c6e70c4616f46a4804f01522ad437c40a98b7a27040ba404f8b7a188c6c48b03015216f4373800f15fe09b437184530702016402787630eba0b2c2958757166a16f43118b990bca0e6c19187e70516051408c4381801e16f422786a2867716f431185e50d32250c373834d19fd02a637381750c4616f44a1860b0d3202a2191c6e70df21d8c427431f8aca166a174cc051a220bd216ac7030e3a0f8c07b8d78825704ac29b8977011a3892166c31711c60bd20f9c26f03e50b2e42f8887112613ac43442b78ac6369a146cc2317910a1e5ff825d0cea09c62dc86d484972a8c1ee4245827e088211dcaa9004908a61c4836b076d089e36f86e106b508862be805b0b0506e6219843110d902ae006818d16ce06e401980ab0716342a104c411083a168a102c6351825075612a823704760bca0d1c5231819039e37389e681c316f456f40a996ce0702031c7f704c202a202dc06301c2157c02d89110d89038607380e100c6157c0a780051a0105ae57d86be829f1bac52e40e78346018c2af80e105d203840b580630abe039c56981d50065039e42a884b0346039c0a7805b0e2e2c6c4248833038f214c13085b11a1d039e03186eb0abe038407341a381c208140e380e102d6068c01941c780c600140e3420580c6157c51841df89462fea0a7c14f10b1071e213869b0d79068e031855f067203a46b5890f0db21434270416b80c6157c070816b12c21a7453c874c82d71bac3558746829f312c03140e18eb6018a03ac5ab10a1018e03a86e500b61b1403180e101cf1a543a340e18eae01d2054c8f9109502760748d1e80eb018c03a809d01ce02740a785e300ea053c070809d02d61bb42258063142e289c1e980a882eb16f430d8604829f027403a86ed0e56053a0b5c69b08e1053e0708e78815302a4031805b001e23ec1d38203073a250466740e78e861e9423840e180ea018c3768907013b03840b585bf00c602a403a844b0dda00cc0738c4d038e306c09c84e11b9a13a40a7809d0fee21644108e9b0d9627520b5c0e10d1e039c054803301c2313441980750dda018c22580a90066038407381c7189a05ac02d813909c2139c1e88535022a03cc04e8853074e05d40aa885910a21c2413085a90daa19cc33889e882eb04e409e86b11a9a197a0b5c0e100ea1a7c3bc414f814230ca073c06308fa038603a80630152112c376803303aa11c43a580e10d66068c4b0814f1636016c42480e718d6251c0ba80a1026e22642708359076e13a400b8e790bde250c0bc8e9b02d5039e02d806300ea02a422586ed006607540a781a310922c6c73c83871a3e039c007857f0bd62162070c07500c602a401980e103ab112c09e8139075e24da0d1c075089602a4031805b1646053c01980e90c1a003468f414f80c601d43768c748243035c0ac82da80eb01d40a781a31096048402d8961109216fc0ea8858824301d4090814f0b7e02a434f861b1a49053e02d81a3024221240a7884a82db05b40e0412180ea018c0ef81210dae1b643a0820507ae39ac332412180ea018c09082059c5e077e03a81df0dae1cfc0d1806300ea02a42e7803283bf018c03a81c78d1e1d3a0d1c07500c611f20b2c165038d05c63bf877b0ede05c404b8bf281c31bac54340af8b921fba03ac05b00ea02bc07088551092214c58d85b1106609843ed40e1909601d4057809d05a2214c427885910aa16c427e87050fb609646338c3501c102be02d80750346212c4248859015e186c2de81d596d2213a0d1c84b00ea215404e86eb00c61a543a7832705a2213c42c84fd0cce319c4fc8851020219b45eb8d790352267c6f24183843a))))) (q (q (q (ReplayFast.packedGroup 6 0x254e6728cf50b75253e08982f68e0b13e43bf458d84c213722bcc763095a1c02063c2c1018d12061c387048857008421583f90b490b4e12c86d5085e20f2082c53909de1c7410c8104823b15dc2bc410588721204082858d0daa132c08e80410ef60b4c6de494b8cde136c63d8bf513e522fe27c8ace8d571d6c54187af0e8d106e20d86bc84e313d401d40a184c609c204fc6ef117e377c24580a1013e1aaa45fc6ef0dba22fc22749478aae337a3a6c7af0e99250e31285dc826f250c09b800892873a3c09b80ee8d0b262c3428c5292830fb423249378c420012495c2b304b231022ebc5d7185124965858e5a923f12b462b4917896a3392488c62f12491e36102878c921f170472d412b89361ba402883510255240629b8b148257253c228812a91e705fc4798bfe8a4718c435e40ed920203b21acc05b0d1e1c840ed852306b21c8a486c6cb07da2d0218dc31b032a037a22dc5670142116a033c50700cd242e28283eb14092426338823111b1047e2a4811f0b1900ee01d8c589203016c72048fb84be019414048f38d961b3c369845891d3171c2e4804891c3037c37148d18e062c9a466cb0916290a6e706829a8197228c06543b7801a0eda197c70f065d180e07286028b77113c2dd46bb889a1aea0eec05b03b91abe22186ae88931a7c50740f1888e2eb206fc44701e1003e06f800e81b3036400740e581ca003a038c071001d015e02b800e80b3016400740f18892003a025c04b001d00d601a800e8017002c07840ef801603ba053c00b014d002600480ee916f051442648a18a9e372244cc8e31325225e31b8bce9123017462c4887909a10cc424405580aa029a15ac7f7056a202243bcb6700ee0a52436cd471612211242fc4310aa9210e27a8a588a070dac50a42b7893e0ada03dc1150a4a145403d821d0a0501ce2a28072820b03f4082858c907f37a46b8483d84b216a41578615143920e6016873e8053009c0148688813f027c5fc482f8282245a415c4451ae211bc2398dd306e61822063c081018d1eae25887aa902736d429747f1896a0b1c624441d883a25fa3dac0511cf109b636f826b04d91d761c98b048df71bec02d875590aa1c2c42d47518e22215237dc6fb10a91cde3a886b68df71c4442646f985f21a4c10146b79b221c8234ec565146d16663b186f9188a1bf225ec5770d3628da254cafd1d35114e39c8848814b1134006800b0dd212941c3848b092204fc052445194062082136c26d1b72270a1cfc54d10950d6610f822306b1014631d805086931d240a0874684e700cc110869d121905be0a0874881db20e442087151105014607686e50eba1c8439180510046148c29383f70d7a09cc42d86e5074e0cec33c875d0e421ba428c8523166a05ba139c75d022e1da4254831c80a303b43ae87210e46045c012831704461b1c216875d0d7e19e4372833b0dd2014459a8d0702df2cdc39b40518dce1b943ae89df00a103b61a4875d0e421c8c08b86fb0df211440128c0d062e088c36386bf15d2166433c84bd09620e7c3aa805b00a2298c34c860b01da05bc37188ed0f6a0b220b7c16f04e503b602d8e4108a603b419d85370e6e216a1a4c75d0e421c8c08b86d70dba1be42288025181a088c36386bf15d216642588ccb073e1d5402d805114c636d434c8bf9069203b2228c75d022e008c291852707ee1da425489fb063910762528629071e114420e86b68fdf18c4549436f80fa254a144c28906de17b23f3c14104411d563908b630e4514b602d87550a5901de03b800e8f5f15a43d747e1883a08823edc5bf16bd1ebe2b5803282e7204c349817311c11eb62df835f12f6264a3d5c63b0dfd18060068009121618042f347a5889e03823bcc26905f11d0e32f84170cc5113e227844d001d1d0603f811708e512a6026852b0eba12a239fc2f905e604e41a044a99092013429583a70952266c274804d0a560e9c39ec84b1042275c3fb44a9909212a44278821109a2e043fb45798af200ca39cc9d50fed12a637484a88e5714f4427410784b2041a393c1ff19c10cbe343832f0e611c662d98b6e86ff1124223800f0dba0ddc1bf471387121c161b483b28d77171c1c983f50ac61ade6ef842307e91ad66ad8dac8d67179c2f2819d06f20092358c0830a4211ca355c41915651a9e1c784948d470fbc32e467581ba139225dc4bb18ad19261c68b1c8c8b17145f5460d84c220da2f5c083004917a642985e38c2e20222e7c75b0aca1d322c1c94b16b9122625c8015091115fe54587268afb18944db40ab870e02aa2bac70f0e2a15ce42d856f80b621322afc6db0df9151639782350e650d66330865f0d860d6421383da8a831e943a4841d0e95119e29284671309140e13483131b322a821f2c3e508b9140630b8a5083471d544ad81a30e451376388892a897f05fc5bd86d4891b2e7c3d7858c891310b431f83ba819718ec6b286e70195121e011876888e312dc238447d840a1f5a238c63b1815079e21d85b70da9039e16180e682cb11d41fc8a74819712d400a89bf13360b1c36c80cb005e00b466186bb1a1205940f3445b893e0e3c24640ab894e005416080a1013e02ac00744238dde122409f8ab280cf019c22f44118dce16f44e08b5a880b005c1de423384662e3c0508db487d31b4c15f827e8793330c0178b2d029b) (q (ReplayFast.packedGroup 6 0x17440818147194600f400d84bb03d222c2108c70904b607a636a832d0c9a16820a3c30314da0acc25d825b175e006c19688b0807b096c18182830e121c740818a6d08ae00f40a38211175e0b6c09284c501ae1e9c3cb82b0828f00f422b810307da1dcc3cc82b080bf096c18182830e121c740818a6d00be115c01e82b10e120c0c38e83ed0036096c3c987990f461dcc3398211175e227c16d8331098a035a02fc25b06060a0c384871d02060fb453684bb0daa051c15f805f183e226a0a3c25b1ce2190c181828314da12ec13a81470686226a0b0cc5f00dd051e38483030e3a040c1f6825b0ce62ffc3b987830f521e643dc814703da13d438488f706061c7412d845700ca1b5406b81250b42263c4d78160810b1c24181871d09f20fb412d8655010904c610685a0810b175436a401b82621c24181871d07da12fc3ad805b04b6213436a85a7050a0b6442a865f03d2021400d82d6810b096c1818709097e1d6c09884bb050a1c741f6805b109a1b5416c88550f661c5c45b84e90ad215ac04282bb01be20ba16cc7090b7219bc3c842858d1e1a5442a8c6110a504c638483030e3a13a425f875b00b61c5c12d88b7109a10e4262884b05b2159424b8949064e0c7c2cf85cf084e04c4142487d8b7e237a25fc4bf00b612ec38483030e2e096c38e84e9059621fc597888910fa0acc491817917322204630842f176521f6384805b111221f456884bb06061c7459784bf10fe1c5c1658883123e0acc2df870906061c741f6825b124609fc45e8217007a0de41b8877b01821e8c586491f897e016c38483030e3a222443e8ad109762cbc1f6825b0daa0acc2ef8ca29113016c25d870906061c7459784bf10fe1c5c16582b306061c2438e84f907da096c49182170efe195436a85a713351e465b8864d0f2119562628b7b02b2195225fc05b0e120c0c38b84bf10fa0ed438e482f933e2aea3d9c6610cba07a436b8a2305ad1e4606782da897f016c25d87090606096c38e867307da2cbc27c877f0566289465084be897712ec6ce84508bab085c6d985d488a31e4422883030f66222462f886a8f671e4438b875913451e4602d84bb88a2216a20cc419105d114625d87b3095a1d8c22888510c5e1c04156892302f224ea228c7b30976247c42987090606096c2d486d508a2261c40444518ec612b413a863d11462dd4228884b04fe10e402e8791109924ee256862f127624423d9c84f09761c24181871704b62b4438e83ed09d226cc2e889b702f2085c53e87db0f061ecc09381c903120ed40ac8bb91ba526de4d98303097629b4156847c93671c24181871d07da2b4412d8e710c8626cc651832d175d26ce18182d1126a2134738870906061c7427484bb04b611144d98bbd050526ce38483030e3a13a425d84450ce6190c1f68ad104b605fc3c187b903da033458784e0935f009c06b42b1856201ba25dc9af0e521c5c13a82d115322124362830304b61d8c5a384bb055a274c3fb49af8e2e22dc51449a3859628a2416c5c51059266e1bb88bc930f0abc4e245d58baa2f7a1a3c3471741261627c871c92ff35c41b38c0517f625da4bdc35d19f925d63708cd7089d1a9e37786a692971f7c6ee48fd91ee1b2c27f46758c3e0012133c5af04ce1b5207ec8ed022e044c33a83d91bb902d607e81010169233e00c8474917700342e680c0916b19b44a54825844a044c01247f391da37642728db10bf51b1e5ee872e8b47355c026886c86eb16fc1ba459b991a00c415d43758bce17943e0837506d60302223c35d146910ae22e8848883716fc20089a30bca0aec1ba836b0062323406043c98fe6372a1d8c44708e611bc03f8824875f0064239437b82720022104c2690761030632f8663082e0f6a05fc63b0ec610b4243837b096e18ec3b18701085a02fc603859b0182052459689ae817f02fc25b863b0ec610b40288c570d8a14cc00f8768817f0dec25b863b0ec61c0421689750db2082423a80bf182108263b189750db21b5c31d8b75123e0dec25b8701085a1d641b48373075e11c405f80c1064636ac2d18209006200b42c242098d7a08241ed86c70d5a086c33143af883630221bdc42d0ec618ec25b801708e20ef41a6842b075e0dec48f8b7507910ebe3b1863b096e24441d78d34837f00c40168221037d181621c884a872b396c14a41a78dba113c3028607072a069a250c5c70b92396a226c4a1089a1ba456e84910ace233a416c68d0cbd1bfe03b8ddc8bf717ec34984e109ca105401945fb81d223f22efc309042e300a2b9c27b05d10c962b9885714fa1b5c2b988570b82170c36e847500321144025846f160220842df86df02f2177c37f82c90332149442c832512461be441945738dba17ec41088b504b215cc308837708ea017441685ee8ae717ec4108259116a16f442985c30b821b7436b85a706ee11d4580805d003215cc0d98809187e20b60bc82808bf7243c4164573904209643fb84510ae62774425457392a60df42fd429792f60a5a2a7c5390a8615ca0a3c06f0002051a2a5c54b0a9e1e2a416c6dd17811fd62e088ba86370c6c18cc525063220b218dc31b12fe1fd4487c5c3121d0c6e18d847712ff0de42c4482d8a4a0674416829912f71b7c45d8dca905b14940ce846d0bda20b448746b989de1ae24b0c5c90dc5256e3d78d670065) (ReplayFast.packedGroup 6 0x7ca2fac377057e28ea2f5c5270a4a14540fa88ba86df1b7423940c7802a0b041b780c68bab13a450245cf92a21d322d0c1a90cf22f5a113c22711c5108e018802d044102fe36986cd017d030e0a48d2d018510365c78a2d1266189434b8422803b00743e243c786ee0ee41de840d19a222e21b3c367078d167e612858085b318e416c8baa8b23037c23b446788ce037a2bcc5770d5d0ff601183fc8ac716fc35944f184d6258226bc2c11b81132e6968ddc85c70b8c636424980be08840198249169d12de04082c11ade34c2238c5c712610f3629383730b21072637081c886cf1e6c461429781020b040cd829686c7017c256891085ff066449c41d986ee0fdc0ec893883032f9c3604141833630fa07ec083121e36a401240f1827e272a05ec5c10b86386204ec18106122892010ccbf0d2500160108445000a145470982fe800b0014010844507b2172c41f82fe800b001473c4037817a02e423a402181d200dc4e785151a76016c471802103ee20e417e84e910b6273442c40378042238c2228141027e0d9c07e82fe80431114471802f013a05041b382ff07ba008407486031ba611dc2378037000a03a44b18e78806f12cc67a400581d2111401b800501e2238c2388c0505f61b5c6b88d3b05fe04fc07e860302ce361207ec0e905ea30141e8895d01fa0092078c0f111ae08ac0fb8d7081e30dc42e0800d006e0014074802d09ae09a42f2893714ad00de074802d088a03c451380371ae234ec17f814106c611dc23883cd07b200941018113184911c651388990c050d8e22283711132374a01bc0f101d2111401b837111c6226450d8c04806f11140788a2701d200dc60286df04d2179431b8a56806f11140a0862f06c500160a0844508e200dc1b1800508e228d401bc0e9028234ec09e8445006e0dc447181931bb911c60748141139e1114236867506c700bc2f28a4f0b820272163c2b304f90816337866d0ef5032e26884cd16f613c43bf40bf86c6120a02fc05110b202fc42782c7017e1b9402880f11aae1ba459a885b0dce213442983b50872017c424847103b9017e3738853096e1ba436c84b500be208410280cb10a220f4404405f896e12d402880bf01e21b6c36c805e896f02fc16380f10fee02544268c73109d017e60a808100be32e2238c8ef174609644908b570b6a1dbc54785450f1511461e7865c86472afc43242d588a220ca0eec4cb099208bc16a40bf83ba212402886e9109603c40ee88b7017e20844eb856b0fed02fe25b87630c7602fc161870083bb08140ee80bf0c7a0b0c2bc41dd8dce214c1638d3f00a21b940788d5703ba333441042c78dd2212a0eec0f110990426473873e81e31ba437381dd0b3e287c2b182c71ba612b419188dd0f6a042436c80f10d6a064c02542c78b3e1b9c23888a3058d11c62b586e90dce077450f85630db23a04604801708e1167e02886e90dca168442d8859109e212c2d2822f1066167c33c8a688b431ba437381dd040a39c42d045a5909e153c42545a180a21bec37486e70dca216c6f98e4b0e5d167e37486e703ba1b6c36c86d70bf235044898ddb01c617ec08986d9177515ae45180be8ac7142c0ee452394ca0fcc45d45099ab617ac6ae44bf9ab62f62190c63f07650b762e385c91a6508ce01080c0841f0c8432e4137826e1242021c4a704660e3c3db8bf71bbd00fe1308af7045e0cb45ae8c2f188210245a4802b008600fc3dc86d512320b741078964891b1514529848c82470b5c16e80f7024501ce38180728263372c37084b3010204c222bc5630ace00ca20dcdcb10ed0fb6300860a813f18b41c784a7013d0e7651b87491c4e04721bfc42d0a450d0e24c8bc086070ddc487847485b324e40cc8524858f1d8c362850b064612b42168c07021e169215fc6dd0b861704467429f868a1f0c3cd83c70cce0d9204bca09012e217c3998545053e2f6a06dc1ff03ee039406d83cf0049039e07382c71341039e3fb862b0b8a1a7c3738607057e06a44258ac101ce208215fc5c50d3e1f4a15ec50516810aa604a82a705521b4c09689fe85631bac10b42858e661cd436685f4850736d46218032842f1d6c3558a830d36256a108c37f176107a631c819b05261b7c4d88dca839b003c012418983120726678818d01bd06260408cf1032e36aa0b0c36908dd0566200841b1a2e35520a3c21f03b504c61b48474824b0f2c33041218b7e362207dc5c5184d035e0fb82f8810b12ac36c897280bf11d43a0839c808b383c239401b8036216c01ec03d01ae1c24181871d04ea33b4402812700be03ea01ec709060612ec38e81c9007a267c0e6403d8e120c0c38e83ed007a085c12d87730baa1ea436a81250662021402280010241049638483030e3a00f42d0898f02b2131402240d78976215a022c03d042e1c24181871d07da1e0c3dc877f0f621dcc3d4825b0312199c0f6804501ae009c092813081f70734384825b007a0c0c38e83ed0baa1b5410b858704fe115c042850880bf00f410b870906061c741f6825b01f60cb415e898f04fe0734651821108ae017a042c03d042e1c24181871d07da0214382405f898a142201ec25b06060a0c53687090e3a0fb4081805f0ba200f40a3877319461ea43cc81e9057e1b5432682d705b6049401c816101ad07a638483030e3a0fb412d828300be))) (q (q (ReplayFast.packedGroup 6 0x117201fcc0f04be1292000c96d04c200fc0008b488bbb243c2f08eb685131b7c1448dca8b771b3c61544c3810238f21c0c6eb148a0e0426145a38e4a167e4c681f70a4916662cc8748866f1a3c3a98905066e1d2418b85998dae246c32e45918d061cba2bec7c1173115ce2df8a3a8a9f0ccc66a45058b96197206dc0db0cb913ce29485f8827728644ae813b0216002216bc9fd05ad130e3a98954829b10b424f814c897b32fc1bc85ed032a0a442c84405892e1ad20b0c0df02c2101217fc63905fd12ee216875b0af912de06f816107d9129621e86d481831f1c060409396ba024c04788c6839b096461740db83fa07dc06d803307961bd40e6448381be255c1f642a58b521a1448440c78966031c25b41d98336076449f41cb82020c3204cc099054a04b4504415b8e06155448588d8816709643818c2f0daa177c47b82a7054a02cc3fd890b09062fd450440b384b201a4083845f0166072c0ad448d84de350a223c27b104a0be2208c537166a35c4588440f9b6a2f5a202c0df08de11cc1b98e7687db037c72f41e1802a078458c81bb00660064061422b800a08ac4718dd905f6305c3a243ad8a2a0eb447187f2878f047c24643c18e2213bc325810487731bac5eb4303802e017c31a87d709620ddc1e383b90592110c1c383031b990eb628a822a875303ec73843a18e06294c2c5871d11a20f9c6bc439b896617d21c0c61b08310dd62078cc8866f0ce419b80330d360e04483841506ea19821c0c6d70cbe0dd61708722823b1bb425e8a83006604746b34363871e24521a8c43309b9056e283850508c20a0413f85d702b60c2462a877e83b302f46e3419f83b2067c49c42d384b22fca108c63106ee12ac2168211077a066400b42118c620ddc255842d1ab6084420241a5878213cc264412b9abe26d2052c0a511c6017c44b835f06c6296c6fa833f0066360c12881fd06ea190402f81a503c21b041d083a90b7611d2022c24904ea013402f8717109e21242588d9d0c76216c1a8884b08860b4c6b280a502560e0427483b5008a2e5c23984c306be16ec63783991b490b4e13a804d109212c431d83511096214c192885108863674404861505a50e0613a804d109212c431d832508861c5c02f8d9d0f56216c38182c9014a04ac4718e7106be0d8c6fa833f006607f438e82fd06eb378c349859f1d1e123a1b1c4430ae611cc23a897f07f214c408688fe864b0ddc19288b8808b110c27483b5008a2e5a1a8c249009a21242588d9d10a6216c427854f097620cc02f87030c760d4440481f91abe037c3d682d30c2a21421a8c04d1092153c381898b0a8a07e45658787112e2144568867106a10b4e124885310b6049c419870310120134424836305a6017c31787ac86c7385442d42498eb2216c4298247095a1c0c124880906c60b4e42885a905a509ce0ff8a1915b622ea124c247095a017c6414247809a2122057c5c90b8e386405741c583fa25620e1c65f1a561b0a0b7c05f0b310136026816d80be3072073c1c3038a091c39d404d82da01343ab8dcf0c7629fc073826904920dd456c8cbf061e10a43b440e7809a1d5c53f80e700b62134219883307022674347875700be15040b782728703215440b89e286eb1d5c124863b04e61f842ee416d82da2a04026416d82da29ac02640e786ea188c073804c86eb013402d884d109e10cc27e844708b9039e0738e7086a319cc3bd4063807203d406a404d909e216c22a804d0d8a213429e822f1066018c02684550d8a213421987170b460d4402f885110a6327c4108361858a2ac21a8c455009a1b14426884f10b6317c17e87170b46018c73883510a7a18b441087331abe09a4193838105ea07dc0438c8680c7213c031804d0c76216c22a86c5109a14f438b85a306ea0d84410839b18421cbc4da86791afe16fc090865f165607f412a439b88aa216c362884d0a7a017c3e5805f18421ccc4da8d5f04d20c9c6bf87db13260dac145805905e90dd631d885b08aa1b14426853d0e2e168c02f8a8506e90d464278063009a18ec42d84550d8a213429e87170b460d441cd881906eb0dd44da439b8e2e0d4457980630592213c026885b08aa1b14426853d0b46017c58a853d04d226d46af844f13250d46427804d06a2216c22a86c5109a14f421987170b4613f41cd827503b90e6e427804d08aa1b1442684a510410d4631d84550d8a213438b85a310320b5642988510866327c410404d8c52018c427804d0b7a0b545b4884a85ab16f4314805f071e2df41f68410809b18a402f83ad0c52169442d845500be212c466804d109a0e6c1be8a631ce1018e16a806300be359431642d5909e115416a804d109a018c1a884a5886613f439c42d580c6115416a406388aa1294362806310411296410884f109a017c6b28641127a1294229c7f7145e212a1b0c84f08aa13f43168361109a10cc229462d84ea05b642784fd0e79039e02f80e702d9181e0878152883b014442c43ff81ca0bd210ac3ff0f0e08521b0c63508960d842de841c847f0f6c330416d8b8a1a7c303865f047e05b2307c05f144d0e4600683910dd6183a315c5c1069e1792135c26b19ad187602f861c80d70dc45c5406580ca01ac46a4603878e39c2300c40b1491092602f874b0e8e0ce434d82488bf706dc60745f98a4e149428a831719ba) (ReplayFast.packedGroup 6 0x1faa022c75b0b9e085a01ec05b0bb2216201bc30f03de1de200fc0cf015d00160288859009a21246ce885b00a2216400f8005106600f4410401f80be0d8401b801f0c6a017c16187d503d2066c045807e806f007c0228051060601fa00fc7b5003e011405c805f0faa013c6ce8036809f12c402f80b9000a110c06580511b3a216c436804f19b22c2c1f689251ae211d44b4863b000a20cc58a8af70a6e19e45448d9e809f0014436885b009e055c42640cb9b962a6c1c380f1124d00de42d800506760ad401b40b9858a017c55840af819613b4266406b8dbe02ba027c16d109d0116028804e806f00144198261193a2d745c9884a800b001401b804508390016410805110b201344248037000a01ac02f863b09621eac65a8602814b059c0c1406b800a1ed4035801e80ff091c42c406b80fe1704035407f8886017c513807f088601241a1407f80fe238c24d8443006e00144bb8ddd1cb62e1400c878d08fa0ddc31a80510b2e029441582ff060502965d883fd033e14c203fc44300fe012c1a1407f8886183a027c04f10b101565b58e70806f014442c80051ce22dac00fc247083900160288859009a0014424400f909213ac4274005824a19e40078005088a213400f873710b61c34363401f803e029400280df12ba1114066884d085e003c42c8a650b4a1c1c1df84d0803f029400280df12ba111450c810b001204bc164813b095a1d7c2ce8273197e0fbc5324005824a017c1af801f000a03946c14005803e029402f8b070b960bc4331834f000a32640bd4005803e017c58382f10b96198c1a783cf077e0d7c0028269019a00dc2f0884d001e13a4298873710b62cd438684cc806f007c02f8b0705e2172c331834f04d212b423a805d006e339200fc05f014a049409c8b07003e0154110836d0172009202ac05f014a049409c801f160e09a4007805d19ca12d401b80550b4a1a3c33c8d3d10b5001600288d680ab1adc1d8871f154e149201bc05f160e10741348257104209243f8861d101221441578a46803f017c052812502722c1c13485cb06be003c00f811500fe043c1158055006e11ac0b78134806f12c4580401f80be02940928139003e0d3c32c8c9908ed007e258805f06be029409281390b96198c002801f001e11cc6ad8111006e04d6347857b0286360a01bc84d001e0494046868f10b631e4425400f824a029402f844306be00dc09a800f027104d6221849b06d22c0201bc05f08860d7c09280a5006e00940b28135026e04e6471865714ed04de02f8037004a2c1c1b683cf070e089a09ac04b160e172c1e78134806f017c221835f093602940fb803708de29d40b980b98dbe238c1a78de8806f017c0528443093604dc18a81f7004602e460286df11c637a446b806d06a614c4248848b089a00dc2ca86fc8173017c0528443093604dc18a830f03ee008c1af82e7027202e209bc1f705e60bdc36f88e31bd2235c1a98136824b1cec06f812503ee058436f88e30412126c32e88c1079e2c040124209824a058417882e511c609a436f805f014a1cec00281fd03ee037c32e88c1079e0d4c1ea802500662c0425684b500aa168c104857b0286044408784768413216402f88f50dee2c1412041618e7604940fb820909620582104c0a504120bd417e805f0e760494002884d03ee13a42928c5d10b10826092805f0e76037c58381f7001e012c012820907f2088625884748413017c39d88e1160e012c119400583fa07dc00283831ae200cc20a8c1711520bc466c4125814a1cec02f812502721b7c3b888e282732c1c6ec82fa824b029439d805f024a04e40b9cb0700960bea09cc139024a029439d80df0dbe09a44718665069e11bc25a8ce504f6253a09cc125014a05cc39d898d0cbe32fc18b86df0b96012c1744125827204940b9c3f30cc1049605281391932049209cc73b01be2eea092c65f014a009459286df15aa08cc05cc2090a61029602f80a505da0bbc09c8b070172376402588e1044208cc09287370a4e37d411f4125814a0bbc05c805f05da2c1c02588e102720884119800f1bb205cc6fa8759024a14c2119c4b106dd05ce05282ef00be0bb458380b901be37640258139044219841ed82bb07e611da05cc05f014a0bb458382ef06be1734222823306f502960528173017207fc39388bb00a22b6a164c1ff0a4502e60b980a500be037c1648b070b960bac1cb849b067e0884332834f06a60f546588b0108ea367c24889531c5e16042ca80b90abd0e5e02f82c9160e0bac2e5866300be0b2458382eb0b96029442683d51c5e216c32f8679192e212a164c05100be037c53b85c502e62164120c04510410826256856b02dd059624d816482e70e9c42c805f04d22c1c0b986dd01be110c3938cbf041208840178a6507e20fbc0278397096218ec1d9417380be09a4583835f163e28fc4928ddd027a05cc110866103ee0b84643422191b6313a0b9c65b0ef232fc1f983f108ed029602d8005068202941208779197e0f4452a40a580be11141af800500b637d41a08c4f02e6273c27283d914ee0ebc2e280a5095a05ba052c05f088a0d7c1d6800500b6088424d80a482e7016c42d805f088a0d7c1d688590e0613a43e78a0b02e5029605282c90f550ebe06f84b5075d12362e6848c8bc311bc48b84768bbf14940b044a59796)) (q (ReplayFast.packedGroup 6 0x251c65e8ba512590d4e15d82c0801b00342e38393089e0d6a127c2290466009210dc21b049e1cfa180c3330f0d04361a9830081eb14dc160401d88661c442648be507860d9407a801c809f2f0c1b88dcb088612745e18cc507f20b9470b810d032a013a11cc2950532066c03f41c181d616f4375861b1732045c34a85e5032a07040ba823915110cde2de861b076e1792121c8e3006608f4121833684a318842de8699037a094429786c107321792139c1cd06be14dc26d40a384e6028c15d435f8c6626b41af80e30576170431585e501760fe4161435f8c660b04067829b04ae18ac1ee88070c0200921acc1b311150d3e0da85fc868718cc0cd893f0bba17ba19fc2950526021c0f5433785760bea070c1cd01c10c963fa8e5a843f14f41d041eb8ef21a4c0524037839a1bbc4c4826909e21b8c14d82570b8e009415d8161006e23a40b186a68087189402141638492087c01940af8b5607ac0bf81b502c5007e05784c7098a007a057c2db0c9e07ac057431d85863a241624305971a29bc75282c0860712cc4b842bf8b9238aa108c4230581007e32984c903d610fc00f41e1873608445f74039857e1792003c5b90b6e27e4502816f17ca00e4003418b887219b41e040c392fa103a035c5bd00d50066244838d002a10b4389825303c2062c3608019018636d217fc1bd10250bc60138e7085df052c119859c85db15d45a842eb8746212a06dc6cf01b502fe36880be80e7150c03942e98da2175a065c4990195014639d805082df1c440b7416d8d5205b2136c6db04d90b9e260858485cb130429842e1898214ca005c4c100150026260800881df130407742cf89820f7a165c4c107b50b26260857a858b139442642c389be2132160c4e110990aee6ec884c856b38d442642b389a62132157c3d310990aae289884c853f145c426429b8a36213213bc4d91099037606e884c84e7135442640e381c62132074c0e9109909be28a884c84af146442642498ae22132123c561109909062ae884c847f156c42642338a222132115c50f109908a6286884c844f142c426422187ae213210fc56d109908261ec884c83df0f4442641e991da21320e6c44b1099070e222884c83731c5c01e8ad0834f1c5c01e871c81b71b4406d41058e0e04120d2c4a70b1d067e15981cc83071264192417b8e2e0a6a0b9c0ed1369032e09880ca8087027c02141718e0e1ae2027c44f009d02ee31980ba82df10cc0d2416d80620e420b3c3eb053d05961fb848682c3008c4d34151893212020a7c697128504fe36c81a68277187c28141398d2e192209bc61f045104d62e28690825f110c1a141258582076208bc6950771043e2938bf0821709bc27940f1804e216a02dcd7b00b50396271884c819f139c426404f8fbe013a002c0051c9103360028de6817300146c7407f800a0b3a02fc0050ec9016e00288ae808b00143784027800a01140138856808b24143a98721008a0cdc347805b022e0c74111821f06ea197c2e589c70cc101163a983370d1e265c3918721181a16641f98d4e804f01fc02d8643007a03344288859076a02e40138853000a184c2d4805b109a1ca44cf82590e3a0c2c18486710ef61dfc36a87e316f606d45558983080e2b3434540278d1e009c2e28d41019e02e413a80450e76037c375840d0c922c740df8e2f00660e243a780e5027e017c4718d111bb9033e05c805b019a0ed4022885900fe214401e884d110e2124078885301f6169406740f18b521b5438e82771085033e066805b110e0ed401e80cf109902e6066804500fe2144013868f0171033e22483bf099102e602d884d007a0b4442c83b501721bb433886730e3a0c340808a530a6e31643a788490af238ba05cc5a514a602e438e40cd808a213a05cc6711af1009e03f8045004e214c02d884f076a20cc42c884d095224d442c83050b8a1bac02d8045109e0ed403f8851007a1a3c42686710892197c1df8261019a10bc36788f109e202e46e5875d072636dc31388150381033613384cf0daa16b4067402790a216a4419803d00b6213439482610daa00f442885a91066098405c8479109e0ed442c8643087e110413086130e3a0c1c18286710ef61db43c287e30ece06d45558983080e1a2c5c18027159a0aac15c809a81732d5c425404580fe1a3c02d884d0eb61a74066803d017201144aa88531066214442582610b522d5a066c75b06b102e605c875b0d1e033442940db8b5a16bc0b840cd8b8a053c68687ae817302e471788330d1e1d6c34e884b00fe1d6c1ac805b109a10e401e8261167e2142060c0051802215a05cc4270ad21d6c34787470dae00c435e863f038501fe03f875b0d1e0dfa03fc0b9066e00f403f85bf0d1e19741df805b109a1ca42b981b90596169426440b98b7e1a3c32e887d00b618c42f3859b149d01fe2df868f0cba21f403f868f0b7e1bb41ce87530cba21f402d80b90e9e341406683390e760bbc17082eb006605442278cf907aa104c1e584950a5603046b08118819b1bb434780b90e9e34142df887d191a203a05cc68f0b7e197402d8577057618c4527408b89de213a03fc63100b601fc1f7840b0c560f6a03fc4a70d8208dc10d8255002a0eec1de838b057501c6002885680bf238c1ff405181b6197a01ec03d109a1c1c42c404f80e23772026c68b0eea) (ReplayFast.packedGroup 6 0x41c5c382a6811b208429b872d011a276a0a3c1cd006e20cc0988aa5013e0302098cb5d011b0234353412980a61692093c25706c9044e1f5845c821f014c427410d8cd219ac5c889e8819b097c60c82790bb501e60c28711086616ac69b825d04be19ac2ed8c19086613dc3c440538006014c675810d019a01e4087886b114e20c444f843304b216a465688470e2a1b5203ccceb0ec232b42df87230e4201e4545812903b5043e08680cd0e1a33ac00182d510910436029868d0b8a197c03cc7610e42051c391405390b6044c656833b021e216c3778053024e33ac1038e910b420a8a029c053000633ac10380050be203b46208c2f1b1621244288833104210cc03c40538dde1d84675822b039a08fc02982c10afe04341fa81df092904a611287430cc60a1c165407b840e0014748896d109201ec425412799d60012089ccad06763812087c85b195a2f8418280cc81bf37e416040d181d2091c16040cd8456257a065c1cd1191025e2188096816f091c01940af856a0b0204cc5571b9101ee04c8acd13a1014e11f822b039a0b0a020c0031091007e0ce80b6801707a41a940038006002c4fa89050a4a08945f7400b991e216c00f88330aea213c0ab801f1066323c42d800b10420014093825b000609bc3198b6b0e4a0bf413e81790802014a00fcc8f109e216c0058003003e214c51d839b17de1b7c2df804110aa075c4254041825e043c16c87c1088d007e5b5800380e22144001802700f6214c0058c8f000a000c4108041040e184c6ba88330aea16a436a856f0e32213c42a80af036e1d4c39182fd019614ec33e8669003d032e22080d1065101ee03d80030dd61d4c4aa869513020d244be836280f7000c647804100df1bac3a98955148a15043f340419b26000e42d8003191e01040e1870d110a2c52020c003191e01043958c308083010424c800b000a000c137847300ba01bc366870f103e1c9417e827e80df01bc001890080df01041378b9706d21264239800300f6043c160804b0c1217340fa812d0cbd01060018be1191e000c065403f84120ee2001c85b007e323c44282d103861c3406f8155085e36342aa85450e661cbc4a38ac51672230c3c580030ed61f2402083850be61b5201fc85b00de0c6c29e803f021e0c5c24c870d0016253439783270cf203342cf81310225033608789b5081a24cc65785c717f60b3201fc06f191e00fc427400380060d2c59e403f991e002c1e3870d02a208d439682d1104221444258439158a04a45ff855500561fa40668643007e1a22066c70d03f22154386843906be000c066403f8b5200fa066c3c3167901be005826f063204c40378499172e0334239406f991e0c6418a81530eaa002c00284550a8a1cbc0fc885510a216ac340884b04b22a3c36a81e711861e2c21e878f0f921dac1c28c8502fe1214037810104f90c6613783190e490c6e647884e86330b2418b431584de002c3928315062e0dcc20842bf8dde0fd42478393057e1f7a182c39f16290c0e2e58450859307bc162827b876603a46c141538016208203ac25900ea1b52098c3031b2904b633c8e9082271c340898473051a037c2a68d5e82271c94089831519ea177a066c27b0215002e6df800a814f0b242b7400b8016303418980cd191e043c1e680a703dd03360058313181a03b4675810f10b6032e2d28b1480f7070c0a98472801736fc098807b0e4a0c64292812d019a1b6c6e580cb1b7e002a096c07b0e4a17ac28f826f1cb6172c09682c90dda032c67c412d80f61c9418c826f0a3e04b41e942cf8c26214a0b9c1730add01ee6df807a8593114c4274173859e105420b89a480f701ec098c1310fb2130c674831b0fba1c94137817307a2213a0b9c32715420cea03dc07b06361c94292846702e6126423a83691b9603320b9c72500f61f6413783cb014d054664b872f0a7a21ba085c2c5171a0b0203dc7d905921c94137807b10b605cc250840c80f711b41378083021e009424c844304d2042c03d82e30172396c31f838702a21094167803306b62b6436b8a3882e705cc42742c98fb21c9413782c9014f0cec05342c98fb21c94137846908da119c29384e904d2042c03d8e5b017218fc16480450dc60d541908421109e0dc42c542c98e260ee421282ce82a7070c18e830508dd029e1e3885a8017147c13782c90a4a14a41ea8153063204b4053833d0016050a1eac5cb1b06197432f83d51cf90f5e19c80ee87a7213c19d83d1929a216a066c299032203321e5c3190a4e149408583ca819b033414c43cb84d223ac066c19701990dc629c853d10f505ce29e8172855f0abc1b843c7929a31dc43743c1890600921dfcb07124a0a62096c5eb125e1c7c29282690fa202e403d80cc825304b409443bb8a7e230a1dcc36908e10ede11082c2872b1b7c2e685cb07290ed60f7866287670ebc39d82ba8763231c3c58d2f0f3e026a1d7c2090a090eb62e48a40874f1b7c2e582bb05f1063e0c781bb09190e8e6e88a65006607a412382c286f708843798a6506f50e2e2e286a107150e661cc865c873b19746a0839983de00921cbc85f151e230a06ec0dd05810e464d681e88717088432e43838b7a26a21bfc02501c60b021bdc24f03d20dd6110837184820b0a1b7c53d09de0f1a1b2c1ef05850d8607182c486bf10e43868c970a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x16e001803d04b2227402d881b1d061b5447d8c2316961ddc00881d1035e0e5a03cc08f000a026c05d8e71000622cc455809f00f101ee11f81cd091d01e601e8003113a128c02d881b00f601e4422823f039a0afa05dce710006023c43c8b43007a0682021c45b0c4a010c6da813e8137026c01380bf0ade0ac40138821086639c4001803d16862d44422409b813602ec07d80bf80062ab205dc09b01f602ec04d8e71007a000c5a182590daa10bc219823f119102ee04d80fb011d029611f80ca812f025c3bd409b9092000c410800501362274052889e8137026c078803d1042001405988f70ce602ec0348259020e212c2dd8d0e817700f43fd890b0132036c0d040b38006216204dc08f1ce2026a052c7fd10e210c404a80b2812f01a46428b7f08c20ba404b409b800600f45a18e531421025e01e86d500ce097412f8c18811f000c414403d800600f2046c09518f101ee2d588f3021a380203ac88d09ba223a037c78b16f61562030c2610e1e16a419786d518ca10d41d84047839a058c1db82c101d200ca01fc1c3007d010636d88e30712276200fc2610866034c0478061008d00362198ad68007007c00688210ade000c02080271092214c42a825906a10106020801f0b7a0e02032c79d1186026c169405981aa1342020c01f004e010202bc0650b760a02020c01f0ade1d4400f856f00820034410843300e9014e29d83ba801f09a403f833e801b007c0138059001a007c2b7804110aa10cc419858d10a5003602b8041001e014c03d801f0dda15bc219845d06ba284c3d28dcb001a05cc1f982890e49015e02b804100b203b442a8833038e212a02cc01f0626241202bc01f0082014c0d1805900de007c2b7805700ba2d8202cc01f0346213a02bc5bd03460c4c13481bf19de318c13581eb014a016402b8aa080f716f400f8003062609a44a28cef13121e944ba811514260fe429640638b62023202bc16d1c5d003e675801f0ade000c007405380a6009c00f405390a2007c3a9894510aa007c2b787110b56010421989e1106500de275853d08661c3408f8ce300c61174264854517da0d141b3401f90b601ec02b801f0c86014c001870d1092213c0078821086614f44778259045e047c36a803719c616d42d98b4c80f7216c02b8053000601ec424884f001e20cc219831304d230ea03dc0570e1a014c5a9872b0e65015e00f805700f602fc2df805310662ed431989ad080217940f487ef03320dac05d82b514f6025a05fc63102b1015e02b807080f7007c05f801f04f60c5c39381e9021e01ec4b781fd074e389a03dc31705ee07dc03d8724821f09ec18b8097019e07dc10488e4809b102402640bf84ae07bc1648a6503d1025e09382c100f70a6c012405790b6014c0018097000a015c03d833b040e21244278851104220cc42985a905460bb43878ac919e635da03dc0570006014c04b8005003e190c38b8849109e2144410885304b235d403d8333066a02fc2d4861319e623cc36a8b9d118501ee12c8d750c861c5c03d80bf8d96243427f8b7880f71cc439986790a6e0ebc39d800b0536095c012839d062e07dc1d340578006014c04b8005003e190c2f880bf10920cec02b8b1500f614dc0e681311065015e321884f0e1e015c07d8836817f007c34685c50cba07bc1d7827b19021cec1ce88e3062e0bd44b7829b0015025e00f80530006025c05f88490676213c428883310a616a4130870f15c61ccc36a85470a86152421a84371aee0ec415c8b64817f09ec18989890ef20a6c12b87c6812f007c029868d0b8a0e2c32e83af0cbe07bc6e58c0d0b120a6c159827707320e740fa821d03e20cf414c80331c3201243038142803f007c038406389f60f9201bc43300c5007e42a885b003e1c440298003109200dc427853d136900de219803700a6000c51a835d001e117200fc01f10a9015e218854312ce026439a87ed0d9a2e94566828513a1007e42d801f021e025c2d886c9006e2c5429b8853039a186c51a80e10dde0e0c5378056803f00dc02080970d9e007c00285b1017e214a087c85b012e16c4020803710a628d41ae810f06761b4436786c900a611747488b1509d2194416b8e84821f1b3c00f8005017f20843678b99146a05e41ae84a51805007e4c484e90536095c22f801f0049028e427884b03ae214a04bc85b00a6025c05188530cf63a4401b82730a022022051c70b0b4a26d204bc70b008200dc5cc861b0b7a28d404b80bf039a0384377838302d229bc02b85370492058c20c8b151b6a28ac051817c80af2e640b485bd0586033c14d825700ae02ec19b40bf8e16212c0d08820812f28d41ae861b01d6025c029870b0b4a2c5442585d51311025e13680e0806f01c401b885a811b1b5405f8c65014217ea031c45f00c62f9201bc0370e1a023402980030a8a21244278855001e05bc2c5811f042900de0468c6910a2023442a85ab0eaa014c427800310921cbc2a28b1515961a0404b88c3109600dc002882104b21b545ce88f302fe1864406809f10110236046853d021d0236001810f0a8e15240468a7110921d5442a885110a619ec3098e1d1c0a04a66bb81b0811b04a40e6810f0a92151c2a18537000621243aa885510a2051c0028821011a292c2d5833304b21e043ba88c30daa1e843e68435173a0f140bf8c8502ba) (ReplayFast.packedGroup 6 0xcc123827b0c660e44160824f0416023a03cc0cb1096202404e807881bf09ec2df823f039a0b040678233049e08241ce81f711c619e417d8327028d01ce4108041016501a600c803783c2004a00cc071109e216c0598069003217c40a7401b80e6212a00cc0b310b6004c034801b03f20064410401b90b601a40f680b30026186c2de85d1003600dc41081b9109213f40478309034d00de37789a9039a329c0b1803301d20b0406784e902aa0fcc06f80f31042069c10c80371091006e74e882109fa006a0a7c4ef0a7a053c0c2811f02d227440db83a083f315f441641ed80262dac03441df89ea10cc0eec9d504e101a642d884f03ba077c42480b30026174441084fd034e0bf410c88fd00e6212c01bc0370033006442a40378c8600dc651827b039a0f9c1f587270b16119429b805d00d2033c3fb820911c6252a0efc1df1042006c05984fd1d39006e093801b1069079e1a78b7e83bf209c086801b107500660dc801883bb216c00981dd0ae6028a0eec0130ae6110c1bb8631093204bc01c8c1316022f8c247853718d1076e14f8024803319bc33680190ef5028e05188548073127401c41d78aa6084a009c01300e1018e24987870666051a00cc0190d06053c0a38547060100f601e8062825300f409441d1807a2b8a027c03d06dd000e001804e839f00f445f4007807a001a0e3c03d05d5071600182e4837f000c1704001807a00020dbc03d0b21047e01e811e814300f4050412b807a04aa0d8c03d03b906be01e8266835b00f41a34123807a048a0d5c03d0359068e01e8c2e834300f4342419f807a217a0c3c03d0e31061601e8544828b000c0a2417f800619da0bec0031bed05e60018e8682e700f40f6416f800627c20b6c03d188105ae01e896c82d300f45cf4159807a1b520abc03d14a505560018af082a700f45474151807a259a0a7c03d0e5d051e01e8730828700f4264413f807a133a09ac003115504c601e873280bf000c02f4127800621a2087c003114904360018892820f000c45940ed800621e206fc0030a69036e01e82da819b000c44e40bf8006206a05ac0031089006601e8aca802721440018013004e39e2009c01910a6004c42d88210006216405a81b9109d02d601e86130ce602fa02cc2ab0591004e00980271ce202ca009c0b3002602d442d803d00b2070c11388210036199c419885501a209ec16082c50a6e090410487330066238c0e24059807a184c2d486850ce6016441040b58032214a02cc8bf0169014601e8553066a1cca01fc03d007e0c1c4c2403f807a19cc30985a90d0a24241968c7c806b09941318c0e803302cc178801880530cb42c182128033000c01a8003019a00a441080130166006402f803e8083006c419403f80b2006c0328e710b8a1a34020803f0d1a17140e1814f073a014439d829f05822e141228ddc80cb00f47428b148033004c3138019095610b40328247048200cc6d28e7080cb089c0e18064819b000c066805f0166035673885c50d1a1894069c65f02d61afc11b8254819b02cc064ce7100b71714346865f0c4a10b436088671a550166313840d145a0e3c49982dd05fe058a014c851000600a401ac8b301e239c2014c0030166016c41086270052017c738868d0d7a108467b884e8053004c0148443092e39c431386bb0dde1a345318135075a36bc22b8d33091d00a600d80130cce00f43138673117e10b425587130be239c433887830ee61fa43d480290a6e15345e94029807a1cbc2a28b151096357c0148689087200d42018058813f00f421c854d192e15544a3854513a1016e428885b104202cc06485f1007a20240cf803d0ce622fc33887830f7a09343bf876d0cce06140e78a25125606ac38d88c316f615446714019895610b40e18627002a00641de83731d15015e01e82a4802701c4002884910a200f40018821002615bc01384331ce22d0c50840138026208404f80b30ce6016c02b82cf01a5027e41080b31ce200f407d809e80b700f400188f70ce61b44369825d04be016c60c86131bae117202bc6cf0b5e16b415e80568027004c03840cb807a23da02dc03d11e61b5433988f70199004e001801310c6016c432832310d2208c00280cb05e221aa065c003007a21a430986730d0a025c36980b5007a0c2c563871c812f00f45084013807a004c013805b14e215bc21980968027004c428409b839a08fc24f842d00cb037c2ce401380b60b3c02d88210026026c03280050196229c2d480d3807a23cc338867311ee1dec5bf8a10819700f402d867311ee214c05fc5a90d0a02d6495890880cb000c45988a5007a16a43098479000a02b4479868504b21b5421b8b9d1256019204dc821000a016c05a82cf007a23cc42985a9013502d601e800300b622942d48e53012f284441040139042016c00282cf012e000c01e8801114a01a430985a904b21b5422c88f318ca10d41f48b7f030a061c3b78777002602d43bf88d31281025e01e867311ee23cc04d86cf0da216a415e85d3012e1ffa04dc03d0ce623dc338877b16fe033436a405b80e212ec424809b0086016a05dc03d033d016e02d882110a200f404fc67311ee216c047c84b00f300f4218890b10be251c3b6819f1185016e00188791ca6000c03c8821000a22cc34685c5013602b431284b9085a016c00a820f0779)) (q (ReplayFast.packedGroup 6 0x39c4001801d00022dac19d80f1109e0544003401d80ca211a001c0030001001e43d886f10e218343398ac90ce22f4419681a30eda05ac461400396d60ea2000c0b300020074001804d00ae07842e880270ade00344198855028a212c3fb80071091000e000801d007a000c3088057005217a201ec0a7000100a601f8072803b000c02b800510a604942f140038002009c001801d00a6015c2b7872903c2214c01488550b6200f2029c0010ade214c42a884f109619b42d88104803b000c000804d0006015c00088530ba2009c2b78631007e01a4039884909ea10cc22f806718be213c22e821910aa20241f5877d1966014c00e4073800a15bc0a0835d178a2122001c00500ae00040138631024a000c0f0807310a600042b7800d0052163442a4073897210b43ad856f0aca0c7c4dd8165022206fa001c0570002009c2b788530006213c42584ef087214e4639885509ba050c15086471c39000e00280010ade02b4001801f84e22122003c09504c202840ac801f16e2001c3b78bf30a9501a613887f880530034014883680af0bc4000404d8aca1d6c039403d909601343fb4029908220d4450803c800302cc42d8853067600a40008057000a20cc424826108663994630880913222152014c85b10a60cec7028029008a000409680050b7e0ebc6e586e303d20654407402986763814014833b000216fc019c23f039a11e42c38e91184205ac33c8687075e197c32e855903de088408d803303f607c412780af004900a642d805f0002214c04d81cd00d2185c404805f00023a440028679132218cc4cc81411b361af41d2802880d30004048805f10a63a4433c833b18f618c403488550b7e034a034c00510a600044c88068813700140b786790cf621542df8991012f18c406940699066213c42a884909fa01a2048c85b10a6015e19d800118f615cc42a403f800a22e4487812e8073023c052402b8432044c04d4019800a0ddc09780c301f90006059885b10a2214c00086130ce60064419884b0072015c01588488033001430985a9034208c43398001106600fc00c81c30cce212c01c88c300ae1e5418381a709d2040c07c80ff109e3a543fb80b10122025c369847b02e6036c0ae8982812f16a40ac81af02be303c11685f70e5a11fa026c261012a056421e843b11f21efc5f9832b036a231c60785f7090a19f4026406f800a12ac25b402b8a0e0c1c0d3400190a2216c429802b106611e430986730002006404b402b80de11e408780b5020e033401581270b52161c13081590866025e1968261045e068c0b580968137023c62f81cb18b1025e0b6855880eb39c46c186c280df025c03a810f020e03342d48613016a161c23c832f034209841178b6502da05640da806e812700140cb818d1ab60f0203ac85b1066026c23c8853000301d401f8bed148609841968b650002061c049409b812e001422182271d2a026a04bc479012e00ae08780b5020e033408681790c2616a413081d1129a051c0b58c7b15922d945ae802b0f02000404987b90f5206b4091820d0bb5030e1558bf0814b13bc10f409790a62144419885b109e184c3398018811f09d40024079845216fc0f7837b074500de0e6823f049e00dc1bf40758662075a020c0d106ea00ca01cc5570662084a01bc1cd06c9004e155837903de1a8c1fd4005800a004a00ccbd11592015a009c071007200dc059801900260ac44108e99040e232c163403780820064410802700f2010400c8821004e15bc01b800d0196386c04b4037806e00e2020c0b3003200e43ad811d00822082039c42d029a01cc0998d6c80730064410801300ea1a54375811702ea06a41be80390ade096415183270e9e14dc561884a80eb00644108027002600e403a80798ade03b409a810f087201e203ac56f0ba2030c0e7820504b2023c220807509ba0294439408f84b22dc43b38605014100e60598019104215bc01c808e81bf13bc4304039807200642b7801301be039600b8631093204bc1bb8bab022a0ef421481c481bf004c3198182807302cc00c88210ade023c009863106ee00e2065c4f503b9030e447887509de14e421c815702e2050c1f18ca2814b14e40c5402f85fa317c4244019805e0064009882101660784047c1df109101e62d8809680e7159c5264069834e0c1c19788b4805f004c034801900e601e404780e9048e00bc00980a5085a2dac06184e90452093c0bf81a705fa07cc0f480cf0196005c02d813707b9032e30d82530332298453785ee818703a4123861b0b7a034407286d903d20d5c3f7824b031e016a047c079011d02ee0de81e4811f36d430d85bd085a02ec061808e81771b6409c80ca811f10b46da861b0b7a023c00b81370fde07e40c0802501c60d8405d82c0811f023c6b98241055e06ec005407980f205240748247005e186c21684b9027616744718229049e027453083dd019e064c0f440cb8db208f40f440c38302093a04ec223043501e66da861b0b7a10b425c813b013a01e436c87ef030207e4127802505de0d8405dc24107b901e62de813900f10276244838d011f094401940798c3616f4061824280c7018c102406980e2216c4108853016601a403c884918d2032c42a8e0504b202ec336866f18c22fd40f3877a80f30064009807301be01a4059884900f2032c1bd85bf123a) (ReplayFast.packedGroup 6 0x146006885b0fee0234425403980aa214c0008e71013e0004738844300f6216c4288bed0ce616a4028890901e613e401281a705fa00e44278497097e024c042800100f601b406886d7021207fc057836d079e0c0c500835a80ab39c400fc1c30002003403d8041013e016413d8099004a0bd4041829f0fc9003e03d81c30dc50036059800d0ade02b400f839b00a90016007800481b307ac00240d594260012069c343000903461df8004819b0e5400240cb84720012064c3ab0009031e4c88004818b177400240c3897a001205ec4b7000902ee27880048173106c00240b78242001205ac90f000902c62b1800480ef01dc00240af9cb60012055c6b1000902a63598004814b1de400240a19b46001204fc7d10009027605c8004813727dc0024099997e001204bccc1000902565b38004812325ac002408f93320012041c08300090216149800481030a64002407d852a001203dc269000901d6187800480e70c44002406f85220012036c28f000901ae0ce800480d3065400240678336001202ac0b305e2003600680b2809f00140e6805f04d216fc13d891d012e04240b18659019d00ee002804303d228fa008c80b0c2e2192006c00d009e0e6c01d400d90b60014000804f001a015409285e90021015631885bd007a0154030c24f00410046002804f024a0004006842d097218c41348011028e04c433c853705de1b0404e825503aa009411d899505161fbc0358e04802300140278125073600040068aa51092018442581ab0132067c2188809015a0ccc3c3815b0eee1eec1058011049e074c010829d00aa169c0e34061800a10b425c8631047e073417781a50dae1fbc6c4802480af204430b888c801b013c1cd8001001a001402f812504d2015c2df804304f6007404b81e91c32132c6c14057800a017c318812504d2015436e85c10b8602f415d81611bba0b7c69687df197e22540b2821080ab001431887ef1b1232fc01280e300fa09ac16f404f8166013c02a80ad00ae019c03080c9028a21440d38671011e086400082d11092214c18684330a9e2fb40d8810101ee154c231813f02ce230a033c00500ae013c25c808100d2019c42d406980aa03240274067800a000413480671ab6148428e8e71061e07dc179873f10720be46fa8a0d01de0b2a033c00100de0a342a6812a80af001402780011ce209ec0108229049e32fc0fb877880430014134827b00860082027c85b00ae02b4027884e80af000402b80659ce2016e00080430029006e00d884e80af001404081c3096634c423a829f05560da401288eb03220aec0b040558166015402d805680c309c4435405b800a00041348189007702b400f400d801a02b401d884880ab015c00280c7001a02b401d805480af02cc02d80011ce2010600282690fa209ec021824f004307a4162804103de0082021c00504f6015a00ac005000209ec13481e9002a1de4349896b064e25bc1a08af5019e04f433c804280b7216c31f805f1ce2014e002800104f6015c002800104f609a40f480530ef21a4c4b5896f0682033c09e86590087196c10480430739015e0ff87270b9a0ed465f4055800a031c4244053800a000465f8429000209ec0f786bd019e19e429b83e0802b001400082fd197e069c0bd84e9059100060008015018101361928004802b00045528005002a014c000401581660bc400a40338886101200ac033000a00045528627016603041568125002a02ec0f189ab040220b473840438dfe0012019c00500020ab455280c10676216c0198043009a0764419885310a216a413081c6809b0014059885b01822a940c481c9052e02042578dcb1d2a36ac23a84d700da37f2021c85b067616940984033800a00040218aa5018202cc02684a30572214c4248271091218fc0558e0500f61b5c019404d800a128c0c481c9052e02045df8bc30db6372c25f834d0916094c2b385950b2601d2021c4790166010c0268005000203045528053855a0762026c84900020ae4419885310a2213c27e8131023e151c0304043800a000406080c7154900fe35288528063090405b401d8c622a72000c0010165005e0e08004801b13d406f400780be0352001c0eb000900060008003097600140008625003a0f24003800300b6005c7388a3516ce0d743d2800d028a10aa00bc005000200c400e80170006016c21686251ce2216c2de87ef007a04dc5b38c21004a093c0f482b501e900c60008003003a016c31280311ce200f600285bd1b1100c6002800309720004021801d00b6001c21686251ce216f43f78a35173204ec012835d032a00f4006803109d210aa018c005029638642ce803104aa1b046da8d2d01b203141458118806300c401682e6807b093c0f482b502150076002800101d639c4001842d000218942f8864301f603c45308253184214dc014824f003900a604f884a803b2984129868d0b8a0e2c32f865d050625e40f78645004a1b6406e40078002000c003805b00a9001e000800316d639c4002842d0c4a12ac3898dcb0d1a001c00285c51b9606ec1d6818d0db202140bb81f50a11001e0378e5b1ab625a45304003800a00040018027038239c2001c0010006001c00e8a3506ba05f200ece7101e21694610400780021894377838f01f639c42de8b7d0c1619e40d48e910152211a001c00116d6))) (q (q (ReplayFast.packedGroup 5 0x262004c0130002002c007800d0ade001c03d801b01960054041806700460ce4026800903e60082011c00f0002001c006801300360054033807b0196020c1798e03009a0224010c02506f2035200dc0990a3a030a009c00b001a004c05340158002001c005800d00fe008c2b7807b019602740418069002a03641eb804a802b15bc03d82f305ea080c025802d01dd004e00680010016001c03d8cf90886031405a8477019613a4018400f804e002e059800b001a0302005c0130016000403d8007001e186c015886b005202543d2400f90b6002c003800100f60384007801b1092215400a884a80370034000807b0c36034c33f803d00fe0264012808300f900560a9819f0356018a009c00b16d6001a007c85b000e002c007802100a1003e010800d0002003c001807f0136008c0f4801300f2093c04c802501c60052009c01b1091003e00085bd001a01ec007800300fe008c00980730106032a009c5bd016200942ff80128053003442e808d0ff10086000800d00f61e94010818f00fe026a00cc0b50151002e00580330016003400c8007000201ec0228029007500660058007003200ce42d885310aa38142d889ed03420cd40944019801a000403d80c701ce028422780190053317c17e8891019500662df891d018e09ec00f804f008e058c06783f30131002e42480190052001c006800101a601fc01180330016229c401881d115a32cc0d98359155e0aa401a400b808a001c0008c690a6e028c2a68d5b001500ce43988c5186d002e0e1800f144e17040054019800e0034000884901a6006403f8023006e110c24b80ab0065008e011806b012d00de0068001000e034c072403185fa069a014c0070b7e28ec42440198032001a00fc06100ea01ec13d80d700c1001e05982f1000d005603d869300620b02003ce71003e010c0148015000217143468d4100c2001a014c01f008603c4000804100b5007e00f800100f6005401086430be200a4078401f8002007c02a40218b8a1bbc22180bb019100561788e71002a00dc010800d00561fe4435808d10b90086000827b0072008402c824e806f0054021800104f600e401b805980ea07dc052403990b6019400ac001002a00e4028805580f6070c02c827b0132015405240398002005403d8039092e039c03684e917b202f42e6848d03fe2474037873e8073000401c808b00db0054006807f000201ec0d382fd019a239c39f80558fba027201cc44300f6016413d80990d26029402381f703b5005673880271ce200e400a80438056212200ac00100720104021801510b500ae21984f500020b4401581a6807339c401380550072) (ReplayFast.packedGroup 4 0x14a004c00700020024007856f0016043c30b80bf01a6049c00a84eb00320432005c001001e15bc003800d002e009c0058011000a13d4018400b802e001c0068001001e15bc004861100f6002c0f080cb00ae0bf427781a6802b003c2b7843300120004033807b002a240c0404019811e085a00bc001001e009c00480d3001a019c003861100f600540408087012238bc34d8425135a1b0412986f8801f02cc003800f0bd1004e0038611001a00042df80b70fde007404c802500fe02e2007c0170012019c000807b002a020402e801b188e00240098017018e003c00386110031006e0048013002e031c00780070c2213d400cc86b083e325c42e89ad0012019c0038611002a17bc1b5842d000201ec04080c700ee012411d82b704a60b8c66340178012003c0098001018e019c0038611001a01ec2168015010217bc02e80870d26024400b8df5049e1ab4524401786ba003c4248929021500560038611000201d4039823a8027003c0048067000e1844000807b1092004c0d382fd010225ec2f740139d46003e00480070002034c2f4400b81060062004c03f000f002c0048017000d002605980090002002c2b78007001a01ec00780cb00ba3164424400f80160024017856e8013001c006800100f6004c00486dd018a02d406584770a3a)) (q (ReplayFast.packedGroup 1 0x404c800b00060034002400f800e000c009400b800e2dac00440038012000c003c2f11ce2001c00480fb00a1001e73880070c220004078801f00be) (ReplayFast.packedGroup 0 0x3880b3001e001c00485bd0fde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h54 h58 h59 h64 h91 h96 h100 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),(R u7 Z1968 7),Z2627⟩,⟨⟨Z463,Z4134,Z463,Z463⟩,(R (R Z1293 u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2820⟩,⟨(R u6 Z650 6),Z1487,Z2343,(R Z3104 u122 122)⟩,⟨Z856,Z1763,Z2432,Z3376⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4050 u32 32) u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z2011,Z2677⟩,⟨⟨Z507,Z4153,Z507,Z507⟩,(R u27 Z1336 27),Z2255,Z2844⟩,⟨(R u7 Z695 7),(R Z1530 u96 96),Z2368,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨(R Z894 u66 66),(R u100 Z1832 100),Z2485,Z3427⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4085,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1150 71),(R u57 Z2083 57),(R u100 Z2693 100)⟩,⟨Z570,Z1415,Z2276,(R u120 (R Z2908 u118 118) 120)⟩,⟨(R u71 Z732 71),(R (R Z1585 u91 91) u96 96),Z2387,Z3255⟩,⟨(R (R Z945 u67 67) u91 91),Z1860,(R u121 Z2522 121),Z3613⟩⟩,⟨⟨⟨Z425,Z4115,Z425,Z425⟩,(R u57 (R u27 Z1229 27) 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2750 u118 118) u125 125)⟩,⟨Z613,Z1456,(R Z2325 u125 125),(R u121 Z2944 121)⟩,⟨(R u1 Z811 1),Z1701,Z2412,(R u120 Z3304 120)⟩,⟨Z1000,Z1905,Z2577,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4035 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1056 u69 69),(R u7 Z1978 7),Z2643⟩,⟨⟨(R Z472 u66 66),Z4139,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1300,Z2214,(R Z2829 u56 56)⟩,⟨(R u70 Z664 70),Z1499,Z2351,(R u57 Z3112 57)⟩,⟨(R Z868 u2 2),(R u100 Z1775 100),Z2439,Z3384⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4056,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u120 (R u100 Z2049 100) 120),(R u100 Z2681 100)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4159,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2259,Z2849⟩,⟨(R u7 Z703 7),(R u27 Z1545 27),Z2374,Z3211⟩,⟨Z898,(R u100 Z1838 100),(R u57 Z2490 57),Z3446⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4091 u32 32) u96 96),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u121 Z2100 121),(R u54 Z2704 54)⟩,⟨Z578,(R (R Z1422 u91 91) u96 96),(R Z2297 u173 173),(R u57 Z2923 57)⟩,⟨Z772,(R u1 Z1650 1),Z2392,(R Z3259 u125 125)⟩,⟨Z951,Z1880,(R u121 Z2529 121),Z3645⟩⟩,⟨⟨⟨Z437,Z4121,Z437,Z437⟩,(R u121 Z1249 121),Z2156,(R u54 Z2759 54)⟩,⟨Z622,Z1462,Z2329,(R u121 Z3028 121)⟩,⟨(R u65 Z826 65),(R u100 Z1721 100),Z2416,Z3318⟩,⟨Z1004,(R u6 Z1923 6),(R Z2590 u118 118),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4040,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u54 (R u6 Z1067 6) 54),(R u71 Z1994 71),Z2647⟩,⟨⟨Z478,Z4144,Z478,Z478⟩,Z1312,Z2220,(R u120 Z2835 120)⟩,⟨(R u70 Z674 70),Z1513,Z2359,(R u57 Z3122 57)⟩,⟨Z876,Z1784,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4062,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u57 Z2067 57),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4166,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u27 Z1378 27),(R u100 Z2263 100),(R u120 Z2892 120)⟩,⟨(R u71 Z717 71),Z1550,Z2379,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z905,(R u100 Z1843 100),(R u57 Z2499 57),Z3491⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4095 u32 32) u96 96),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1196 120),(R u121 Z2107 121),Z2713⟩,⟨Z596,Z1428,(R Z2302 u173 173),(R u57 Z2927 57)⟩,⟨(R (R Z790 u72 72) u96 96),(R u65 Z1676 65),Z2396,Z3291⟩,⟨(R Z975 u148 148),Z1886,Z2541,Z3696⟩⟩,⟨⟨⟨Z448,Z4125,Z448,Z448⟩,(R u121 Z1261 121),Z2165,(R u54 Z2770 54)⟩,⟨(R Z631 u69 69),Z1471,Z2333,(R Z3050 u91 91)⟩,⟨(R u65 Z834 65),Z1727,Z2421,Z3323⟩,⟨Z1034,(R u70 Z1938 70),Z2594,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4045,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u54 (R u6 Z1077 6) 54),(R u71 Z2002 71),Z2662⟩,⟨⟨(R u27 Z493 27),Z4148,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1320 u122 122),(R u100 Z2251 100),(R u120 Z2839 120)⟩,⟨Z682,Z1525,Z2363,(R u54 Z3167 54)⟩,⟨Z884,(R u100 Z1826 100),Z2472,Z3417⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4081,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),(R u57 Z2076 57),(R u100 Z2689 100)⟩,⟨Z556,(R u27 Z1385 27),(R u100 Z2267 100),(R u120 Z2904 120)⟩,⟨(R u71 Z726 71),Z1576,Z2383,Z3243⟩,⟨Z925,(R u100 Z1849 100),(R u57 Z2506 57),Z3524⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z4100 u32 32) u96 96),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 (R u27 Z1220 27) 57),Z2126,Z2742⟩,⟨Z607,(R Z1451 u157 157),Z2311,(R u121 Z2937 121)⟩,⟨(R u1 Z798 1),(R u65 Z1685 65),Z2404,Z3296⟩,⟨Z991,Z1895,(R u54 Z2560 54),Z3757⟩⟩,⟨⟨⟨Z454,Z4130,Z454,Z454⟩,Z1277,Z2170,Z2806⟩,⟨(R u6 Z642 6),(R Z1479 u125 125),Z2339,(R Z3099 u122 122)⟩,⟨Z845,Z1736,Z2427,Z3353⟩,⟨Z1041,(R u70 Z1949 70),(R (R Z2616 u59 59) u179 179),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4031,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1053 u69 69),(R u7 Z1974 7),Z2639⟩,⟨⟨Z466,Z4135,Z466,Z466⟩,(R (R Z1294 u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2821⟩,⟨(R u6 Z651 6),Z1488,Z2345,(R u57 Z3106 57)⟩,⟨Z858,(R (R Z1768 u3 3) u36 36),Z2433,Z3378⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4052,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R (R (R Z2034 u8 8) u36 36) u56 56),(R u120 Z2678 120)⟩,⟨⟨Z513,Z4155,Z513,Z513⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2256,Z2845⟩,⟨(R u7 Z697 7),(R Z1531 u96 96),Z2369,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨(R Z895 u66 66),(R u100 Z1833 100),Z2486,Z3441⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4087,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1152 71),(R u121 Z2093 121),Z2700⟩,⟨Z575,Z1416,Z2280,(R u120 (R Z2909 u118 118) 120)⟩,⟨Z735,(R Z1586 u91 91),Z2388,Z3256⟩,⟨(R (R Z948 u67 67) u91 91),Z1869,(R u121 Z2523 121),Z3633⟩⟩,⟨⟨⟨Z428,Z4116,Z428,Z428⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2142 u58 58) u170 170),(R (R Z2751 u118 118) u125 125)⟩,⟨Z616,Z1457,(R Z2326 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R Z814 u145 145),Z1710,Z2413,(R u120 Z3307 120)⟩,⟨Z1001,(R u54 (R u6 Z1915 6) 54),Z2583,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R u71 Z1988 71),Z2644⟩,⟨⟨(R Z473 u66 66),Z4140,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1306,Z2217,(R Z2830 u56 56)⟩,⟨(R u70 Z667 70),Z1500,Z2356,(R u57 Z3116 57)⟩,⟨Z872,(R u100 Z1777 100),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4057,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1120 7),(R u120 Z2051 120),Z2682⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4160,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u100 Z2260 100),Z2850⟩,⟨(R u7 Z704 7),(R u27 Z1546 27),Z2376,Z3225⟩,⟨(R u27 Z900 27),(R u100 Z1839 100),(R u57 Z2493 57),Z3469⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4092 u32 32) u96 96),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u121 Z2102 121),(R u54 Z2706 54)⟩,⟨Z579,(R (R Z1423 u91 91) u96 96),(R Z2299 u173 173),(R u57 Z2924 57)⟩,⟨Z778,(R u1 Z1653 1),Z2393,(R Z3260 u125 125)⟩,⟨Z954,Z1881,(R u121 Z2531 121),Z3663⟩⟩,⟨⟨⟨Z440,Z4122,Z440,Z440⟩,(R u121 Z1251 121),Z2158,(R u54 Z2760 54)⟩,⟨Z625,Z1465,Z2330,(R u121 Z3036 121)⟩,⟨(R u65 Z828 65),(R u100 Z1722 100),Z2418,Z3319⟩,⟨Z1022,(R u54 (R u6 Z1924 6) 54),(R Z2591 u122 122),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4041,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1069 6),(R u71 Z1997 71),Z2649⟩,⟨⟨(R u27 Z480 27),Z4145,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1317 u122 122),Z2221,(R u120 Z2836 120)⟩,⟨(R u70 Z676 70),Z1514,Z2360,(R u57 Z3123 57)⟩,⟨Z878,Z1786,Z2463,Z3412⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4077 u32 32) u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1129 7),(R u57 Z2070 57),(R u120 Z2686 120)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4167,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u27 Z1379 27),(R u100 Z2264 100),(R u120 Z2893 120)⟩,⟨(R u71 Z720 71),(R u27 Z1552 27),Z2380,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z907 27),(R u100 Z1846 100),(R u57 Z2502 57),Z3495⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4096 u32 32) u96 96),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u120 Z1202 120),(R u121 Z2109 121),(R Z2726 u181 181)⟩,⟨Z599,Z1434,Z2304,(R u57 Z2928 57)⟩,⟨(R (R Z791 u72 72) u96 96),(R u65 Z1679 65),Z2398,(R u120 Z3292 120)⟩,⟨(R Z976 u148 148),Z1889,(R u54 Z2547 54),Z3746⟩⟩,⟨⟨⟨Z450,Z4126,Z450,Z450⟩,(R Z1263 u91 91),(R Z2166 u122 122),(R u54 Z2771 54)⟩,⟨Z633,(R Z1476 u125 125),Z2334,Z3052⟩,⟨(R u65 Z835 65),(R u100 Z1730 100),Z2422,Z3327⟩,⟨Z1035,(R u70 Z1940 70),Z2606,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4046,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R u71 Z2003 71),(R u120 Z2674 120)⟩,⟨⟨(R Z496 u3 3),Z4150,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1321 u122 122),Z2252,(R u120 Z2840 120)⟩,⟨Z686,Z1526,Z2365,(R u54 Z3178 54)⟩,⟨Z886,(R u100 Z1827 100),Z2482,Z3422⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4082,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R u57 Z2078 57),(R u120 (R u100 Z2690 100) 120)⟩,⟨Z561,Z1389,Z2268,(R u120 Z2905 120)⟩,⟨(R u71 Z727 71),(R (R Z1581 u91 91) u96 96),Z2384,Z3244⟩,⟨Z928,(R u100 Z1850 100),Z2511,Z3545⟩⟩,⟨⟨⟨Z417,(R (R Z4101 u32 32) u96 96),Z417,Z417⟩,(R u57 Z1223 57),Z2135,Z2745⟩,⟨Z609,(R Z1453 u157 157),Z2315,(R u121 Z2938 121)⟩,⟨(R u1 Z802 1),Z1687,Z2409,(R u120 Z3298 120)⟩,⟨Z992,(R Z1900 u69 69),(R (R Z2565 u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨Z457,Z4131,Z457,Z457⟩,Z1286,Z2185,Z2817⟩,⟨(R u6 Z644 6),(R Z1480 u125 125),Z2340,(R Z3100 u122 122)⟩,⟨Z847,(R Z1744 u66 66),Z2429,Z3372⟩,⟨Z1043,(R Z1952 u118 118),(R (R Z2618 u59 59) u179 179),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4032,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1054 u69 69),(R u7 Z1976 7),Z2641⟩,⟨⟨(R Z468 u66 66),Z4137,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1295 u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2823⟩,⟨(R u6 Z653 6),Z1490,Z2346,(R u57 Z3110 57)⟩,⟨Z860,(R (R Z1769 u3 3) u36 36),Z2434,Z3380⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4053,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1100 70),(R u120 (R u100 Z2043 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4156,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u100 Z2257 100),Z2846⟩,⟨(R u7 Z700 7),(R Z1533 u96 96),Z2371,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R Z896 u66 66),(R u100 Z1836 100),Z2487,Z3443⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4088,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1153 71),(R u121 Z2096 121),(R u54 Z2702 54)⟩,⟨Z576,Z1417,Z2283,(R u120 Z2910 120)⟩,⟨Z739,(R u1 Z1647 1),Z2389,Z3257⟩,⟨(R (R Z949 u67 67) u91 91),(R Z1874 u5 5),(R u121 Z2525 121),Z3641⟩⟩,⟨⟨⟨Z431,Z4117,Z431,Z431⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2752 u125 125)⟩,⟨Z618,Z1459,(R Z2327 u125 125),(R u121 Z3026 121)⟩,⟨(R u65 Z821 65),(R (R Z1716 u2 2) u36 36),Z2414,(R Z3313 u96 96)⟩,⟨Z1002,(R u6 Z1918 6),(R (R Z2588 u118 118) u122 122),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4038,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u71 Z1991 71),Z2645⟩,⟨⟨Z474,Z4141,Z474,Z474⟩,Z1307,Z2218,(R u120 Z2833 120)⟩,⟨(R u70 Z668 70),(R Z1502 u32 32),Z2357,(R u57 Z3117 57)⟩,⟨Z873,(R u100 Z1778 100),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4058,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u120 (R u100 Z2054 100) 120),(R u100 Z2683 100)⟩,⟨⟨Z527,Z4161,Z527,Z527⟩,Z1375,Z2261,Z2858⟩,⟨(R u7 Z706 7),(R u27 Z1547 27),Z2377,Z3231⟩,⟨Z902,(R u100 Z1840 100),(R u57 Z2496 57),Z3470⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4093 u32 32) u96 96),(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u121 Z2104 121),(R u54 Z2707 54)⟩,⟨Z580,(R (R Z1424 u91 91) u96 96),(R Z2300 u173 173),(R u57 Z2925 57)⟩,⟨(R (R Z786 u72 72) u96 96),(R u65 Z1670 65),Z2394,(R Z3261 u125 125)⟩,⟨(R Z972 u148 148),Z1883,(R u121 Z2532 121),Z3670⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4123,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1252 121),Z2161,(R u54 Z2761 54)⟩,⟨(R Z627 u69 69),Z1466,Z2331,(R u121 Z3037 121)⟩,⟨(R u65 Z830 65),Z1724,Z2419,Z3320⟩,⟨(R Z1027 u5 5),(R u54 (R u6 Z1925 6) 54),(R (R Z2592 u118 118) u122 122),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4042,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u54 (R u6 Z1073 6) 54),(R u71 Z1999 71),Z2651⟩,⟨⟨(R u27 Z484 27),Z4146,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1318 u122 122),Z2222,(R u120 Z2837 120)⟩,⟨(R u70 Z677 70),Z1516,Z2361,(R u57 Z3124 57)⟩,⟨Z880,Z1789,Z2464,Z3413⟩⟩,⟨⟨⟨Z368,Z4079,Z368,Z368⟩,(R u7 Z1130 7),(R u57 Z2072 57),(R u100 Z2687 100)⟩,⟨(R (R Z553 u44 44) u140 140),(R u27 Z1383 27),Z2265,(R u120 Z2902 120)⟩,⟨(R u71 Z721 71),(R u27 Z1553 27),Z2381,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z913 27),(R u100 Z1847 100),(R u57 Z2503 57),Z3517⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4097 u32 32) u96 96),(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1210 u72 72) u96 96),Z2117,Z2738⟩,⟨(R Z601 u5 5),(R Z1449 u157 157),Z2306,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z792,(R u65 Z1682 65),Z2399,Z3293⟩,⟨(R Z977 u148 148),Z1890,(R u54 Z2548 54),Z3749⟩⟩,⟨⟨⟨Z451,Z4127,Z451,Z451⟩,Z1269,(R Z2167 u122 122),(R (R u54 Z2776 54) u56 56)⟩,⟨(R u6 Z638 6),(R Z1477 u125 125),Z2335,Z3088⟩,⟨(R u65 Z837 65),(R u100 Z1731 100),Z2424,Z3328⟩,⟨Z1037,(R u70 Z1944 70),Z2613,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4047,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1089 70),(R u71 Z2004 71),Z2675⟩,⟨⟨Z501,Z4151,Z501,Z501⟩,(R u27 Z1333 27),Z2253,(R u120 Z2841 120)⟩,⟨(R u7 Z691 7),(R Z1528 u96 96),Z2366,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z889,(R u100 Z1828 100),Z2483,Z3424⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4083,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1146 71),(R u57 Z2080 57),(R u120 Z2691 120)⟩,⟨Z563,Z1390,(R u100 Z2269 100),(R u120 (R Z2906 u118 118) 120)⟩,⟨(R u71 Z729 71),(R (R Z1582 u91 91) u96 96),Z2385,Z3247⟩,⟨Z931,(R u100 Z1851 100),(R u121 Z2516 121),Z3550⟩⟩,⟨⟨⟨Z421,Z4113,Z421,Z421⟩,(R u57 Z1225 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2747 u118 118) u125 125)⟩,⟨Z610,(R Z1454 u157 157),Z2317,(R u121 Z2942 121)⟩,⟨(R u1 Z804 1),Z1693,Z2410,(R u120 Z3301 120)⟩,⟨Z994,(R Z1901 u69 69),Z2570,Z3810⟩⟩,⟨⟨⟨Z459,Z4132,Z459,Z459⟩,(R (R Z1291 u58 58) u154 154),Z2188,Z2818⟩,⟨(R u6 Z647 6),Z1481,Z2341,(R Z3101 u122 122)⟩,⟨Z849,Z1746,Z2430,Z3373⟩,⟨Z1045,(R u7 Z1965 7),(R (R Z2620 u59 59) u179 179),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4034,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1055 u69 69),(R u7 Z1977 7),Z2642⟩,⟨⟨(R Z469 u66 66),Z4138,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1297,Z2201,Z2824⟩,⟨(R u70 Z661 70),Z1491,Z2348,(R u57 Z3111 57)⟩,⟨Z863,(R u100 Z1774 100),Z2435,Z3382⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4055,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1105 u118 118),(R u120 Z2045 120),(R u120 Z2680 120)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4157,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u100 Z2258 100),Z2847⟩,⟨(R u7 Z701 7),Z1534,Z2372,(R (R Z3210 u118 118) u122 122)⟩,⟨(R Z897 u66 66),(R u100 Z1837 100),Z2488,Z3445⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4089,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1155 71),(R u121 Z2098 121),(R u54 Z2703 54)⟩,⟨Z577,Z1421,Z2294,(R u120 (R Z2911 u118 118) 120)⟩,⟨(R (R Z760 u8 8) u32 32),(R u1 Z1649 1),Z2390,(R Z3258 u125 125)⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1875 u5 5),(R u121 Z2528 121),Z3644⟩⟩,⟨⟨⟨Z434,Z4118,Z434,Z434⟩,(R u57 Z1234 57),Z2150,(R u54 Z2758 54)⟩,⟨Z619,Z1460,(R Z2328 u125 125),(R u121 Z3027 121)⟩,⟨(R u65 Z824 65),(R u100 Z1720 100),Z2415,Z3317⟩,⟨Z1003,(R u54 (R u6 Z1921 6) 54),(R (R Z2589 u118 118) u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4039,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1065 6),(R u71 Z1993 71),Z2646⟩,⟨⟨(R u27 Z477 27),Z4142,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1309,Z2219,(R u120 Z2834 120)⟩,⟨(R u70 Z670 70),Z1512,Z2358,(R u57 Z3118 57)⟩,⟨Z875,(R u100 Z1780 100),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4061,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),Z2064,(R u120 Z2684 120)⟩,⟨⟨Z528,Z4165,Z528,Z528⟩,(R u27 Z1377 27),Z2262,(R u120 Z2890 120)⟩,⟨(R u71 Z714 71),Z1549,Z2378,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z903 27),(R u100 Z1841 100),(R u57 Z2497 57),Z3472⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z4094 u32 32) u96 96),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 Z1193 120),(R u121 Z2106 121),(R u54 Z2710 54)⟩,⟨Z590,(R (R Z1426 u91 91) u96 96),(R Z2301 u173 173),(R u57 Z2926 57)⟩,⟨(R (R Z789 u72 72) u96 96),(R u65 Z1673 65),Z2395,(R Z3263 u125 125)⟩,⟨(R Z973 u148 148),Z1884,Z2537,Z3689⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4124,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1260 121),(R Z2164 u122 122),(R u54 Z2762 54)⟩,⟨(R Z628 u69 69),Z1468,Z2332,(R u121 Z3039 121)⟩,⟨(R u65 Z832 65),Z1725,Z2420,Z3321⟩,⟨Z1032,(R u70 Z1935 70),(R (R Z2593 u118 118) u122 122),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4043,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u54 (R u6 Z1076 6) 54),(R u71 Z2000 71),Z2656⟩,⟨⟨(R u27 Z490 27),Z4147,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1319 u122 122),Z2250,(R u120 Z2838 120)⟩,⟨(R u70 Z679 70),Z1517,Z2362,Z3158⟩,⟨Z882,(R Z1798 u67 67),Z2467,Z3415⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4080,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),(R u57 Z2074 57),Z2688⟩,⟨Z554,(R u27 Z1384 27),(R u100 Z2266 100),(R u120 Z2903 120)⟩,⟨(R u71 Z723 71),Z1575,Z2382,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u27 Z916 27),(R u100 Z1848 100),(R u57 Z2505 57),Z3519⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4099 u32 32) u96 96),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1216,Z2124,Z2739⟩,⟨(R Z602 u5 5),(R Z1450 u157 157),Z2307,(R u121 Z2936 121)⟩,⟨(R u1 Z795 1),(R u65 Z1684 65),Z2401,(R u120 Z3295 120)⟩,⟨Z985,Z1892,Z2551,Z3756⟩⟩,⟨⟨⟨Z453,Z4129,Z453,Z453⟩,Z1275,(R Z2168 u122 122),(R (R u54 Z2777 54) u56 56)⟩,⟨(R u6 Z641 6),(R Z1478 u125 125),Z2336,Z3095⟩,⟨Z840,(R u100 Z1733 100),Z2425,Z3351⟩,⟨Z1039,(R u70 Z1946 70),(R (R Z2615 u59 59) u179 179),(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4049,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z2005,(R u100 Z2676 100)⟩,⟨⟨Z504,Z4152,Z504,Z504⟩,(R u27 Z1334 27),(R u100 Z2254 100),Z2843⟩,⟨(R u7 Z694 7),(R Z1529 u96 96),Z2367,Z3200⟩,⟨(R Z892 u66 66),(R u100 Z1830 100),Z2484,Z3425⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4084,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R u57 Z2081 57),(R u120 (R u100 Z2692 100) 120)⟩,⟨Z567,Z1391,Z2272,(R u120 (R Z2907 u118 118) 120)⟩,⟨(R u71 Z730 71),(R (R Z1583 u91 91) u96 96),Z2386,Z3254⟩,⟨Z937,Z1852,(R u121 Z2519 121),Z3602⟩⟩,⟨⟨⟨Z424,Z4114,Z424,Z424⟩,(R u57 Z1226 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2748 u118 118) u125 125)⟩,⟨Z612,Z1455,(R Z2323 u125 125),(R u121 Z2943 121)⟩,⟨(R u1 Z809 1),Z1698,Z2411,Z3302⟩,⟨Z999,(R Z1902 u69 69),Z2571,Z3816⟩⟩,⟨⟨⟨Z460,Z4133,Z460,Z460⟩,(R (R Z1292 u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2819⟩,⟨(R u6 Z648 6),Z1486,Z2342,(R Z3102 u122 122)⟩,⟨Z854,Z1760,Z2431,Z3375⟩,⟨Z1048,(R u7 Z1967 7),Z2625,Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
