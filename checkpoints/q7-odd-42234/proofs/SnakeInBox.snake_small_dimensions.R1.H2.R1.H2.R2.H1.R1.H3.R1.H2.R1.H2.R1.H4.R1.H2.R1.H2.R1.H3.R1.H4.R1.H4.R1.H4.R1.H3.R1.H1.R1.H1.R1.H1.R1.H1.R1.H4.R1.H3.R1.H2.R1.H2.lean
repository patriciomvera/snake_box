import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2457713 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 116560715481146) (lf 155655) (lf 155655)) (lf 89462576903014139050622984) (lf 5839151171) (lf 3162395)) (node (lf 927837191354318982) (lf 29140480991253) (lf 68725718605901) (lf 3424585)) (node (lf 13745439023113) (lf 68723570860077) (lf 13134550210374361710628) (lf 3506553)) (node (lf 6509830173) (lf 56630687899719) (lf 206716307046456) (lf 15301927012))) (node (node (node (lf 73733) (lf 136352864600136) (lf 73733) (lf 73733)) (lf 1400875) (lf 121510330671253) (lf 3375401)) (node (lf 5570224147) (lf 170428060811286) (lf 123709890928845) (lf 3490133)) (node (lf 50031738707987) (lf 1135011022429913244) (lf 15503769766) (lf 10200743941)) (node (lf 11208532131) (lf 40136939708425) (lf 208915598639164) (lf 14227767313))) (node (node (node (lf 1630343) (lf 138552827412566) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 136903762043093) (lf 3473717)) (node (lf 83418980840616371454885892) (lf 3825639449) (lf 1576312652178309150) (lf 3408225)) (node (lf 4093911069) (lf 6644359235) (lf 7181459531) (lf 15033171973)) (node (lf 125905424130211) (lf 50032947060803) (lf 3449251) (lf 117657945423896))) (node (node (node (lf 1286277) (lf 128658296356966) (lf 1286277) (lf 1286277)) (lf 3288719401) (lf 136904298930329) (lf 3350935)) (node (lf 1677910035) (lf 136351858360472) (lf 7181492323) (lf 3309933)) (node (lf 2214846491) (lf 97926681079912863791333380) (lf 843823) (lf 11275395112)) (node (lf 6912532515) (lf 13893198023) (lf 3260687) (lf 126455112319016)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356808634426) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678565896) (lf 102157552558725185994768402) (lf 3178785)) (node (lf 663569) (lf 11363446580124630417428) (lf 53332555767837) (lf 3162443)) (node (lf 10330428896601853558792) (lf 8389107765) (lf 15369535652) (lf 3375485)) (node (lf 123705863938201) (lf 118210990497987) (lf 140754200232120) (lf 15704580202))) (node (node (node (lf 1122437) (lf 123159530176596) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 118761551593620) (lf 3195179)) (node (lf 10403111059) (lf 1515577) (lf 139103322218653) (lf 3424599)) (node (lf 102814874558611) (lf 12819218590) (lf 57731273498665) (lf 12080021509)) (node (lf 1351717) (lf 12101532526851584983048) (lf 17249050849) (lf 15033171985))) (node (node (node (lf 79791760605864921497911300) (lf 128657491050586) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 123709622509721) (lf 3408183)) (node (lf 99516339626131) (lf 66524279119897) (lf 53332555735073) (lf 3539297)) (node (lf 6241624093) (lf 13624729795) (lf 8389484645) (lf 15435874309)) (node (lf 99517413531813) (lf 1053955576194228418) (lf 3383707) (lf 126454038577176))) (node (node (node (lf 918828892453732484) (lf 138554169589866) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686313) (lf 6241869907) (lf 3506497)) (node (lf 5838659603) (lf 1414163272302936090) (lf 7181459491) (lf 3482023)) (node (lf 253979) (lf 125907840311491) (lf 1704112) (lf 12483354682)) (node (lf 127004935774371) (lf 1513262256791060496) (lf 3195157) (lf 102266661453876)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 51132995510293) (lf 3391779)) (node (lf 1712273) (lf 103915996881045) (lf 68725718556701) (lf 3211601)) (node (lf 101715631349897) (lf 95509714816837451367415836) (lf 7047274535) (lf 3506557)) (node (lf 1335331) (lf 127008023060679) (lf 2072795) (lf 16912539772))) (node (node (node (lf 1105927) (lf 136353669906516) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 1540278906820018198) (lf 3178801)) (node (lf 46730922074131) (lf 8120639541) (lf 9298154428528259072156) (lf 3391835)) (node (lf 837756402579759250) (lf 175925887369248) (lf 66527500738633) (lf 13422362629)) (node (lf 29140078370853) (lf 119310502125765) (lf 3187075) (lf 15704342545))) (node (node (node (lf 7379454313395251101828) (lf 126458870415456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 401455) (lf 123709622493385) (lf 3522871)) (node (lf 117108525703317) (lf 66524279021593) (lf 1013430876934635680) (lf 3424613)) (node (lf 14832345243) (lf 55530236715075) (lf 8389484589) (lf 16643981317)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 3195149) (lf 98967321215016))) (node (node (lf 385055) (lf 3557187619) (lf 12765561280206010400794) (lf 3178821)) (node (lf 118207768879251) (lf 1548349) (lf 57731139264549) (lf 3506547)) (node (lf 10671579287) (lf 125908377215173) (lf 811059) (lf 14228185172)) (node (lf 1035923583015338118) (lf 15101206733) (lf 3211543) (lf 119858847760436)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 12544200348022960848916) (lf 3195173)) (node (lf 3422724115) (lf 103366241058964) (lf 123709890977997) (lf 3375445)) (node (lf 7969822186296669536392) (lf 139100905971885) (lf 1892550) (lf 1105925)) (node (lf 6644080675) (lf 7896134315035445444742) (lf 1794235) (lf 12080021521))) (node (node (node (lf 581639) (lf 125358687682646) (lf 581639) (lf 581639)) (lf 401453) (lf 118761685827734) (lf 3309873)) (node (lf 46732801155093) (lf 3825541145) (lf 794655) (lf 3162463)) (node (lf 1946378261) (lf 4765294659) (lf 1925227) (lf 14362001413)) (node (lf 88255274378863047984037892) (lf 936859236700815496) (lf 3260675) (lf 98966247473176))) (node (node (node (lf 368669) (lf 126459138850916) (lf 368669) (lf 368669)) (lf 11879702695) (lf 119311307448473) (lf 3506491)) (node (lf 7822122132367603810436) (lf 136901614182553) (lf 6913040483) (lf 3457383)) (node (lf 12684861589) (lf 55530505183301) (lf 1639378441197944876) (lf 1105937)) (node (lf 56627600613411) (lf 13758980293) (lf 3326221) (lf 117659019165736))) (node (node (lf 1695879) (lf 417811) (lf 68725987057755) (lf 3227975)) (node (lf 963857191877664902) (lf 8389107771) (lf 7047258181) (lf 3408249)) (node (lf 2214846489) (lf 8412670172895966150788) (lf 25233924200) (lf 14630838362)) (node (lf 26940786663433) (lf 6107603027) (lf 3408153) (lf 128654940913716))))) (node (node (node (node (node (lf 548871) (lf 117660227125306) (lf 548871) (lf 548871)) (lf 89464347826477860678582308) (lf 5839151123) (lf 3195163)) (node (lf 139273) (lf 33538661720085) (lf 68725718605853) (lf 3457353)) (node (lf 18143619768329) (lf 68723570860061) (lf 1876164) (lf 3539321)) (node (lf 6509830169) (lf 56630687883331) (lf 141303956054201) (lf 15435874311))) (node (node (node (lf 172037) (lf 138551887888456) (lf 172037) (lf 172037)) (lf 58827831861283) (lf 120960776315076) (lf 3408169)) (node (lf 5570256915) (lf 1396146674166186006) (lf 139103322218709) (lf 3539285)) (node (lf 10404224882845128286226) (lf 1135011022429847708) (lf 15503769766) (lf 10201636888)) (node (lf 11476967587) (lf 44535120453641) (lf 140754468700348) (lf 14362001425))) (node (node (node (lf 40134926082057) (lf 123159932829786) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 119311441764505) (lf 3506485)) (node (lf 86321931657363) (lf 8120639541) (lf 1843297) (lf 3440993)) (node (lf 6241394717) (lf 97322144410151951708749891) (lf 7181459499) (lf 15033475168)) (node (lf 99517413499043) (lf 1486246156249423938) (lf 3482023) (lf 119856968712216))) (node (node (node (lf 1417373) (lf 136354877866086) (lf 1417373) (lf 1417373)) (lf 3288703017) (lf 136903761928345) (lf 3375425)) (node (lf 47830433718291) (lf 1531963) (lf 6913024067) (lf 3342701)) (node (lf 2214846487) (lf 97926681115943859833552900) (lf 201217742258222) (lf 12080021511)) (node (lf 6912598055) (lf 1712209) (lf 3293455) (lf 128654135607336)))) (node (node (node (node (lf 1204357) (lf 126456320278586) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 1744981) (lf 3211553)) (node (lf 1187977) (lf 11363464594523139899412) (lf 68725987057741) (lf 3195211)) (node (lf 10330428900450345598984) (lf 8389107757) (lf 15369535652) (lf 3391869)) (node (lf 725166411895472272) (lf 127007083520195) (lf 16711876792) (lf 16643981319))) (node (node (node (lf 1220741) (lf 125358553464916) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 120960574849172) (lf 3244331)) (node (lf 84672462880915) (lf 466997) (lf 139103053717709) (lf 3473751)) (node (lf 120407060603027) (lf 4094042145) (lf 66527500755017) (lf 12080685108)) (node (lf 29139809902627) (lf 12101532530700077023240) (lf 17249018081) (lf 15033573472))) (node (node (node (lf 110512261243017) (lf 136354072559706) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 136903762043081) (lf 3424567)) (node (lf 117108525670547) (lf 3825541145) (lf 1585320401323032608) (lf 3309923)) (node (lf 10805813403) (lf 1613893) (lf 7181475917) (lf 15436128358)) (node (lf 125905692598437) (lf 630859) (lf 3178761) (lf 128653061865496))) (node (node (node (lf 253969) (lf 138555109113976) (lf 253969) (lf 253969)) (lf 797232803100295312) (lf 6241869851) (lf 3522881)) (node (lf 5838725143) (lf 11584825526706189451290) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 253975) (lf 125908377182403) (lf 17181573296) (lf 13422362631)) (node (lf 127005338443943) (lf 14027448521) (lf 3227925) (lf 109963242962996)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 101716705222821) (lf 1531274456545771588) (lf 3457315)) (node (lf 1204243) (lf 103366442524836) (lf 105180088500219139439820828) (lf 3342673)) (node (lf 6789122479188201341064) (lf 103916399665325) (lf 6913024039) (lf 3539325)) (node (lf 2617548835) (lf 127007486173379) (lf 2072763) (lf 10200743953))) (node (node (node (lf 73735) (lf 138552693194836) (lf 73735) (lf 73735)) (lf 368683) (lf 14497276102) (lf 3211569)) (node (lf 46732801122323) (lf 466985) (lf 6510305367) (lf 3440987)) (node (lf 981871590655615122) (lf 175925618933792) (lf 66527500738601) (lf 13422862408)) (node (lf 55528894308389) (lf 119311039013061) (lf 3195139) (lf 16643981329))) (node (node (node (lf 237585) (lf 128657893703776) (lf 237585) (lf 237585)) (lf 385067) (lf 136904298930389) (lf 3359035)) (node (lf 117110136316053) (lf 101716973658265) (lf 1153045214430691488) (lf 3457381)) (node (lf 10805813397) (lf 46734412128323) (lf 8389435469) (lf 16644087928)) (node (lf 8412490009117514285188) (lf 630853) (lf 3244301) (lf 102265856147496))) (node (node (lf 1215997190170869766) (lf 3557187603) (lf 120960977551514) (lf 3195205)) (node (lf 118208171548823) (lf 4094124085) (lf 6778806341) (lf 3539315)) (node (lf 12819095703) (lf 125908377247941) (lf 679987) (lf 14362001415)) (node (lf 1384489) (lf 15101206729) (lf 3227927) (lf 123157382692916)))) (node (node (node (node (lf 1597603) (lf 125357748158536) (lf 1597603) (lf 1597603)) (lf 828755251310133384) (lf 1531274456545656852) (lf 3227941)) (node (lf 5570207763) (lf 846777897163456660) (lf 123709890977949) (lf 3391829)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 1892518) (lf 1089543)) (node (lf 3422871587) (lf 8486430125394151096454) (lf 138554170359994) (lf 12080783412))) (node (node (node (lf 1122439) (lf 126458199326806) (lf 1122439) (lf 1122439)) (lf 4094009381) (lf 14430027926) (lf 3375413)) (node (lf 46732801187861) (lf 8120639529) (lf 745559) (lf 3244383)) (node (lf 4093878299) (lf 5033730115) (lf 876643) (lf 14362386518)) (node (lf 88255274414894044026257412) (lf 972888033719779464) (lf 3326211) (lf 102264782405656))) (node (node (node (lf 630813) (lf 128658162139236) (lf 630813) (lf 630813)) (lf 11745452199) (lf 136903762026649) (lf 3522875)) (node (lf 7822230220957683957892) (lf 101716906541208) (lf 7181475939) (lf 3506535)) (node (lf 14832345237) (lf 55531042054213) (lf 876647) (lf 10200743943)) (node (lf 3154452519) (lf 14027432133) (lf 3162383) (lf 119858042454056))) (node (node (lf 1433759) (lf 3959840787) (lf 51133398294605) (lf 3342663)) (node (lf 963857191810515078) (lf 33539064504365) (lf 7047258149) (lf 3424633)) (node (lf 6509830175) (lf 1630279) (lf 206716307046456) (lf 15033171975)) (node (lf 57727649128487) (lf 5704933443) (lf 3424537) (lf 136351522422836))))) (node (node (node (node (node (lf 286739) (lf 119859250413626) (lf 286739) (lf 286739)) (lf 89464347826474012186542088) (lf 6107586627) (lf 3244315)) (node (lf 270353) (lf 11363464596172608782372) (lf 53332555767885) (lf 3490121)) (node (lf 18143619751945) (lf 4094074925) (lf 1876132) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 12027736550504384708614) (lf 17181909208) (lf 15436144742))) (node (node (node (lf 303109) (lf 117661971955796) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 990910679573102740) (lf 3424553)) (node (lf 10134659219) (lf 170428060712982) (lf 123709890928797) (lf 3359063)) (node (lf 10404368998033204142098) (lf 12819316910) (lf 66527500755045) (lf 11274616837)) (node (lf 11476983971) (lf 12101532530700077023300) (lf 17249050873) (lf 14630469649))) (node (node (node (lf 79790579942186610048679940) (lf 125358956118106) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992683) (lf 123709622509769) (lf 3522869)) (node (lf 99516071190675) (lf 31339638497305) (lf 6510321745) (lf 3490145)) (node (lf 4093878293) (lf 13356277955) (lf 7181459499) (lf 15301640197)) (node (lf 125905692565667) (lf 1486246157188956235) (lf 3514795) (lf 123155503644696))) (node (node (node (lf 1679517) (lf 138553901154406) (lf 1679517) (lf 1679517)) (lf 11215841098488869093392) (lf 8265118743802991411352) (lf 3408193)) (node (lf 2080579607) (lf 1414163272303001642) (lf 6913024035) (lf 3285391)) (node (lf 270367) (lf 117111478853827) (lf 2097360) (lf 12080701492)) (node (lf 88859811084653856798556166) (lf 53331750395977) (lf 3326223) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 128655343566906) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 51132995624981) (lf 3277089)) (node (lf 1319057) (lf 11363464596172608667668) (lf 68725987057693) (lf 3244363)) (node (lf 10330428900450345582600) (lf 8389107741) (lf 1892455) (lf 3416479)) (node (lf 1008894837821505680) (lf 118211393167559) (lf 140754200232120) (lf 16644104312))) (node (node (node (lf 1351813) (lf 126458065109076) (lf 1351813) (lf 1351813)) (lf 3288703019) (lf 990910679573102740) (lf 3260715)) (node (lf 1220629) (lf 3825639465) (lf 139103053717661) (lf 3490135)) (node (lf 102815008776339) (lf 175925887434800) (lf 66527500754985) (lf 12482723845)) (node (lf 55528088969251) (lf 12101532530700077006856) (lf 141304157634784) (lf 15301640209))) (node (node (node (lf 6198790635083801870468) (lf 138553095848026) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 846773498580123812) (lf 119311441666201) (lf 3473719)) (node (lf 117110136283283) (lf 8120639529) (lf 141302345474257) (lf 3375461)) (node (lf 10537361557) (lf 42336097181763) (lf 7181475885) (lf 15704342533)) (node (lf 125906229469349) (lf 5436448837) (lf 3227913) (lf 136349643374616))) (node (node (lf 385041) (lf 434227) (lf 51133398278171) (lf 3547567)) (node (lf 84023517438318590189256710) (lf 1414162721943142426) (lf 1876069) (lf 3391859)) (node (lf 10805829787) (lf 117111747322053) (lf 17181573296) (lf 13422878792)) (node (lf 127005338427555) (lf 15101206735) (lf 3277077) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 117661166649416) (lf 1597575) (lf 1597575)) (lf 101716705222793) (lf 1531274456545771540) (lf 3522851)) (node (lf 1543675923) (lf 103366442524820) (lf 105181121531399715726917660) (lf 3162451)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 6912794663) (lf 3383707)) (node (lf 2885984291) (lf 127008023044291) (lf 1925339) (lf 10201735192))) (node (node (node (lf 188423) (lf 119861129461846) (lf 188423) (lf 188423)) (lf 3288703013) (lf 14497276054) (lf 3244337)) (node (lf 29139004497941) (lf 466969) (lf 794715) (lf 3277149)) (node (lf 1286173) (lf 1441184869865881632) (lf 57731139051561) (lf 14227767301)) (node (lf 55528894341157) (lf 114912455598217) (lf 3219847) (lf 16912449553))) (node (node (node (lf 368657) (lf 136354475212896) (lf 368657) (lf 368657)) (lf 385063) (lf 123709622493337) (lf 3391803)) (node (lf 117110136348821) (lf 136901614280873) (lf 1153045214430625952) (lf 3359079)) (node (lf 12684894365) (lf 55531042021443) (lf 8389435437) (lf 16912449541)) (node (lf 1368103) (lf 761933) (lf 3260685) (lf 109962437656616))) (node (node (lf 1302663) (lf 483379) (lf 1810525) (lf 3227973)) (node (lf 118208171532435) (lf 4094124077) (lf 6778806309) (lf 3252619)) (node (lf 855771900802187414) (lf 7822338331541218279556) (lf 203416228479026) (lf 14362402902)) (node (lf 26940786663461) (lf 8265082710607389065360) (lf 3277079) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 126457259802696) (lf 873787397950718084) (lf 873787397950718084)) (lf 828759099802173576) (lf 121510599237781) (lf 3309861)) (node (lf 1812127763) (lf 3422871575) (lf 139103053766869) (lf 3424597)) (node (lf 1269787) (lf 851282596235411612) (lf 15503769766) (lf 139269)) (node (lf 6644129827) (lf 8486466157489704943750) (lf 2072701) (lf 12482723857))) (node (node (node (lf 1237127) (lf 128657222615126) (lf 1237127) (lf 1237127)) (lf 368677) (lf 123709622509781) (lf 3391797)) (node (lf 83417800140907063963435012) (lf 8120639513) (lf 745503) (lf 3318163)) (node (lf 6241361947) (lf 5570601027) (lf 876619) (lf 14630469637)) (node (lf 95119098552483) (lf 972891882211819656) (lf 3350935) (lf 109961363914776))) (node (node (node (lf 630829) (lf 136354743648356) (lf 630829) (lf 630829)) (lf 12819226791) (lf 136904298930377) (lf 3178813)) (node (lf 7822230220957885309060) (lf 136351858458792) (lf 6778806339) (lf 3539303)) (node (lf 14832607389) (lf 55531042086981) (lf 7181492271) (lf 10201653272)) (node (lf 56628003282983) (lf 14832738501) (lf 3211535) (lf 123156577386536))) (node (node (lf 1695903) (lf 1482805) (lf 68725718605909) (lf 3375433)) (node (lf 1253401) (lf 33539064504349) (lf 57731139018789) (lf 3449251)) (node (lf 2214830105) (lf 47833655337027) (lf 25233924152) (lf 15033491552)) (node (lf 26940786647049) (lf 5704933395) (lf 3490073) (lf 138550545711156))))) (node (node (node (node (node (lf 548883) (lf 123157785346106) (lf 548883) (lf 548883)) (lf 89464347826477860678582280) (lf 6107586579) (lf 3277083)) (node (lf 401425) (lf 11363464596172608782356) (lf 68725987057749) (lf 3539273)) (node (lf 10330428900450345598996) (lf 4094074909) (lf 15369535652) (lf 3219847)) (node (lf 123705863954585) (lf 113812943986883) (lf 17181909176) (lf 15704342535))) (node (node (node (lf 565253) (lf 119860995244116) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 120960776315028) (lf 3457321)) (node (lf 10403094675) (lf 170427658059798) (lf 139103322218701) (lf 3408215)) (node (lf 87421711769747) (lf 12819316894) (lf 57731273498697) (lf 11275378728)) (node (lf 93469629776035) (lf 12101424440460528091144) (lf 141304224751841) (lf 14630920282))) (node (node (node (lf 79791760533807327459983364) (lf 126458467762266) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 136904298930391) (lf 3359031)) (node (lf 117108257235091) (lf 66524279119913) (lf 6510321697) (lf 3514795)) (node (lf 6241361941) (lf 13624713411) (lf 15772237994) (lf 15301910628)) (node (lf 125906229436579) (lf 981897982156300482) (lf 3547567) (lf 125354526933016))) (node (node (node (lf 1679533) (lf 136355146301546) (lf 1679533) (lf 1679533)) (lf 11879702697) (lf 1794139) (lf 3440961)) (node (lf 5838675991) (lf 1414163272303001626) (lf 7181459523) (lf 3309935)) (node (lf 2080595991) (lf 125907571876035) (lf 2097328) (lf 12482723847)) (node (lf 96218610196643) (lf 1513254010118275088) (lf 3178773) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 136351925076026) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 46734814781461) (lf 3326241)) (node (lf 1450129) (lf 103916265447573) (lf 68725718556749) (lf 3178833)) (node (lf 101715094462613) (lf 68723570810909) (lf 7047274595) (lf 3441021)) (node (lf 1008894837687255184) (lf 127007486189767) (lf 2072811) (lf 16912449543))) (node (node (node (lf 1613957) (lf 128657088397396) (lf 1613957) (lf 1613957)) (lf 3020251173) (lf 1761367) (lf 3309867)) (node (lf 29138736029715) (lf 3825639449) (lf 9298167940976811278492) (lf 3539287)) (node (lf 120407194820755) (lf 175925887434784) (lf 57731273269289) (lf 12483338298)) (node (lf 55528894275619) (lf 114912455614661) (lf 3162371) (lf 15435874321))) (node (node (node (lf 7379382255801213173892) (lf 125359358771296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 136903762043033) (lf 3506487)) (node (lf 99516339658901) (lf 8120639513) (lf 1153045214430691536) (lf 3391845)) (node (lf 12684861595) (lf 46734143692867) (lf 8389484621) (lf 15704563818)) (node (lf 125906229502117) (lf 663629) (lf 3178765) (lf 138548666662936))) (node (node (lf 385031) (lf 3959857203) (lf 6107586587) (lf 3359043)) (node (lf 87421443301523) (lf 855787295844155546) (lf 7047258211) (lf 3424627)) (node (lf 10805829783) (lf 125907840344261) (lf 811091) (lf 14227767303)) (node (lf 783718705347707014) (lf 123709085556937) (lf 3162391) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 119860189937736) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 1531270608053633044) (lf 3178789)) (node (lf 1812111379) (lf 101167217803412) (lf 123709890978005) (lf 3227987)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 13208337187768711561254) (lf 57349)) (node (lf 3422855203) (lf 127008023109831) (lf 1925307) (lf 11274616849))) (node (node (node (lf 319495) (lf 123159664394326) (lf 319495) (lf 319495)) (lf 4094042157) (lf 118761685827734) (lf 3260721)) (node (lf 46731190542357) (lf 991289) (lf 794711) (lf 3342685)) (node (lf 2214830107) (lf 1597507) (lf 66527500509225) (lf 14228168788)) (node (lf 88253503491431971867082756) (lf 972891882211819716) (lf 3227907) (lf 92369177608216))) (node (node (node (lf 630801) (lf 138553498501216) (lf 630801) (lf 630801)) (lf 11879702699) (lf 136903762026697) (lf 3440955)) (node (lf 6641530511650192507012) (lf 136901614280857) (lf 1153045214162190496) (lf 3424615)) (node (lf 14832378013) (lf 46734412161093) (lf 1639368545190641708) (lf 16912523388)) (node (lf 2751782947) (lf 14027432139) (lf 3293453) (lf 116559507521576))) (node (node (lf 1433735) (lf 417827) (lf 53332555817045) (lf 3342661)) (node (lf 711652314142883974) (lf 4094124061) (lf 55531981545509) (lf 3375481)) (node (lf 1318945) (lf 8412634141899923931268) (lf 2039929) (lf 14630469639)) (node (lf 22542605918217) (lf 5839167571) (lf 3375385) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 128656283091016) (lf 1089541) (lf 1089541)) (lf 828759099802157192) (lf 119311307415701) (lf 3162407)) (node (lf 3422740499) (lf 170428060811302) (lf 121510733455517) (lf 3473749)) (node (lf 50031738740763) (lf 1135011022429913260) (lf 15503769766) (lf 1089553)) (node (lf 87650737709102135901454371) (lf 1646665) (lf 8389369917) (lf 13422362641))) (node (node (node (lf 1368199) (lf 136353804124246) (lf 1368199) (lf 1368199)) (lf 499757) (lf 119311441764553) (lf 3424565)) (node (lf 83418980732527781374738436) (lf 3825639465) (lf 712735) (lf 3342687)) (node (lf 2214830101) (lf 6644342851) (lf 876587) (lf 14630821978)) (node (lf 99517145063587) (lf 972891882211803272) (lf 3416479) (lf 116558433779736))) (node (node (node (lf 9887797121271134814212) (lf 138553766936676) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450033) (lf 123709622395033) (lf 3277117)) (node (lf 1237015) (lf 136351858458776) (lf 6778806307) (lf 3195245)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 876591) (lf 11274616839)) (node (lf 6912548903) (lf 14027448519) (lf 3244303) (lf 125355600674856))) (node (node (lf 1695919) (lf 33538661834773) (lf 51133398294557) (lf 3408201)) (node (lf 18143619768341) (lf 68723570860085) (lf 6778560549) (lf 3473785)) (node (lf 53328528777241) (lf 56629748359235) (lf 206716307046456) (lf 15301640199)) (node (lf 57727649128485) (lf 6107619411) (lf 3522841) (lf 109963645616186))))))
set_option maxRecDepth 524288 in
private def p2457713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16024f4c1e90a35279e48989090af51c2e37c870d0e1625f24f2c57913c7255420948e1839a141a350c6a111c20a1a4f0c6f90afd1bee37d82a08bbf177c03949df870210c2362c6c70d89277606f82a0927f24fc14249db85fe16822dfc5bf0e152766048808f0ad1275e2d081b30e26191414248e781be239a4eac26d0509273e05689ce93a70b8414b49d185ba034c17049cf869610a24e6c44f1271272e1c8844b07792726225858a938f02e414445c98b921bac13685748c971bf432546d78dfa1b5a4e2c1b3050a236c45449c3817223b64768414938302b420c49bf859e15f237dc6ad0d8e193a2e0c5c10df526f60d9828c9377252c37b49b98a6e15fa4dbc26d050d26d61fb8412936723ec150495f8a62257c45449b185aa161a4d7c3f7082921d62ba88750afd19ae19785c78b8e19aa4d6c18300860b2c08649ab84ea0a824d4c5250af1269e2998578934b034c14c49a386a20df41d449a183060cba4cfc3fb07fa222a4cec57f1337221415049998b4a161a4cbc10b0c8f191c38a85f6932b10c41d08108932705f405a81068b671c1c2d9488f911e01ca4c8c37b0861263e0738430931b09b4150498b816a0a1a48ac0b912292626179832e930f0b0c13782f30509173e2e7805e92170c24161890a930b24242be498387ee260605c84148b630b242be45af8b6216ba4bfc57901721c04474841492fb0c242d0497b81720a1a344c0730ac6178c35e86e686431c14344431f8642018c18f497987b6140a0f6c1ed0a3525de1cb851892eb0f741ba4973872a14624b8c9711032111c40a49718896117441b437987ba0de24b7c02d005e1ccc29a896d8a0e1d1a4b5c2c512d3010c086496792ce207429a87e092cf149c29487d492cb164425a884a92c7117c26b486f86e211644374961858615f24afc8a50af125760e085048b7f16fc37c886c92b70adc2bd46838dd21a0a4acc36b0a05255e0e38504926f24dc3a6495591be1be24a8c1d50a3525261b8842892730b5c2c445c58ea217144a889428b8b1d444a885fd0e42252439489550e720094011826d0512190c2e286a10b0a116c49c49558bfa1c844a9c44f0b0925463a88951096e16ac3a049518ea21ce42fe8721089e2502469c30911a5253e012802103be14bc10246a98dfa1aa24a6c2d70b0d252e38a86a4929325242fe872105ae162c23084b70e81252639c85fd0e42243e16b88f9889e162a468c8d10e9117f607385fc91a323443a248f1804a008c13688f08e3b128c2d146b98e0a1ae234dc0270046243a2fec8f901ca037c3a882bd0e72009c01180210afa1bdc37c87010b9216fc2e286470d3617f408681830e82252421e8735082e22fc2b9871d0e2e0a7c26082550bcb1afc2dec0730b7a17924a4c4350e7123e607388f8928f0bfc17348f9856a23e24a1c2a90b0d24c6498841a91f31ce44a184410e6a111c47c87409287250c2c248f9804e008c0108183021a17e42df869b11f125161a2839a92871ce401380230042250c22384410e821cd40c1810d0bf216fc34d841b090e16943aa49438e72250606f84348c4b1bf4312493f90ee1682468c027004a234243bc8770c7d24f643b869c9277136428b4939922e1cd249bc5490e8924d61c885189267097404049318d3a132c2e0c5c10d8524be332863d8e1a18f2496c52b0afd24ae1f9856c8d9f1c34367462191061882494c701124f1b1c2fe4925872210e2491c36d0845248632387150cc5247e2e086fa8c031c14300491d8df61bf4333491b896a246603981250bba180e3838602922f009c011891587ee105a489c2f90b41189e32082050b87170c31349118aea18ec38a86ea921f121c20d490b921615f2486c57f12171684484c6f9120f1c34385490588f216fc38585a0920711042c549018882162245fc027004622fa47fc4410b0923f6225858491f7220c31d48f9883611dc243873d0b221d5245dc8bb0409233e4678626919b233432348f7887a10d247ac2f305c923ce2ee856100e519162e3864491db23b434d48f1851223be31e88ed8b7e23ae37c857c91d3171435048e786f610da369c4170da61ba434f48e58512238e35088e18d8e190a46fc70d0d35237616a858a91b7227432048d9839a141246bc37b0875235636a86f691a711e42d048d189b21402467c6e90dfd23362e488cb8dee15f2464c2e50ca7172432948c784de23160128023051122f61c888bc917722ec31346858b8a1a12461c4570b0919e637a8678918313842ba48bf87f2105a45ec43f086d22ee2e186ff0afd22e62bf88a3914618f245bc3f90e6922d622388b38b561612458c3910a3d22be303862d8dca18b2456c26f05fe0a12455c26d055a077c14485170c761b5638a86d491530d6c28048a7888210d2452c6cf11471c3437c48a18f8a02e43f9489f8c9a1b6637486d8913b170c369489b81ce0a8244cc1df053d225e2df863d050d22562df869b0829224e0598414912318ec1434889801206d4444488f8bba16d602f85b50ba116be2d78008911b02ec445c0091113017c2d787050b9d221e14f88858dee220e38a86469103176c382868e90ff0e44219487d86b620620f1c1e103c621ee00480730b661c1c2ee48798bba01ca43bc5c10e1d21d637587150ded21ce0d4850890e30dc4281486f81a610a2436c2b70af9) (q (ReplayFast.packedGroup 6 0x6cc299857b0df21b3c31e86950a020a14144809b0a96153419e82fd0812173a533c1b3139d299629b881a939f1b3c31e8501139e0a220cfc77114ae299c3bd88570e821ea43ee884310aa1fcc2c782c7097a214c53289f7033e2142532c855058e206429b8a650af5299e52b84b50fb61fc442582c70afa299637c863d14c214120cfc52d0af61be40cf86fe94c7139c0eec4050d29067e13784e10d2a101c20281d90aba177c2db82230356067a0ecc1dd03b221ea530c1a9130d297e1a5850294bb25e40484a5b85f629660d8828494af23fc3b84873869621ca52ac1ef14a706842824a51817211dc20a4a4f83521412526c125017e292e2f5860494930f8c2b24a47858e15f2522c58f1091290e38688a312c1284e1ea85ce941f09b434a47a78f4e005400880130d59282613a8694938b09bc34a45f38be6177a4b2c4db0f23163c4294009801219ea3c6c26f11be18f434a828913f6137426f80bb01660bec2d785cf0f1312143c2c35d08251e0643c85e901791df62be877985760ac43e8470d85e61c323b8c77110861dd625d88368ee312d425b88348edb259442a4769857a0aec3db476585a2010c1044761808200f421b475d805a283a3acc80b04ea0b92045c02d00560a5a028c08b00a11d5e15982b50f6d1d2e07387c28e7f1c6425784228e3310a40ad84228e0b068c3824715836622b20e9c297052a092c0e9470d84de0afc0d982848e0f115c2c547058486074237ec2750566077c14f89210659007639d801c8deb1cdc37e46f38eae1bd2378c7430de51bbe3a986f08dd71d3c37746e98e661baa372c72b0dd11b7e39186e48d971d2c36f46c78e8e1b2a35ec7270d8d1ac639786bc8d5b1cfc35846618e3e1ab201dc029007500c638d80308103007c330405180520142026c0290099013e014804e808f020c023404581060112024c0830091011e0198046808b00cc02240498066012200ac0150101004e009808080230044040401d8eea007237ec77100391bd63c8801c8de71df400e46f18f1a0072377c78900391bae3b6801c8dd31d9400e46e58eba007236fc78500391b2e3c0801c8d8f1d8400e46bd8ed20072358c77900391ab63ac801c80ef01dc00e407580ea0072020c041003900fe01f801c807700ec00e403180620072330c719003901e603c801c807b00f400e405f8cc2017a004c6610011183e330860e80e71af403945d58dca17522ddc6e50b7516e637285b88c6f1b9431b45e38dea178a2dbc6f50b6d186e37a861a8be71bd42f945eb8dea17aa2e6c6f50b991a5e38386de8d171c1c34546298e0e18a230cc7070c3117a638385e888131c14204461f8e0a187a2f7c7050bdd184e37e86128d2b1c3450445e18e1a1782336c70d0d61195638686548c231c5430843438e2a0d0a2ecc66d0bb1196e336865a8bff19b42ff466f8d8e1ab20cfc6e9033d15d637985748c2b1bc42ba46138dde15d2308c6eb0ae913ae36584ea88131a5420445e38d2e10221a1c66f0685067e309819e8bc318440cf45d98c2a067a039c5e300e517562f0807280bf176402f45d38ba6017a2ddc5d500bd00262dd80088b7316e400445b78b6e00224c9c5351389078e01b81e292eb15f442a44ad808212b24a2c4d9142523c6160899287eb0ac447840ed806a03b2132c08704c906160428184817f008c05f40c1804603020ddc025037506de01281b6837300940dc41e5806e07921c2c03907090d86013836086bf009c1af40478042011a022c02100890fa604483e887cf02241f340498042012205ec02301790e760208944873700bc4ba4379805e0de21ccc041073909ae0208398831701041cd405180760142048c09107e9035e01580d681b300ac06c408f811e09aa046c08d0315013601d804c831f02340c7404f8076013a07bc03d01ed03e601e80f883df00fc0f740fb807a03ea1bac02f06e9037601580dc831b02340c641f1807e07c21bbc02f06ed074e01681d283a300b40e840db8056036a4ffc3d913fd264615282a103aa15cc290c9910a4123060c182c1065d1bb638686ed11812906157889a947f247c2be463f850a177637e863e8ba328e403985dd0e0e17442a8854f00bd28f61ff88249477051c2d045db8bb601ca1b1c3ab075a0ce41b14a39891a28de18785a0946b095414f4a1f8a92287a519c0b5061e0a1a518c147050d175e02f86bd0bad28be23c8826945b097c10f45b38b66002233ac6f50ce928ae127829e945302b414346738e0e19ca06dc0a7029a036a513c37b0a3928961d885029447118c2c54a218a9220ba440c88100e5287e2cb882e943b0d9c2814a1b87fe209a50cc36f0a05285e13a82e68df7039c37d898e864f05cc4534325864e01ec19244ad87320f7c2b444a9895a12ac03444a7894e12a40344a1580ca019c18e4a138a4a15ec46a851694230be44064a0f805e141a506c2b3141709d414f4a098dda15d2499c03f1265281e015802f08512816124831c940711042134a0189b2136c43045db8e0a176a4ffc347079127f6015802f085527ee13782848d4b1c54352843093f324f4209469d8dfa1a72368c6fd0da117ee37e85fa93eb09b44be82ab13e91a0637e868093ef10fc43f49f58e1e192c15049f384da0ac44cd46518cda19424f8c35b083527be36c86aa93db277421a49eb923e) (ReplayFast.packedGroup 6 0xd4c43c419f833e0bec5564ab589b61fe2559c0b702192ac61ad896b13c92ab62c887fc9543176c43c8a75154225ac4764aa1816e02c41a9c5cf06a616ca54ec4df09ba16ca17dc19f05f61d962c888568a47156c42943d1857e0bcc137863b0c8618f432988e90cca0b9c172832f065a05a4129813704c6176c43c85bd0c12173c30186bf030a049426080b9080626bc1e8841685f7067c2918a9d0fce2a843e780b9058a1d543da878f04de0bec143863b0c86194c4748765035606c425c8aad10f2094c1724aad94ea26044b5c3fb07fa16ca3b2c0b904de0b142338aad10d60bec1438643124e18ec32987b50f1e0b9c17284b702d2094c42088790c061d944b581071046037c22584348ecb05a40bf84c7024a0ff43b242fb85f606cc527885e951b2a3420b42fb858a02e413782890c8623a431d888305f60bf43aa87b50f1e12e4150829f146a03840eb8aaf8bb621e42ef85b70b9e29d41a94aad81720b143da878f04de119c2d886f9050718f41418288955706941134aa18fce0ab43f38467154221ac4a98aa2955318f425b8841154f113c552c64913d92a8e25b884095431ed43c78a9f8afa1be431e8283130d2a762c8819e95370bcc5424a958106021c10448e586b614d4209856f115116e61288255040513ae129888e867f15f437c88df15290a0e2be84b90df218f4541865511be06ac012826f0b72195446f81b1035606cc012826f090a29d447285d710f21a542af856104a613ac19f82e50506105a2dcca930b720fec2098a99867e1a522dcc5b90b6e181c2ef8125152f094c1764a958bb6177c43c85cf14ea0d4c2db8a9387fa02cc476435387f60d4c2094a8f84de1e2c3d98a8f0c76220c32982a1152317cc04e82e6951f09bc541828701661e2c3d985f3151e19222f9c2a1146a17cc0764a8f8caa0b9c52682e4951b0d2c2844a8b89b620f2544c4630b092a1e1fd84e70c252a1605c88c1125f24bc1434a8384de0bf453dc0bb050d148e0cf8a7b0b22148a53fc015002200fa291c86b0fce20cc25b8101908229fc3f3886b096e12e4163857d0df218f453786f711061bfc341865504de040417e81f7850e04e41734101908218f43f3886b058e1d543da878f106607dc14482a1053e28d404a81d503be21e443285e90b6a27dc29180bf10460dec0808a8283ef1f9c43582c70eaa1ed43c7829f146a07540ef81f710f221942da89f70a46208c1bd8a8387ca0eaa540c043075929fe296853710ca27dc4114a7d8df21c0c31e86550b8e291613782f3148922e60d98533117227ea53dc19f0b2220cc25b88ff108129e609c8a4d84a62462522c28705ce0cb4460832f012e04dc13080bf0bd6177a3c6c0971499067e0cf834194e21fca0cfc19f0682215c3ee878d10aa0b1c47788290fba210c16383f9148a23b442184bd10521f7416383f9016629e253bc4bd14c629da53cc7a90e821dec137857d0df2237c34a8413067e1e4453bc4e90b66157c43c4a458fba29bc3d487410ef611ec23f85b5097a29124b2c47b0f091e360cf83411052210c1fc87dd10ae1dc43c68965109e254c3e280b914ee190c4748a5f082d29de1378a4f051129162c788790abe214a4b2c7dd04de1c3431d89650c211e3615482c50b12113c3e2434184de067c3b88a6b06820b1c25a84b9104e1cf43bb87a5109a15f437c88df0c7a291443c85df0f1a1a545378a750826105419f80b30b6e06644c34a75891212142da4a6f858e296e1378a5a8f1b209c3bb873d07f60ff42db81ab130d19ce144840f8ade103c280434186820e9e25a884c868309bc21784b50972209c39e87770f4a212c3c68a4510f2177c2ed86730cf2254c3e182c5017229bc53a8765130206c434c869f0d4618443418645050e0bf42e785850896205c021835707ca0eb41d3852f06820e1253ac0b9058a09bc2638489090a173c17d81b1051a18ec321861111d2249c20b896b067e0d82537c4b9096a09bc1fd83fd14de1ddc39e85b30356180c3d2826f058a02e414485850c76190c225865311d2249c40b841b12d60d5c0bf85b5024a0bec50b4a458abe2912537c7a50eee1cf4263840d091212144728a7714f523960d581b1133d1e3625a87a50eee1cf425c826f036623943c687650f86113c2c482a90e1a0bcc31d88830ca618441508a3505ce137426f8879013a16ca3c6c8e5036612d43d287770e7a131c53787c3089e1624154878d0cca2622537c1b30f4a1ddc39e82c501721e342fc8a7491cb12d41378a7911ca1f0c2278589086a0aa453748e583660b1405c82890c8623a420d835b11c929e6263840d14f229ee4a987c294f306cc53bc2c50512190c4938a7592d6239647e88168ecb0b1405c88e5130117861fd83fd0b5d102649a897714ba15920cfc771033e10243bd88570e821ea43ee8843109e1fcc0d9826f11fe215416385330af61be437f863d0b8627ec17e82fb0b1e214c26d89cf097a110c21f854b0f8a20642e985cf0eca178412785da94e7037c4534409881229c625a87f0880f101c2db4409881229c22acc55900be1b8a538c4b5148a2132537c0df13661c32536c339070910262048a6b896a1f6a2f0c4db04de1a5453184070b6e06bc11185e08813067c3b88409096a23fc4254a698f5e1e0c447440984de102c21782c7096a211439e87a509b6))) (q (q (ReplayFast.packedGroup 6 0xa240c9896a8b8312e42e082c515421e843b7883114fa16c2550c2c511dd170625c85c10f421dbc4188a9f858e29f42be45c18b8212dc25c8467151f2a7c15682f3151d2a7e1378a470dee220c4f68a9b806a00dc15349ed858e2a7a4c5c26f05fa262a477c26f15350a0e05c82c5097209bc2d888ef0df201bc14149538112021404184cb021a17ec36148ef81720b1413785b1033e1be438088df0c7a249c463828903562a8401a80330211170604480850f66132c2e08a468efb0b1c2be88a31505067e163877c8007000c0cf834086030c0411982e4833f000c0cf88ef0fda254c3f984b711fe1fba4a9c0030ff6067c47787ed0fe627b43e882d10afa1bfc2e186f90caa119c3cc87630e5212e425b87ef12a6122c2468ad910f2180c2da830104660ba617282e904f6049256cc2d10ac22b6c3fb853713ee1faa4a9c4b70fde12e43e882d10afa1bfc2e186f9120e1e643b187290b420c041818ad912a62b6e128856104aa1fdc10389f700861faa4f6c7b90ff623bc3f687f3096e1fbc221877904ea15f437b888313d92b6629985370fea21c43f548878a5a077c443857a91df0d044778ac585661f42477c7f3090e1e643b187290fa22b143fd88ef0e1e241c34e864b096e1fbc25c8ac90f7209d41508a0b154a28d407081d7089621e42ef896b0b6e1fac1a7841295a70be44d04ac9889e1e6e13a8aa48dcb1e6c008801500261b92477c7f3090e168418183010fe612e43cc87630e5223bc4a94ac58fe629ae243857d0df2295e483891291df157c477495390f216d42a788ef8b2a1fe2001c00312a60ab44774a2f890e28ba477c00311de254e53587dc91df000c0cf88ef12a62b1452b8828958b210c13782ff08fa276c38785dd050e02e4562877092a7210c42a8ac90e1e247c2bd852d0a6e254c3b84ac985fe09bc4ed857d0df2195423582e692a7206449a885091df000c0cf84b50e7a1e94477857d109612d43d287770e7a07dc4a98ad70f85254e25a84b712a620d248cc1570235059e0b3809d02490d4e26c85290a01000e1a98467033e000c3ee82ad11931ea43a0877b04de0bfc464870f0e121774329828705ce04e404b8ac302d22462553c6030249232613782ff13b60f5446484eb027a051c1738a5b850e178e2ee865689d7124c2dd86b480070d4c233819f00061f5c2f184ea9203004c35e45e3855212dc3ec877912021f92275c1f70ebe1e5c13782ff097213ac38787090bba194c14382e705ca025c52644eb896e1f6425c81f70ebe1c943cb82ff13b6122c275857d11fe1f92275c26f0df218f432a89fb05ca08f42754003855a000a2e2c0130ddd000e553846704de0bfc0fb8ac900021c3c38485dd0ca623144fd8a5b050e0b9c17284b70356025c12984b9024a181430385eb0c5a02fc11285450c26178c0018ad711fe1e8a000c9db08ea15dc13782ff096e171400087a30882280c55280ad112d17162e289b31189000625c82ff1192276c24581f704de2b4c2dd8001006a181c15081250c92195417341f784de0bfc0fb4ac988ce09bc17f8ac90e1e1c242ee891f0ca623144fd8a5b050e0b9c17284b70356025c12984b9024a181430385eb0c5a02fc11285450c26178c0018ad70b621eca564c46713b611d45648ad907ea1d4256cc8ef15a62b462be878a954f2b4451cc2ad04de0bfc55381f794721c3c38485dd0ca607da553c76f0f421cd4233826f096e2b4c56b8825120e2a9c3df4a33947221dc5194ad7897209bc17f8ad30e1e1c242ee8653050e0b9c56ac2e5015e2932569c4b905fe276c24588c90b6a175c43c86e104de0bfc2af825305ca155c32b85dd0e29232613788c895a31e8439a846710620b1c2be88ef84de0bfc37c89070c7a19544ed8a3905ce122c25c88ee959f02b42134acd8ab6218a565c0ad140517f6220845b0f81008601180210bfa0422564c26f05fe1ecc3d088b90f5a020c044857d0df21bfc31e8683050e02b4215834b06e21e7c29b83ac958f0dc42114abf86d6108a477c26f14b60a1c2dd80970c0e04923bec8ef14dd0d4e0cf83530fba1df455f82bf04de0bfc0b484bf05ce20dc32b85dd050e02e4562c9530f892afe3ee8abf055a2b0e13782ff04a60b9432b85dd13f61c54560c1a90a0a213a55fc7dd08ce1dec3a087a9055a25d255ec26f0e1e1c242ee86130ca60b9c172819d0a8a089402c81b1024a2aee059828a92eb09bc17f85d50bb6181c4ba89db091e12442e788c994b608cc464863a92eb09bc38787090bba194c55c82e68efb1f7413782ff10aa0b1c4ba86f90caa0b9429f859510a50d4e13782ff090e276c384865305ce0b9412983530ef92ade2a2822486a7121c4ed870909720bfc137865305ca094c173870f0bba1a7448384670d36224c1a987970ebe175443c8607024a02ec1458415032a25aa1a9c2ad06a52ab605d828a86a71a7444984b904a612dc2ee826f13f62a0c52d8287035602e41a98aa715591df625c848713b61c3c48f8ab70efa1f9255bc467156d2ae61378a83050e02cc0924ab7890e276c38785dd0d3a09bc17f869b156e0b1c3c587b310f2180c449812501760a2c20a81ab12d5224e1fe8892956f121c4ed870f0d3a1a6c48f85dd04de0bfc2be89fb1506296c143878b0f6606ac05982fa955b1dcc3d182fa86a71e4c3ad82fb8bb6) (ReplayFast.packedGroup 6 0xa2258dc8df0d2a13cc2094b1983be282c32685c30d06081c1d6825f07c615aa58bc04306b6199c34083ac962b137426f85ae95830d6c45482890ade2b022c4c2d90b112c4e2aa84dd09be222a588c2d70e452c3e08d811902de0632586c35d06aa222a585c6110e112c262c886ac960f10f4213437183be138c1b882a2960b034c14a4b0385e20a624f7c43113de145a580c1df01ce0e044c786af0ca20a9257fc38310f50c6e18c831b00d12bf61508afb8ca215d2528c3f914a12be61fb80b90d42105a57bc3f307790e661a2839895eb097c2b34897912e19223d5c57105091bc63d5801300221bc2444c1af11112bce26f82710d292bc6220843295df0bfc23e828711c610521bec40106fa10c2576c0af04e60a1a575c5330af52ba61b681fe95cf004c00a803c91730b1c45c4ae5805600bc2164ae38a5a15ea570c3730a052b7e0448083075a1e7a38ec5a90e392b7611282e495b702e42d8822f91460a1a112c195045e08920ccc199037107de0fb887895b3293c4564ad78cae14fe29f82e48cb7196c3894ad591d218524bdc2c112f52b261fb87d69587125c21345e58bca1302560c8e3082d2af622e85849577114c2c44ab983660812556c02b005e1cdc251842c95531144550c4a3084d2a7e01c8035086128e62c8877690ff1c34422476588a2125c563410f888a21fa001c0010fa21fcc51c8003096a12dc3f887ef021e2a7c489410f88ea121c3f684411406229c2198765021e162a54fc713120e171c54d87b905662b2254dc2cb15a52a5e2468a8f86061682001ca390b3a16b40014a7d84a209541034a778596060c1994a5b83be282a51cc0010ffa00044bac9750fe528ce2118a31868e0f641bb49758b2229c24a9c4e70aad23262da817b04c221e243bc183017d1e361fc841286e303a42db41ff887e108a080c09501d900061378003020200043bd87410f521f742d2885705fe0afc0ff882915861e341b8870f0e121c4c2ee86530b8e2a0c173832f02d20f46526818486e31d043d482bf0ef6276c23e83d10e1a2b0445641ff857e0bfc137840b1192119c3b88441086621dc1bd89db0e1e1c4c2ee86810b8e1c3414388ad065a213c05681ff03fa10a41a58371075220623c6c2ff04de0b143c6863b0c8a194c38982e713b605a423e8974833b067455b487784de11d42358a0305ce02b452d47918bba0a1a0fbc1b315762a72000c26f0f220bfc00087970ebe07dc3eb848713b61c3c38485dd0ca612d417382e502d2094c43c860305562ae20fbc0010f220bfc080826f096e1f6445380df05560a844fa8883098e198c19740018f22040400084b505fe09bc0fb84b9096e21dc24389db0e1e241c3258a9b12a61e4c3d1844f055a2a924a9c26f0e12194c172825305ce1c3c2ee8a3100e6175443c862f0c0e2af41fe896b024a06ac5564877896a28e441341f785fe09bc0fb84870f1a21dc4ed41f7858a07dc1378a33096a1cd43b78ad68f1b0b144bd41f78f42121c05c895280031e4417f810104de102c25a84b914ee0ab40fb80010e1e1c242ee8653050e1e341734a77896a0b1400082c514db1c4c2e38ad2948b241c5524a31804600941454765914e280c05287648cfb252c33e48ef858223ba3c8c7910fce12d45184791820209bc00187910b4a1e3c3da883305e60afc47787cf096a12dc4208aa9089e2a0c55286550b8126762ca8868870b010c54083ab069e0e124c5c44b10fd1e463c883a7000616940804791820216443da878f081609bc25b84b91082110445380df0f221f3c15682a1154a2aa444186550cc629123c8c4b90f6a1e3c233826f058a0bcc0cf87910cce19942ee865513162b5414347658882280c2118a4701ae0d1423980650b2a0f841e44101800604042ce85ac869b058c150428390ce136c42e419f85e62302080c26f0506040442b87dd10aa0b1c0cf87c50eca1dc4221834d13ee10d440c80df0a6e26720cfc855058e16444218771097a067c1a6c88510a1067e42a82c70f521d043bd826f13ee206429b80430b62067c37c86ff0dee18f43418883131628d4150829f10f2037c07081d70b6a10ec2d9837b069a0ea2526c5d50c19291e0a680a701ad0406080876d10d51e4613782f311820b9c32a8664820312dc141840b0f2204043f34791896a1e44518c5910fb51e463c882c90afa12e425a8283081616443bb87a514f927b602183ab14da0eb2442c52d03be15ec4428a0a8f2312dc25c828304de1e443c787b50fce0b1c52386f90dee19544418a350be60a8414f8073014202740ef86e70d2a0bb42a285628f2312e425a840b0b221ddc3d28a9f0fb51df61378a3085070a0c42b885510521f743d487410ef609bc2c88843097a1df40cf8a470f221be423d846b0caa16d454b88788f230fe43ee82c70f521d043bd826f148e2a4c37c869514ee1e422e0c26f050e0b9c17280b302d22932141c283096a1ddc3d287db104e27b4425428385061702518c2fd14610a0e14185910fcd24a653a887885072a3c55082c5098e02e414180830f6604344948a468507119c141859110d52a3e5478aa18b2220ca547c4c708ce2a3c04387b3058e291c38185c706652a3e25b84b9151d170613784b9096e17043cb87250ebe1f943eb87790afa2a4c37c86f711be18f444185f3141628d405c898110f2)) (q (ReplayFast.packedGroup 6 0x15f4459875281f70184395800b001a003c34b82750d62281c379847515ca1cdc23e86ad001e002c006827501f5281e015802d062e0a624fec6df0e9f039c15246e786aa104a34bc6970117018439582a901151a5e030872b0056003c006800b005a1a5c32586510cce1c0c2be874e8d2f003c006800b0dce199c48f86970dde0184395802b001e0034005802d052e26fc39182d30d7a15ec299875c8d2f0a8406f80610e5600ac007800d001600b414b82d70d2d26ce23e85a0932b16942c2496d8cca241c59085a08e9f1d4c459829705321d0c16b82f113421b7a373c2a101be0184395802b0052003c006800b005a0a64178832f02ee045434bc6df01ce10d400e464387f211f420a40fb8b321ac2030c0610e7603ec25b8742846b0c1452c4217860a0a140b7c2350659044e24389da80c3003c006800b042e1c8c030844f0dde05bc39b82ab022615f2030c2170e46018430cc0f3086907ee2218428822703ec3a1842f042e0aac25c81fb02250b76243897c83f70aac37b888304da28d437c863d01f61d0c10b871f0e36007c2f98879016629d4182828680c3002c006800f00c21bcc07d8743096a2c22089c42f0e4609b438f871b001e0034005844f0dde15f454986f7110612e42f9406181f601840c68309164216844fa87130b8e044a0b7c443140d044e07d874305560cbc0bd832d085e085c391826d04fa1c6c0158029001e003400f800b01be0454089844f089a110c16e86ef0e661cdc0f9857d15261be437b80ed0c7a220c2f88285053e186411a819303f62ac40dc40fb80160034007816f0de60c2410b872301f60074224826d05561c7c38d802b0052190c15080df022a05dc19786670bba0a1c59d80950be5190e184871f0e36007c324864b120e18f4333897d050a2624197823d0ac70f540a181f784a20594447416f842e1c8c556800b001e003407d801d089209b4155802f005a163c2c884350e9e1ab406f83f915fa136c4b641198b8e10b207dc995001e003400582170e46190c217846101f60b6435e81190e6e0fdc13682ab13661bcc25f81f702de0a7a0fbc71f0e3621e434b8309003e1924483863d0d2a1684142853b03ee08f4247855682df003c006800b042e1c8c21780fb05b21af40ef81d70e3e1c6c25f80730dce21e4184826d055600ac014801f054205bc07481150b6605dc1978667150e158a4eec5dd0c96171c142829f03ea26224d9c2170e46190c23085a78b4e16124cac00f001a002c10b87230c8610bc23080fb05b21af413682ab04c2076c14f864b0cce262459a86f293130c24196491d860e29ea0fdc25f03aa00a401681fb04321c9a350c57d123a0cba321c21702321cdc007800d00161bbc261826d05561c7c38d857d0df21bdc38188df1106171c15089af01d6190c197832d030a28ac5264643855615f437b800b001a003c37c89070c7a220c46f87030b8e26bc13682a101d62d2413682ab0e3e1c6c00f830912fa0a1451a848f164510b6155898882df09b415589dc8233085c595872281f700ac014800b0232046c0b780fa842f085c005800f001a0aac136842d0dde1a84379864313f91a86005800f001a0aac21686ef042e11d45a1826d001e00340058adb163d085e007800d001610b437782ab042e1cdc05c86a10d5a0fe447646a18016003400782ab04da10b437782170e6e190c2c886f28c870c2456d4217842e1d0c007800d001600bc01586430d5a125c2154643842e1d0c007800d001612ec00e843d140d085e007800d001610b4377827d01fa0b7c13682ab005200b40c185b10dee1c043818883124e171c32186f3053e0ccc0ea825f042e1af40fc810d01721bd458e84b50d59190e007800d001610b437785b10e06171c18488c089a70c2405c8487168910b6005800d001e134c3798309085a1d0c0c1826d05562a1419786f50cce2ccc325889b0e75134e005800f001a134c00e842d0e862ccc39b88ef1681134e2168743001e003400584d30dea2c7425986ac89a7039c0c1826d055602e40838b4f0bed10b613682ab001e00340058b4d0e76039c21685a7166202e45a586a1050e265423a86430dd2249c22e810702ee134a216cb4d0e76039c13682ab001e003400586f3061210b4229845d0e6e1ccc4cac0b907ee2be4143863b0c86252c4938994885b002c006800f0de60c245a6873b04da0aac017802b085a11d459786a181721a844c1442d86122d3439d80e704da0aac017802b085a1cdc05c89b3050d2d3e44182a0969b111c5038737017209b41558b4b050e18f45524b4b801e0034005830916930bcc5a086f2968f0c2413682ab01722d1614385dd0e1e25f25a1c2f31683164c3584b3f8212191c1514ac1836614d45604b3d88ea168259dc16b05412ce604b812296432c843a140e581ca0a8259bc57d137726ec218475d8eba1d1a27ec6150aea1a5447486450df2105c14484fd0afd2c76017802b1639197e2dd865e966b12ec5844aad8016003c00686f508aa2ab2599c441140d2cc6007800d00161bd42298aac965f10a437a4b2d8ca20a8a577c3f915dd27f637a847513f92bbe05c8aee965711545034b298c221bda4d7cb27065e050c09f89ae964f05240a289ae964b06d41828284964708f44474b21801e00340058475090e2c7e4fe86f4963b127421544118822) (ReplayFast.packedGroup 6 0x1fa4591c2b515a51c8e4ec80110e452c86517882908fa210a446c3fb035e223258fc9d90026005400886f28e3f276438f4adb85922b6a000c27d00012c7615a889a962327640a6806881f714d407d435d804a0d72580c2b316012bfe01c8afe83b300dc0ec4aef84de2bba534c74914d1134e16084d2846b0afc11a4233887a2a820cec23303392aae12d8aaa844f068c11346cb93b2004c00880150d9524ce4ec89328e3f004c38f4b098bfe1a8a581c30913ab0aac4ea4ae785620a1a572c0af05112b06136829e8c4f010c31389c69563034c556c2d3052d2a4e59686dc8cbf197c1884a8584da0a8a310c2f1052908161518621040929061368a4094ff116c2c54a7b847208fc19a4a7587aa0f3c265402d858200b252cc143065d293618489b6947f25a41324a3b861a28ae24885a09427123c1ab8412940f0adc152436196360d824fec2b501720c241368897912e226a4e9c1c70531268e49e864293230c2c196498184720cb2452c579114a14024b7c179065d25b631e8907061e28ec1464955803e0cba48dc6950c92226a444c37b0a311e561bd83bc8ec3034c21343998a0215c41444315877a0e641df431386260c54034475d8882108a203c405080d1d4e12c85688e8f1eac280474387e6114426741eb83d6146a39dc9850b42131e26386a08e6f059412888788e67017c37185568dbf1e54009801500221b7a397c26d0e570aac14f472786360a7c15081df01ce1f2218dc83b14b6200a005c00b06351c8e0058ae68e3f002c53f4077801601da03ac00b00e900f6005803c80f3002c03c403f801600fa38dc00b0ec1010600580408953002c25444a78016129a034c00b00d11bbe1ec83c68da728fc33346bd89c2184a113c243044d1aa61ad89e486bb0d741aa88888cfb06bc1388288881f039c083435992aa105a127c0b9049d0bee1f48a80849f14d41ad86d301f5064e18281b5051900be021802e816b0c3c05a828c82f711f44f240fb83662b042b888a88117097c2b4406186a21374280402f86fe0ea2016c48709a615cc4c0402b890e26d2014c3f70861007e4838664801f066c0c98284801b093c196400b8eba003c006800b005e1bbc04580610e5600a4016857d0dee1c0c44185c70cfa0cb4197825f06b21ba4397873b003e103c10f81d505a627f200fc08b001e0034005802f0dde03ec2be87030b8e19f419783590dd21cbc39d86f711061c9c19682390df2237c38f871b0d7a00ac13087370d520bec391845f0e8605ec2ef800f001a002c01786ef011615f437c88df0dee220c38185c70cfa0cbc196823906b21ba4393872f0e761af4130802b0e6e1aa417d83f70a661bfc2e180610e36007c2e685eb008e02f420b84ff06aa08140eb85b685f7022c38f871b003e039c0bc82a503ae176c50982fa8e5f03ec007800d0016113422286df03061d0a393c00f001a002c07d808b04f20a8407080e90e46113400e46a9801e0034005802f0dde03ec045857d0e06171c37c88df030226bc3a184450039132613c83fd0d2900ae01780fb00c21cac015802d08b2274a207c029005a08621acc00f001a002c01786ef0a62022c2be87030b8e19f4197832d0dee220c37c86cf00c21c7c38d801f04720d640a183d50ba6173c30d840f054a0a7c0b1857104f209dc2db83510a0206dc13085da881f1c7c1ac83d5003e022c007800d001600bc377857d0e06171c33e832d04720cbc0a185b50d2218cc29886ff0d06093c35482650e6e07e41ad83ad09920fa21acc08b001e0034005802f0dde15f438185c70cfa0cb411c8531065e1bdc44186ff0d060184395802b005a1ccc2078359079e154c1d686f303f2281c39382970e5e0b4c13a86df02060a82207c00f001a002c01786ef0cfa1ccc045857d0e06171c197832d081e1aa437a4733801e0034005802f0dde022c2be86f711061be448380610e56282c35885a1140e1bca354c71f003e1ccc2da8633005600b4030872b052e00bc07d824f04ca07cc17084550d5205ec3a1473381f606040be874308aa1c8a354c71f0e36007c447440f801e0034005802f0dde14c4045857d0e06171c33e832f0dee220c37c88df0d9e1c7c38d801f06b6106c209813f0ae60ff41fd840f0ba60a7c0c985b68cfb0184395802b005a2c0a283c3e7099513561a7888a805f003c005800d005e1bcc26a8b350e751356030872b005600b414c800b001a003c01786f3062e1cbc13a829705ae1b7c16a86bd05e203ec045871f0e362ccc223844b0e6e1d0c39981830086268433386650bf6192c32a810b021a282c59d82e701c202dc0ed891a805f003c005800d00c21cac015802d052e0b5c36f829905e203ec045802f003a111c3548742805f003c005800d00c21cac015802d052e0b5c36f82d50d7a03ec2c1808b0e3e1c6c017801f01ce12dc25f874308a6117439b873312de010c283874706b6135415282a103ae076c13c85df0b6e268c33e837c8d53060c4b6832e89ab010c324864d0c9e237c3418927136a2a04085847507c605dc26a46978c961aa44c840fb8016003400780610e561a5c13a86b1140e1bcc045802b005a03ec3a1829705322c8417885a10e1e1c4c48f85c70afa0cbc3a98183162103ee030872b005600b414c82f100160034007869704ea1ac450386f3011603ec2d0870f123e)))) (q (q (ReplayFast.packedGroup 6 0x1eec48987ce99170ff405e442592fa11d42124c8988b21d8213dc5cf0bc209ec2d74c878a02236c4ea4c8584de1842378c0150de119ce367863d0ce61a52140c2811759320e17982c306593206403826f0fe531fe40a84b7103131f63d485e48113022404284ca98f7022404187a307020eaa63cc281082d2a3e2488a8e911b0d6c26c84b90aa6121c63c85550e1e1b4434e888c98f315545158c778b9e15842ed499f8836104c05d899e98eb244c4054c7392261ffa638c15b00d131be16589a0820f02dc0834c6d8bba158a635c085010e0cca480c011120131a638086c5030629d2633c4b910f216d4632c48d061a1682631c70318c3171c11d4c5f83be081a62ec7030b8e1be4483830d14b21682593c039006e145a4c8c263132128ae1878a2a82db124459385a0829705b40a5808c98b7037c0854c599016156c40648a39146261a62bc275110d315606f89aa879b16f434983cc98a305ac6284c5385fe09bc172437189ca0dc2628c16502150f361d483ab079a0fa2627c17d111d313624b8c0298972da42e74c499046204c2438818988f208c1c08840988b01f419445c580221712621c1cf179931062a88a68987f1ec43c3874d0ac621a25cbc8650fce21ac5cb87fc987b0c243fd4c3b896e209261cc1450b9d30de0ef87d68e4f1c9c3f04c35985e213a619c7ff0faa283440e4c31973630be2a4885296e32dc440d4c1f983e214a616c549101130ae2ad883a98532e8c5eecbdd184f15245cd4a1190d2214c3e587f914222302612c30913252cce3fa8b330ff9308e2a48b9898432ccc3fa4be797ce1f9a60fc487105d30762ad883c9837156c4174c198b2a305e5ee855b174104c60988434982b21643f0870d0fed304e5f6882c98232fcc4204bed97da2192607c9130e1e192c506c1df141930362d082f912fa1fa2605c2f906121fa2604c0e71355301e2ad8850980b203443488530fc62a6c3e54c0388aa1d82600c143066900ae434883d10a600ac41740a9815200f25ffc811100e121c4004bfd8006201c3f483090e752fee4038bf9896e200a5fbcb6d05c12fd6462872897e720dc2438824836f2dec0db4bf1975a051c4f24b29965215e2117c22f0af52fbe052803c83a70b840e94bed890e21425f5cae70fe9069e0de81a685d70bfc1754b3184da2cc25f4c55b10d12f9e0d987fc97cb125c1bc488590d61f9c15d888497c72f3c2d0854914212f8659587f297bf0ac43fa4bdd907a12dc4294a8b951620e25edc8410ffa29043e74bd98ae60a82443c2bb110d2f5e41983f710812f56417855b10592f4e0ad815d05312f4640180e70f752216408886510d622143f34bcf922620225e6c3130531185e007861697970f641a38374826304c4239431b86361f625e4c8ef0f9d2f1e0108720978b2eac40187ff10161f4c58087ba978709bc17982e6918f231c3964bc1969a1fda5bccb7910c12efe1a2826a977b21a42ad886497770b4c14a432380ca019c1914bb986121fd25dbc54910c12ed62ad885a976720245d8c54910192ebe0018810928f09bc4a34bad86b215e25b0cb610fb92eae40183f710012e665cc882a9753219c42e854910d52b365668866974f216c2ad8858974b1de42c046cd90be21943f387fd04da1b325d1c841096e215a5cdcb9b10712e8642884b710752e7e500885b09c221625cec83f096e21525cdc4b7109d2e66243884e972f0b0c1368886972b0ecc5c9c3db06e92e460f1829e971f0e041fb83a50d0a18525c6c2c9125922364548893083622342094b8b936a104c1fc8834837f06fc5a0496387e6258a13dc27b0c212e262218760970f110c0fd80d3084e0f74254800b0537072414d41fb81a607ea12ec25d03dd27e61ad89f893a3274441e4b8588521c6406b4b8390662886510882a97030c241974b7f82de098c1044ab382fa2aca5bec3f10016168a5bdc61b0ba52de62a4885896ef0e541cb80110081007600a801100260072482c2f915a624143324b7587d20eb25b9c06906e6108a5b8c549103d22ee168804311750f7e1ef826a96df023c2564b6d88aa2d5c213426784ce15a25b5c525056215fa5b4c55f0bb526ee1fb89bb0af12d9e23e84708c2f0c24006832d050a085c0fa81e50c2e06e22b1c3090cce1c3c4c4832f12fa08e42b141f785f2244c197832d0902120c11d81f693a3152441c42938526274414c49818a9220f211dc23f130105be11d816e96cb0acc13b81d7053d2d8e5b187df0a5a21625b1c5250a661f824ecc85f0a661f9a005c9d90015004e4ec801280232764008401593b20052254c9d90951129e4ec84a6809b2764026404f93b2013a034c9d900d12c161fb8b290af905560aa8b048b8b276400a85c485471b544418b530ae20a8a5b0c1df10a12d7e2d588fc862727641894b5d8bd2182a480c9d9002a24025adc43516b3029407b46cd855a077c29484d9036614043668883053d2d5e4ec84a1094a01a25aac9d90026004400a86b096a7077c297851696a30f841a483c6826305c40984b4f8a4a1fda5a6c55b0ff1185e30f8616967311c40b48b3881eb03d403a4b4b862a08564ec821500990a9e13a82a681df03bc03a4b4980061fa25a1c241011d2d060f4821a966b111c2194b338a921fe2598c2750fd12cbe15582a0965b20240d987d2826302a40984b2b8f72) (q (ReplayFast.packedGroup 6 0x2ed660c85ab0d7a1ff4420883310ca2be42ca82ab10220bcc1fb8869176a13843e78ca50e4f11842c446bd803e306435e85ab15f2165448a88d9178a23643ab8be90c960c6c5e482750e4d2f263ab8bc917d2192c48d4be985f2199c57a832c97931f2c3de8ca90f6d2456230893890e702e434e85dd122a21cc14646bd8d7a30625dac26f12f618ec2ee861109c230fa35ec5ab16622f2435e880b0e921e0c3d7882d0fee0be45da87c917cb11842c24bc99662209440187390f461dcc3f782f9176a0aac2b187c10c9611842c4831a96970aac15a87b88d7b16ac2c38585055211842ca8b310d7a2004376c7e913fa1eea35ec2f916960fdc35e891b0c9218f4376897b0ff11af63dc87210eb61e4c3e586bd0ac52d2e39a87a10ede1fb43df80e713252be62d58abc94bf297c57c4aad839a2ab2597c2d90b0d2cb664082f90e821dec3d48bb50fe52c6625b87c08df70b5c51141118f7e0ad441488250f7e2b4c490891a803f007c45a86fb1066204400f884110be21942d58111104609d406c41118b5611742c681111695280616b858a932709d41558b2e931f0be41378bb4923709d458e46fb803e16ac37d84470b091bee00f8b2d18260aa437d880b10122eac26c891b08c20b5c16c81110fd22cc43e98c250ffd246e401880b0f76246c3ff845d1695246e1ad83811602263c3e986a705aa237c48a87e88df72cb460982a90df6216441d827507ee246c44d87c905ae0b64636491b8c921a542ca8a008df7007c5968c130552246c3a2877f0f5a09d437d82d705b21fd43ef8a0d12c7192c2b146fb855220e41fb86fb0f8e039c44d864f0cde10c41c08b4b10351bee22e846110361f1c1c086fa9237007c5968c1309b22fa448d82f912c60b5c16c8111132620524b1c27505f21dcc3d187390b561f045a5881506b6149c5da8b190fde0b543ec491b89b2304c2d583f712360b5c16c8b310d2a192408880d9186504462d583f312c6133c08883bf077a0d145f2491b855216ac5a5891b17912d2e2d583f309ae133c0ab808d00fa2d2c2b64be9803e2cb460985ab098611742308bc9185e1ce43d1877312e20be4293827517d22ed416a87ee985f16ac22e846117920aa448dc27507ee136448d4c138b2a2882127c2c5049d2fa64b88cb50fb12f2613a87bd01b21f02596cb2d003d2e3e3f783f711192cb62d58586915f202c41688510fee22bc3e4402d84ea2bec506401f805a2cb454d801f0b2a148a54dc2a910ca304c63a8ca3120e113c16b8b311549007e00f8cb284f723bc16c87ce803f2cb40168a9b1792121c606870f0c960aa413d843501be007c4d587e895370aa416a82d715362e3c2ca8c58971f121c489870f0e26192c2e38ad3141a1eda54dca9b10012cb601682a917422cb442b87410ef61ea44278829100e20dc26c83f7171e1fcc6408bb78c26158a5c7c2d7171d2cb65d18bb71792121c596800317f12cb616c8b2c976f0aa416a82d7165a2ffc2438a9a805b00b45d84b2f8ac6192c5974bb5858202e43c8c7910ac52ec642b884f0b2a30ba5c7c7c5111b09d434a864916391a6e1558aa484f7121c606870f0d3a112c227869b197e22343b187990fd209ec3f5402d805a219442c8595176d00b6016858b089616545f48c9d0e1e1a745da8b830d362ec417c855b195d029e0538295052e0c8c655402d974600b42438bc8805b162c5968463005a2fea06cc4d906b6149c5248b8e814f029c0a680d899930b9c309816907ee1792663c44f19870b642c5427b85f209ea65cc1830cce1b0c4d08333099612e417a82f704a20f944474cb38b2a2ef2657ccaf0f0e1ec413dc52704f52f262ca8b82847308e41324b2d998e2fe2457c26f09a500b663f8b9b0a4e32ca00fc2a908ce007c4578811181a0c24387869d0bba00b43dd82d916622cb414248af803e0aa400182d9197e1364457401f9002330c16c801e911b223440088110f7624f6606893d0059223600f8bc904de3034387869d0d36134c3ad87bd0f26149c4464ca39016219442887c914da31d264cc5490b2a2032457ccb91662303417c870f0e121c4c2ee86130ca6171c1fe855b09720b941738b2b193215841128a83115d007e41987bf0fda303400f819e953720cc3eb87bf1946248454d4cc79746244c25b87130f82171c5914cc589b20d6c56a4cc380062002660c52f0fbd32fe40487f51056213c47787c695ab2b542094cbd902220cc65dc85719731f3c47787fc996f091c1248298994300446504c6d8fee1ebc3c187490fc2202c60a82bf18d9264e3ec87ef057e09bc4c94cb586b62c62659c2f9096e1ce43d1877304f62092658c4b7100d2b2656487d89633010c15c8b18995f156c40f4ca59022208c65287e6995b218450687e29957092c0a78068915f22bc0924ca989c23292653ca0d10c532961c0889f941a227c5a94ca3900230dc505427b89b2121c2d0870f0da2154c38486530d3a0d6c4548413083615542b983fb05ce0b9409c819504f51c5616387149943004c00a86c6993f15342da429d8a2e0a743084c1f983e21a264ecbe31732152460f4c9b98a2010c1324c99915a2f82639c823189231ca608c8411822325e4898802992b20dc4208ad31005324e078803c9923244c403416382c6061235bc5731239125602f86b70929323e158898c991b) (ReplayFast.packedGroup 6 0x255c01f8391986614620a7cd19143500fe46c8391007e161428c814f08ae1174512414f87be2dbc0a74a25807e14642c2894d072228942324b6f997615aa1e3c7cf18de1f9a01fc8d9007e01ec0a7c1ef0a3500fe1c888d91836146428d803f00d2140c1b78b6f177d03e603f808e807f00fc06480650b4a0e4446c814f05ae07bc07c807f196602ac094812b078e151c2cd414f8192236460d8295029e02ac69486fb01f134a61358b6f80fe2dba1c8c03f12ee146c694851900220e4465d85690ace16ac52e4d2991b201ec0f74bb18b0a16ac4ca8b588d2f1f1441b80e70f521dec3a088290d2e199c3878991097e1dc42cc880719220be424789a896b32ec43b8439d914e0e7403e8b58925f09b44974d279662229c06f8d29181a11d450180ad1a5a349c47d8d2e9a5334a43874d3190ae1f3c3fe88111a5a067a052c441014a109c21483dd06ee035e1a28432814b110457888a7014a2e1406b834500ca0dda697cb3117c20c241434d2d8cce192c53982a09a57348c5ac4d298c96349a497c2f3125e10b2693cb310541349663e87f29a4701f4690c39d15e1347e2d288fe90f710a45c280a5114d0dfe1bf887a9a3b20ac4228477109d346e590884d10ae11dc4194953962a254a627caf304e2155c27486948f230c243c843c987c20f224d4c32d065e098462743b987160d9c1dc48d58a4a26a446a893a9a2f346468b84149a330fe41fb88349a2f2c8423b884c95cb098453b488b859209cc572415581320514445411b81aa0b5c22d815502350ece281807f0aca0ecc52e4d15886a03cc21d49dd861225f42b189dd0e253406160896316391d0e2d4874294af340441843d1856a1f320b0c47514ad04de0b0813707a1344e3dd8ca10fd134462a785510ba51bae00a801100261baa687c185066534364a8829e9a1717744ea4a4b949602f221dc011087534260d281ee9a0f20a43f6819f0f7d228e451857c9a0b0ac468240e98ba616dc07482a08487090c1144d0584da2c12014c039006a00a43b94d0386b62eb2680c82106b6217243ec82910fa213a67fc505039601a267ec2f50b6933ee40d881d19f314c442c4cf79416201a67acbbf0a0533ce12f833499e32d8c2bd4cef848e15a2676c269049933ae4d485b10f8d33a6025821899cf0ebc2b44ba58df22e925dcccaf17713396025831499c70aac15b87fa84af21a426d885e844f095c1134ce1873a140a62dc81b0a5614b446c87d487470dec1d18c5a99bf2fac3fe481b8a4a14ac40d4cdd838a141266dc779045d2fae5e188109773217c5dc8bea99b314c429987d499af0e2c1db418d88b6330a0a9c18d02a6055c2134cd589b23342500c45b1401334e22b88dc999f2cc438787130bba171c6678be0924309b415089211701334654985731601103e42787c71012103c41c4c15982a202a667c30905092a4e1c081df0572039c5498b52999b09ac28c4ccb8a0a140c0e8806706e933063258c7c997f07b40094cbb84b2146a659c25b0a35311603f8c44926724cc28d403f807e010428f443b802a004c21d4caf84da1fd21f0c3e10a311c9e2d5872692cf259c40d8cc110b132b612c8566994309b44bd4baf82ca0cba5aacbaf16aa1ba448086df0d9632d4650488f8e9a1e1c3d8888e99571d143bf87ad111d10ee020803d087532a61ba8502803f166400f4c238b42308c60f4bb584da0c241558aa5120e18f434a8bb50b4132963e585490f8d134e13684d29947201c41487c50fe60bcc4bd4c85856a1efa0f8c2d503e1316e62d843a958b0aac5624c7d85562632636c0b9167d30ce1a28502985f16544c0466b897221e463385b50e260604186866a984b09e42db4c1b839e141260cc81f0a5e1f8a5e4c26d05562f245db49ef807200d401b89ee88c7118c661438387060d7a5dbc26d05562eda609c825096e20a210fc45d0b1507c60e68957043e086c12c81f0881f060c15a891b0c8e103a2f3c5e70179301e59187c097d3082c2b44bc98a260a7a5e2c2db0b192ebe0088015175d2ed620682868dd3004400a80130dd12ebe00986f4972316945974b878176122420a4b67817610522e8c55f0ba1225e1368896917714dc45d4b498986000254dc2d3170d29b61fc8b668e6f0a8407580e91721189e0438736858b0b143134a2d8ef631f2151c1df054500be297802e85d709bc17546ef8a4a15fa1a3c3470ddd284604280870669264e04b82e6915f2cc43094111822220ca00fc591003d1af6412891b0f7d160e1438c850c75007e35e88b5003d09ee5368912803f007c13d8a2d0d7a165462c82d7176a2a6a13dca2d0b2a22bc2c1827a915f165435e8585089e32f44578a11183509ee4c988111066215c3fe827b175d264e51686bd086a037c4c982d91692000c5ff89f49327284440087350f421dbc4c987ec945b16545de8595145a2cb66038852945b165462c801f0d7a162c22789c9009e2cb42ca8bd5090e2f143e48ca318ea0be40c182cb0e261f842e38a2c978b007c35e858b089e2cb42ca8bb591b2156c6568921180928b619881cd14592cb635e858b089e2ed42ca8a1119762042508c8af1422201c59687c49423121c60687130b8e156c5084bb5905a165460d489781720abc44b46bd803e306435e883310820fdc5da884110ca16ac57c891510461f3c46c8b010fcd))) (q (q (ReplayFast.packedGroup 6 0x2dc092865904ea2b5232cc57312d6088c17686590d8a132c1f28c9e8c4300fc4cc828f001213143c0859517c61c3c34e83df0b161a14487844b10fa22043dd87ff1012060c4f880ad0c42168438985c7056a0cba440c999098a00fc1ef80090b160a3c34284b90f02243c225887d08ce244c17c870f0e121c4434e86530d8a02241f1875b0f8e1ef41ad8413083615cc1fe82e714f20b921f1c03f13320a3c00489130e26171c38886c505f213141ef858b0d0a060c265833107c6022a43ec8b110651e0601f83df0012162c4cc828f098a1a1461d84c513320f7c5d1803f0012162c147868504fa21f407e86fb173612e425b8c7f0f461dcc608880313f20d6c387870905f215cc1fe869d0ca60b9c172841b0272094c3c0487d93320f7c01f80090b160a3c2628685096e0f7c2c5828f13322e8c01f8009098a1a1440187c1056a09ea342c85710523244403870f0e120be434e864b0ca61a142338881106e26d443e86fb0261220634e88290f521dec2258bab0ade15cc172825319911a1641487711086112c1fc8baa898b26641ef803f0b32165c34084c510ad1a0625a8c32898b0f7c01f8ac9109d1216408840f8b322132147c58b13320f7c01f844116b2162c220899900120f7c3b88ba3096e17f415a81ed84f6166440141318f8a246c40341118f9e1f9c42b89ad104500261ef803f00120b5446e8999022211040988b991a3616542a48c1e82630f7c00482d51332237408884411a3616645ff8275198e1ed43aa878f0f9e215c41982b5090a122425c851b03aa0a7c325899d0cce268417a8c4a822300fc1ef800905aa26645ac82d5133200fc25b8839108211e46178834801311d4088828f007e002426281ed1546280c3ae80d513ee28c409883a683db0f7c0f6877108ea044400484c503da162c16b83df007e109c05685950b32103c25b898083db11d40888009007e07b2098c5990261131601f8bb103db25cc501875d019a1c6c4fb81ed06ee019c1ed808f0ad100261ef847502220a3c01f8441174600242208b588013116c28687570916115c22084b710721e8c3b987390fb217f440a8535098a0024333870f132229dc1308c668013010c0c185fb0c961a040858b6507562a044f680e106720022147c9990b4a1a14147800b0aca0f6c21546858b4a168a088c47507be00fc34281110746243c2c88999132a169468e82a90896168c178856507c619a423b87c30fb6205c4d08535162d1a161ef803f109e20a43ee87a90e8204441d1842f121e16444ca85930b1e1f14421844b12e2201c42983f908f611fc43e80430a6a09d426d86150a9a1a1402f869316e90f1e08883a3132a112c4cc82a9007e164c2c8890f085e0f7c1e387dd0f8a20a4427884312e221f41fc80430a6a2eac34f868311120ea21e3c6c90cd212d43bb873d108a1e9440287db102e09d465c835b0d3a192c2098a0b16ca2a421d1c11111020f1c1d3890f07461b2625a87c28747243c3ab83df1a3600fc02683a30cd312d441343a3830612d43bb873d108a1e943ed83a309961b242e385550666154c128866a87471e9439e877703060f8c4e58817008614d41ad83e507461c44334855518ce098419943a3924e1a141d183a8878f22041ef803f0222243c2cc83c70b2a24a43878c8d17c61ed43aa878f0fce20441598cb9131631ca494c64b12521ed43aa878f0f9e1f9c419881104ae0ad45b282750c26282c548c0e512d6076c43c49298c961a744588929193a202439687670f3a1f4c3dd875716ca060c38985c7097229dc197899104c20c343358aaf07fa1e22494c64b085e1d5c17c891304f61c2413a89ab0eb61e4c329816b152122c63df8c8504f620021e3c59911020f7c01f8111121e2ffc1e3864b0d0222c45f9866505f2241c2ca8c22916322041ef803f0222243c3e787e71066217c1598a0b03aa22c46248a1b008614d426283ac878f199c5f988330f9e1f9c572878f0eaa1ed41e384b905ea24a25f9c48716461efa440c3df007e0444487842f0e821dec3d487dd0f8a20a44278857056a2fcc2338599100e09d417c8a2d091e220432b866705ce26440b489a89103201c13a87c5056a213c3d4877b0c961a0467b80e503aa076c458881910fa010c29a888116e928b613a82b516321c3c32580e5146a28b25f9c3df10ae00fc42788291a36210c1fc8b190e1e1a7449a8bab905221f42094b1999222b262a4859710a504461ef81110b321dc2088c3df02221a5e2c8877082230f7c0888c6f0df61a5c5648b188d2f0f7c0888c6f0df61f7442b87570d2d2b2625b884117e6200c3ab827a82232b240a78bab0b222f5c68c8c1301fa0ae4088848704f5346641b83f71051304e609857307ee0ff43d1877318220acc38784b90c9617ca637c3df007e31bc07e82d7133227e425b877b0f521f7442b8829109e21f440382f9056609d468c86570cce0b94173832f04a604da68cc80704ea0acc3d4877b0e821a743258613082e33dc5b289ab09ba02540ed85b701d6177a4fcc84110722fcc412881513f23042637c3df007e11944ca8bb10b160aa425b884117e61f0413d880287bf16ac4d883df0036146c0f78cbb0acd0f7e2d588b50b0a117428c83df0ac9053e0a78d19104930ce422884d0a9221225b7c74b1069289632184171437208c1ad885e807f) (ReplayFast.packedGroup 6 0x6e44e8505048e140c2d284530f02161c10981d10aca006c5ca489d8b4a159a440c0810fe10ece2b383b30a0921fe3f185490fbd066e27286950336145a020c0410f7d21f625b87ee90eb083428247a7819e24623cdc8990fb50ece1d98247011d1e0646c85a50b0a306c3a585670766023a3a5c5a9094e2df42b240c9819201d23a3c9790ac91c8e1d78b928e3f140c2c382db151214646658393177d0fb621189ff08e50d1e22988b2844f15942b383ed068e089c2a3471b84ea2bec505471181a2057421346f5872e2bc2379c9c9009d138e0a8806889ab114c3758427157e032e065807484830fe43218413142602dc05884d483bb16545a88546837b138c0ee41a7837a09040d343b787160d941db46f1872a10ca375cb5716e51ba62828503039e0dcc03446e581aa129421346e3896a20a203bc84f096a211203ac07500ed1b7e4a5807989761d2c218407780f201dc00846cb80ce15a41eb85970d8e151a364c47d12151b1e555851a8d6302e40d982ad04da271c46d80fa8d5b1184459468584ea200a1b6c423084e0db406a80688d031144563466192a2282a078c97701e210ca310c941135517f622f804b15ed171600c8b848a8306840f744e781a6115455044d78a6215e221dc035006e2a121bac4470b4d0d6643f87da810312ec3f7404186b61ef2018c0430799007615d8a5a802b0f2c23840138586158a008c03b0b8a0d6458f84e70d96158402086f70e06171c44186f90caa241c00e801500260044330808100620adc1ba86b104ea0be40fb8b3b065e0b9c2f2843b026d0dd61ba85970dd510ee4a588831136039c2b9827904ee2bfc21843758ab6139c365435989ce1b2c2ad85fc8483090410c401d896e10ec00e424f971a02e41ac40d984da0ac443a4041807621b42e2403b808200ec00e404181b21ba4009801500220104391844b087100ee00980150022010401d80d90dd2135c1ba40d9802a004c00880d90a82093c36f45418026005400880410a321b2c06c8541003a1884480865999a215bc5804621802a004c00886210de6164425d87a68c43036400a8013002219840408031096e1bc42d584530b1a0b5437283db84da3402127c45b0e36007412785ab06eb12dc378424f81b2116c2c240d98026005400880410e3e03642d586f1096a0f6c35640d9849e03644d886e481b318843d38015002600441ba86c70dea0d6c27386cb09b20fe41368ad501b211dc00e88b50de1188600980150022010438f83db8a3e007a127c01500260044020824f0d5a146400f424f8c42004c00a80110dea0fe41ba86c7120214d41cf83db0de6164c12786e507be24545aa424f802a004c00883750d8e1bd41278be50dbd0f6e009801500221bd41fc83750d8e240429a82b306b611f4209869f0d46227432283db0dca06cc184874687b71a7c3418015002600441ba86c7120214d437a835b122a1b7c5248a8086eb0e7c2818013002a00440208519003e1e9c1ba83db0aca16ac310c4b50de117f62c786ea8bf7114c2c2454188821c6a273c013002a0044020871f0a3d135e22e8af6890b0aac136879087c71004273869487470b54088436186c20e9c2cc8cbd11ba0d841d38599197a0e8c00f43a7874e215a1b0c3e3098a162c2428361084d0f8e2c582d907c513165de88570b2a0e9a242c857154611042c583e3098a0b6c4b98429007e0f744fb837687c70aa416a848507c6114c5d144c586c20b541548485916a215c2428599074d12163fe826d1a610f8e2c28aa30b56215a1b0c7e705521f3c05687b50f1e1d5416d800907be215c551818313ee208c021810d0bf632e425a84848663111449240f1872a10d401ec0f301e232fc01e431580120f1a0abc57305920a1a046c31500fa133c26b8157011909fe150826d04ee0a940ed81b6800f241c46f83f91366104c11f814507a6173c2dd805f0bda19dc37183e3000e02f413f833112a61a52003c00701320d821f1c8df07f2104c1e9866d06b60d3c2ab8331017a026404b86950a8229b2198c8df08260f4c4498c4f0b5d0a3e501842906e612ba11cc453158507b62ce811105aa00241d18239051e0b5c15484b5096e27dc41a81ed0f810a3e08882d50b3a0e8c11c8457007e27dc5d8423982220b542ce83a305ae0aa400483df007e08e42cc828f0e821dec3d4884f0fba1f1440c88431632010c29a870f0e26189432585c716fe1dc425e88a701be0a940ed855310f226a418685b4851f00fc11c85990b2e1674340423982220b542ce83a305ae0aa400483df007e08e4233828f07c61c4438983310d8a171c3dd87ff0f3a1d9c39687d3030629dc4c884cb04a20f9433543e3801200fc2ca8be286631c4c48385c7096e09d419887c10bfa2a92198c59d192a1104552428f909e324440387c50e1e28b43258130847304442ce82d7055200241ef82390ee20a3c6488807120e1e6a147c6c9096a09ec402423982220b541d183df08821dc2088c00907be00fc2c58999051e131434281110ee20e9c48784b50f860f8c40241118f0216540048999051e00fc26283df0b161a14487844b10fa188442f8a1b04ae21a43e781831022208c3c787550f6a12e42af8b6910f218c432c893108360f9435185ff0b8e04440f9823906620bdc67e46598c061f3c0c188110f1e1d543da84670162)) (q (ReplayFast.packedGroup 6 0x2042071c0e31002119400486ed08820dd2376c01b1022038c400846500121fa423a872d0f3a1d9c21380ad09090dd640187e900362044396879d0ece116c1ed87ba81c7102c07184c308ee26545ff40e388ca201c1ef83748163038c05886af882e2c2408443758fd2201c396879d0ece1abc401844706ea204421a80df055633042b146af8d5e118437688110b222662357c5a710221fa4232872d0f3a1d9c4a8872a88cb1194461801f12e22012232c6af100e230c00f84648d5f1ab445a87bb0ffe230c400804f1016007c40283f911e6200c5e883810cb210c43e986af03e2194452087e8918723cc43889790fa6268c3f488c3056616ac403880b03be1ffc50087bb17f2010c0c188a701be265c15248c3901625e43e988ff1186200c3ff8a010cb21eea4d1c01b1022202c4bc87d303be1cb43ce87670e5525e64bc88031a3e2674408497992f20b543f482d90f761cb43ce876700360f6c40849798b0e240c40185ab196123ce40488f31006006c40884bb19322012479c80900362044479880b133a1f4c2948978933b110466388dd169622d469349799016202447981df0882162c154897912760dec57849798dba194453982a491e7202c00f880510122004396879d0ece006c4088979147615542a985b5097a23ca4ccc4bb100926562c88804926306bc4988af2930309442ed4979900211f41fc870f0d3a104c1ad87ff12e312d44038b5f12cf12ec4014963892202dc4764371891e0f4c1b849539476153c62549418aa631da003c8df000e190a498c56f0ae619ca32dc65b18a5049e09380aa925f11542138abf018d24a616589a88b832a0c2e0472b85561caa2fcc0b70bf124962058d1682ab008c0aa491984fa336a1e3c2ab125d0c561d183c68267128c3a140cd87460c5203ac0cd00e904a60948074824f049c03a412d825a01d2061c0c300e9031e0638074818b031403a4093812601d200cc0190265005e00b813281ef005c07b48bb8fce22ec41149058f7e1f0c4d987ce920305dc268435787f211ec1ab89e491d302b432148db909a232625d884089ab129426a489d9066209c40087bf120a20a244ac4bb063504ae09580749123255c064829486e30fdc4f1857c86cf0d9c66b42a385761bfc37b86d911060a8c5a980eb0ae20dc451a85de911b09b426c82ad0a52299a43dc1df055a14a455c44ad856612b23cdc2b30b421c4c2e38555065e0cb40c088c88e57258c397471f856609b40d983ec8c7f1614597845b129a1c7c2e2ca530a3512b6184826d13ad0fb62b183090c7d0fae4be848508ea2b2a1dec0d3161d0c762208cc710f6084622088dc825f0e8c28d812f043606340ea84530882063c2c8844108a62e8c5a5845308821644560864b184e30fa0c7c7ef096e1fca097c21b0b16063418e81eb0422004428d851903d2083c1c58075025e063c24b83ec831f339c03a812f08521c645f7818f0b320c940ba4211871e1474108839387d60ef218ec21b072607ac18e439391ba02960c680a4863b086c2c588dd031a146c28c820f063a01f41358bbf0b890c7600883930959086e00f81eb003e086c18e80110e4e16444bb8c28863b086c16c831d08c2162a18ec21b043a1644614421d889e186210dc01f0f36262c2cc831d0f361644027821d04be086c15488b5197a327438985c713122f8210ec04f0e56166418e879b0b22087410c82a9035222d465e8ccf19391cae2cc831d0f362cc42c8872a8437166418e879b16621644446821b0e57075445a8cbd193a1c3c389864b0b8e1cac5f0488d803e082c28d479b863a16642c88b310f361cd43d0876f106620943df8d010fd91e6e44687e90f721e6c5c7488d9662223444887350f421dbc4128d010f7d22465988ca5061225ec4fe85dd107a2b5c401488d8f9e095c4088bd7111a210218ec3a3003d0a460ac824b05220c72440c26d057e27723e5cb210de7268c4be45f9956611fc44a85f88b4b331c0f882d50de50d062d5844707be2f120a7c83500ef12dc42140418ae615bc1ff88170fb61f0c5498846803716442d28585003611042298770803716942c285870b26164400d846105ae2e440018880803716942c285870552163c2c985910036236c0a78447008226c418a8bd5062a01dc1a08615896a201a1a0c3f9173e1c6c13a8b6108ee185203bc967108a205c3ed87c3100a209c65a8846808316942c2814f088e236c2c785930b22006c598807706821efc3e187cb0f8a01041fc84db08ee2b521a0c341112219a41fc884311de2012334c669105122463f883f90fd90d0603b88910681226e25a87f291232cc4440889109b62272448c6130c22199c31d819f194522064038465896a20120a7c4650b22053c2d285870552163c2c9801b16622204474889b104a200c54580b905e61844448489b829e12ec44d884891d316443e084bb0f85226e44d86490d2a136c25d884488cb16440a788db0b4a161423285870552163c2c9801b07be26c45cf88e91202200c40487d30ffe3354405490184ea223434a8649063523a63e5855b0f91236e2d285850b22112c55e8770815702ac03a48b19a2620023cdcab50fe918565cf86150aea23a43288bab096a1e6c423489d90a612d4424478185aa0a521d9c83b0976211a00dc5a50b0a006c44e85050b4a161c109c2130765) (ReplayFast.packedGroup 6 0x2ea40468ca5005e1bec5b8408d8b3a022c5d4802f16e20854510808d0b5630d40b884b51866115c2c582a90b32038c13a8d2d164502362ce808b175200bc5b880fd00de23fc0468bdc842b00bc5b8859d01162ea457c859d01162ea4037840b003e0e8461941718b3a022c5d489d10c0227442ce808b175201bc07e802f16e223cc046c3f308ba15b42c68215011902a616983bc811700bc5b8833b186a0fcc43687030b8e1bfc36c806f0b3a0c740548b63073a05c40b2808b06650c7615b831c873b21b415b8c5c86770eac43685610df2241c4bc84b918ca242218ec1f3075621b42b087030b8e24dc4bc8c6b18ba08ec2da89090c66066e0b281e4813f0c34246890c805f167419d839f00de00bc5d4881b07562e7c49b85790df21bfc381891f11be1b642e38b27013e01ac0b28013174e308425e84b9186630d40cd8ca5189a0adc510832f06b6167c209419b80de16740178ba9174e15541d5855b059e317418e409f875616740178ba90ac20e7c037881b173e1bfc36c8b270df2241c04f842f12f22424029830d0b42120c24685e4813f167419d839f00de00bc5d4881b07562e7c49b897913a215e41c089ef0df21bfc37b8b290d061b644a58c7b03360e745d3855b097e277c25d8879013e1a2c2d983c506a20d0a1cec2550a2d0cee2ce802f17520e7c037881b12b61c0c2e386f711060adc2b983ab12f2156c59d8a3518ba08ec447431d87560e7c037859d005e2ea440d8b9f059e160437f86d9164e1c0c2e38701124e24dc4bc87b110b616d44a085610c6605e464d8332805f0e7c2ce85fb13a2187c619831d194a0ad40178c21061209b419d83f9144211041ce853c867730841368309194a01bc5cf833b0c262884387839d12f900be2ce861f186617ec4e8802f088e0e82017c8dd005d14f652285a0805f0e7c2fd89d10b3a187c619831d005e0e7465282b50a7a0c34320c17d0abb25542d0439d80de11d423c8a030eba30d41ce8b348a7b16741d5861f186625e429e885b0aaa158425e888e8a7b01bc2a48ba6805f167430f8c33144211f41d5893707f20c74652897910fe010c15a85f9005e1eb40378b9f0efe216c2a8893d0d66157429e890902d211c2017c5490aaa0d6c66287870f62173c209827704f21a7c2d78683005d0c762ce861f186617ec4e8844f063a308449c85ab074312d461a431d875601bc5d385270bf627442278b9f0dae0d2c1ad84ff14422c0c18e84290c8221fc05685c311560e8443d46d786120eac0378ba70a4e17ec4e88b9f190e06cc663887e8cd70fc41ee84ce8c3f17ec4e8806f003e22d461a83ab088224dc4bc858b0552187c2ad86670f0e1ec42b0823b0cd5187e037801f0bf627441cf80a50b3a1b5c32583ab0bf62744037801f08822e7c43f80a903be2d4c47382a4814b084405245fb8b3a12ec619806f003e12dc61a85fb0c0316ac479417180de2e7c1d58b27126e25e448481710aba216a1d6c483146d0eae0378b78867709b44888ca086731664071406f8b3a01bc5d4833901c60cec4cb8c34867716740378ba90672038c1a383df144216646108c3308fa0cec65280b90de50cee2ce806f0d5a2ea219cc59d00de2ea419c8c3506761ab4652433b8b3a01bc5d483df18420bfc1a38a21112e22d44e843398b3a01bc5d4893f03da3082037c2b700de317443641e584ca0cca037c97900de01ac036890880df0adc4368c6312f2265449b85b50d220fa430585cf0d72180461a82b710da1be437f86f70e0619b434188830b8e0794038806f146a157c12a82510ae609d413c827710b6281c19683330b5e048c06f859f030a040c07389d109820cc42388b71067614c41d641e590da1c0c2e386f711061bfc3418995186a0adc286893712f2242425f816502d62cec4e88333140e09e413b81e5021e2dc20f2c0370b9e16d430f85af0d2207941f4853703f20eac19c83ac932b265c26182b71329265e2ce84b50b3230ca4cacbb304ea30d4286857d0df21bdc4838883146a26520bdc3f906b605ea4cac979097224240298a97185a1e1c34449798aa6153c42d49718b3e0cba40dc81b19f124fe5a4859d05c625c44e8893f1866267410d493f998e24fc1608ca492e3130c479493f85c6331c6528aef133a288249ec69d0c2609dc120400788fa001a1cbc00301c500f61ca839700792426484885b0aaa223a484c5510a9232aa479c42f096e30c20b8c5490aaa1ec44a08860815302a415987e681530acc43f40198e1e247c2be884b096a215200bc01902e2005a00cc0a902e20062461c3dd06ed22c61ea841a8ddb0d6c298856f114a06cc0da81af0bc2172c2e783d5079e106c1d680b9008912b62bc890914551196158826d1675104618489b286eb13dc20840e381c61194396879d0ece006c4088375095a00fc45987e90dda1eec66188810fa512b600d881108ca12b40f687e8895b22c43dd880906ea006c40880e3095a330c3e948b186ea22cc376437586ea11842278bfa86eb006c40883751002038c23287bb11860f7c22387e91006260c3518645181622c2461c7bb0ddb201c00d881106ea2004071846503da24f43f4437580360dd43f488110dda1eec071872d0f3a1d9c1ed89f514e6200a376c18d0fa60dd43f482ad1662038c00d8811095a302c49f8a4f10110dd6232801b03da))))) (q (q (q (ReplayFast.packedGroup 6 0x140c2ca854707b22d4428c41cb8af6233c54a41b98b261e720cec001058e27820ccc06916ae248a089c5c90ded028e281850506e607040e584d500d1000605181b9120e0bfc2d0863d04fa2d243bc8001033a0962051c90705fe168431e81f301460aac3be40a3920e0bfc2d083d502260094175826f03321a5448382ff0b42044c32a8c53128e065423680a28373241c04782ff0b420f54089823d004a0bac32a826f0f16314c4a38195027a175c2dd85cf0dc21ad40dc869508da178405181f3092506e611e84f50a86155a051c113120e08f417f85a107aa0bac01285d70c5e174c30d85bb0c0e195413781b90a920b9c051812500e20f5a12cc77d04de0bac0898025120e0bfc2d083d503321a5411e84c30caa18f4143840d09d611b4173419d8226241c11e82ff0b420f5401282eb0caa18f41378715058e251c143877d0e661634206846d09d5044e175890705fe16841ea863d04de0a2c011819d09da051c12c8733022619542c0458d8caa09bc2c0c6950a86314a12cc26f043f195418041138c7a09bc17f828b120e16844fd82eb0caa0c0404d840d028e0f5401185bb0bda044a0cec63d04de0bfc14589070b42051c01189fb033a103404d8113120e0bfc2d083d505d6195413785ed060216ea0cec63d04de0bfc14589070b42051c1ea802313f6023c1758695033a0b24057878b162621720cec26f0c7a0bfc14589fb011e09f40ce8bdf10b9067648382ff0b42051c1ea802305d6195413785550b76175c30385ed0c5e087c23e890714560bfc2d0865504de1034059869518a6251c12c819c87af08946294359889218620ccc23d16f606621a4c595005d0966038812482270abc05f408f8caa241c137897d18a6251c110858109da00bc089808f04b220b400f84d90b1a209a12cc58109da00bc2ca825884d7162c21382a914510966483897d0caa314c110858109da00bc047894704b213b431e826f04fa0b8c1ac85bd18290966171899d068e1dc2047c59d05c6146c28c85470b2a0d240ee83e100ce1b2c1eb82590aca023c2d5820f1a362674383826a822718f448382ff04de102c089897b1366165431e890705fe16741ac88430e4e24122c0c90712fa19544a3813d07aa09bc18082eb0c7a0aac46288ad0bae06a437085570a7214140174493920e25f432a8947027a0f5413780010d2a130c236849285d70bac3d085810f660214483897d08ea180405683c68c03280c3d184b709761ea411c87a48bf714143d645818c7a0bfc1378581015a2b9a2dec4d90b1b11b434a458180ae014c036805500d6160465582eb0f4218f448382ff0b4211d4213842b06960ac4456857d0b1a13ec37f87a90d06114456f458d915a15f427d86ff0d062b7c21f84b70f451606158863d15b10bae48389db090e1ea417587b30b0202e435687928b0302141e342eb8c7a0bfc13782eb081a2b9a175c58104de0bfc23e863d11be1a5417580b3051606a427a8a8d0f590bae137869500da01ac02986550b1a18143158125033a0baa2c6c26f0d2a015431e82ff0c36066415889fa833313d40cc458188fa01b403580530caa18f417f826f058e0a1c62989470166103409286950c0e18b40ce433d867a2a6229ec483121905060a0814502190fbe125815900d10dbe1f7836f077d049e07a8126899f023c03381dc88af0714034443183060b2c08544218b2e00ba1e0c3f107810f962cb80e28783128426743bd81c60bcc1378a5e873b241c4d9415382f22e02063c45b02a6031c08a411b85ae116c08d83bc86831e0c3d787490e3d04be2208447089604bc590801f001210c2097cb21003e1654097897714ba1654097851b17d21412198c3550a01090625e85da843f264c05f41f799662d0c2b441e989520c6425481cf053212a40e784210a11076e3e8821f0ff6076c3fb852d0f722b144ad86f71106077c0f4874f0fdd07a63fd86ff0db21bdc44181e901be14b40ef829f0ae2235c28b41e983be0a920edc21f0ff61ee456287d10f321ca43b18341073a0f943fe81e90df21c0c46f89070cda171c25d87ef16ca07dc25a84bd18ba26443f9824101be0a84152857304f2076c2ea88790c0e16d42d9812309020f0423842418f321ca43b183310fd6090447b87ec87cb0e74562851b0b2607541d0ca0b0fd10e763dc821f07421fea1a0c21f0ff61ee45628341073a0e863288703137d0e763dc80e70ff62c74152857303aa07a437b894b0a410d0610f87f10f7216543f787fb0a1a2b143e887990e521d8c3fc855f126a1fac02185370b021bfc38087030b861a0c49385c716fe31445b485bd0bca19ec0c189ed021a0cbc1f28c38843f2b1410f839d0fde0e843f883410863000c19c43a1843e2b141ce87ef0682226a1cec7b9073a1fb425b83470fe50e7607383f709761fc42cc80e31356193c33788890861087e16d839d003e1fc422b87eb13921fbc10f83a088af1fdc3dc87d10cb21fbc22b88b50fe5115e1ce801f14e10e8625987f2873b0b6c38387d105b61fdc3dc87eb0cb2240c3f741e9937e1ee20d3c1e9034d0cee017885e842b0c7403f8214863b295428d424188fa090210accf50a3105c63e180b9104d023632d89da80df16ac55d402f8b3a022c5d4806f011a32945d385490f621e1c0178b71126e05c4610871f08c621fa0b8c59d0116) (q (ReplayFast.packedGroup 6 0x18fc2d581a08013002410982af0ec5084e00482a9037204443c14009840a1dcc3b781b90f0600243bf821307ee00cc01a80b9021217dc4a58a9e801308143b9876f07ee06e43c18033006a0d6c35780b90ec600241d1875e80131dbc1ad82050ee606e43c18033007214d41d4867f11be00244da4205806600d401c82270efe08e447e876b040a1d6c135875f0a6a0aec3b7835b07521a1c2ff8431116a1dea15dc23911fd09ae102875b047200dc019803513621d8c47f8b4b04d61dba102c23911fa1dac113877f006e00cc01a844f139a1d8c13685890ebe0ab429a81b3040908e611c82d9147108e63c7822703720b643bb85950755089e1638777044e0aa411c87630876193c49382bb0b0a0b662d584b50ef50b1e0dc8783007e16443c7822705521d8c21d8649011e0ce215dc227055200cc01a8447089e1dec3ad81830215089e0dc87830426240c11387770b321d9c47c875b0ede02e41378037006600d41578b3e844f162c223877b11f21d6c481876f006600d411386a30bfe08e43b180b9055e042211cc1b9007e1e0a113c1b90f062944109c03f0ec506e60dc87730472089c10988ff0ede00dc019803511fa161c2c2876b0552113c297875b0ebe26c43b1826b84da31b2109c1b90ee608e4113826b09b21dfc28288b50ace161c109858484d72c9c36e8651006e00d41358763054a089c0dc8773047227343ad89b105721d7a135c6dd0ca208e41138943087508e63c582b704d608e43af426b807200dc4a2877f006a233454288d90ec508e62968227006e00cc2bf86ff0b862bd41034227844e1e2c01b803504d608e4153c6f71106281a145c43f129109ae15b878a84732b44113c239044e1dfc00d85ab0ef61e3c01b803904d624ec36e86510e5d09ae01a85270a521dac3af84630eb6060c1334239844e1dfc0dc8773006e00e43b1855b0f0e08e449d85270a521dac3af844b11b908e601b80350dba19442cb82a70ecd089e11c822703721dcc45a800301c6156c2cb8786847308e400d878e847308e42d5877a8473143425a8777003e28043ad81b90ee600dc01a890305520a9432586670ab62b4c1f28786844f06e43b9850d044e16943b1422783721dcc00d878f0a1a089c3b7801f0eee11f400d878f006a27d2113c01b0f1e00d42208903055210ec13689f50c920c2423a863d04d508062d585030a0a165c11341b9837212ec3bb41b9834206e43c5803500720a2c3b582390ede0fdc4dd8b370a5a14943af877f11b20802145c037006a00e429585790dfe1bdc36c894b0a2e15bc4ef423983721e2c01b80390eca23543bf420185861d8a0dcc50d0342007c11c80ad092e006c037878f055206e46018763087623ec52641b9803e01bc1548239015a00dc019803500721d6c59f81090ae61a942fb41a1896e1dea044c42f0051021613b8c248107006c4254055891e1e12029c0830f66068404487a5003e014c229808480a7014c02a87a28113014c25d87a2810b020c45987b280ab12dc3d4405381061ecc0298797010a022416a82d90f321e4c02a87b51a3e1e8405c83c703710156029879701061ecc04482d50f3209b416c879305520c2402a86670cca1774483828712f602b43d08b3d1405022604187b3120608043d481a101061ecc02987970f42007c3d2847701121b0c360801b0d3a241c3da8643136625f405682f10f021e62100c201010616ac3d942018106161c3d941a181061ecc029879703420e8c3cc41a184021e8c0d087b501061ecc04282ab17021994047879d09761352100c0830f66014c3cb82010f52111c46e879903421ed4042843501be099e1558920840306843da80530f2e020c3d98085040223743cc826d0556015418486670aba177423a848704d61e82100c7b501061ecc22784410f261e8406684d30f31068604183d6810f099c0084083856e0f62036c00111d501ae298857e80af034c55881c916d901561848a1080a70acc635806b00da01540298057034229a404380830cce189414585290f5a14140d481df04010a2e312806b00da01540298057034229a4043808318bd072e1b284228343068414587b3039606a402a805700d601b40298cab0a660aea145c28b00aa015c035806d00a60684655805500ae01b4029806b111e15242ab41a183421ecc00d803f0f6a1e6420682c70d5a0d1c45a87930f421e8c18488730cce2842163c1a10f6610340e581a9007e1e6417582c6881b00fc15f8798858f021c04182c685d71ea400d87b50c46241c047879d0b32234c3d241a183421e7c29b840c8343068428c42bb8af21bfc2e182bb152906861c581cb03e60bac3d9803f10e2146c28181a10e4633bc0e842eb839606a40438083059a15f437f85c3058f254410041cb85d61e6424987b3058e015402b806d00a601ac2828cab036614cc0e544938926155e00d87b489ab16643d243d780361eca175c3d70f66006c17543d7859a015402b806d00a601ac2828cab07ae269a249c28b00aa015c036805300d6223c2a485fa881b021c04185790dfe170c28d81d50576081a145c28b0f660b341ecc57d07af1c0c2e38c6a85d707b43da428b8b1e1ed40f6828b03e6146c6598d088517015402b806b00da014c12c8cab0f32163c3da851b03aa0a2c31182eb0b2e1e72145c1b3010e020c15f820084b3) (ReplayFast.packedGroup 6 0x15542b082cb04f612e4245848d00f10c562bb8083109a18940978549108901de315884d0816130c68d812f108a01bc3ed873d0b5e1fc418a88470aa6156c2d3884905f20f92037c62b00de01dc68d884d104e1cf42d5872713621f0c3f8821181721212037c06f031a1f0a037c2110fe2334c07e807708ea0e8c037883507d71d7430d8a0280df084403787f0874708441d187f084230844261814f00ee11d439e8d1f14062134056848484230d1c421407787d6209c10888ff0b0a20d42298076842308443f883eb104e006c2d5884d10860c244be87130b8e063446087c284230fac413821107d6209c41a806f80de01da1f5c45d09a6211c1f58817126a1dc21f5c62b109a134c42383a30fe225f4387869d07d61f0c097884506b62e2c209844f0ade2ed2269c62b109a11741f587c3025e211439e84d909a6205c29385550aa6189c3f8890f0ee1189e1ad897d0e1e1b4434e88a9035e11da269c3eb08c61f0a22ec3eb0e4e1f0a1f5c5770c4e0fac3f884d3102e2374225845d0ee1134e1f587f1025e211439e89b1074616ac42388430aaa154c1ad84b909a6106c05b81e30c5b158413344d38d3a1c3c2b0849287d702e409788450aee134c40b89f107d6189a269c57709a6189e041884c89a702e41f58983082a20d42b989c905520c245a243eb8d4619141848ca0825f1cf400d884d025e00fc3f8817192a216ca097c3eb02e21f6c00d884d108e04bc487862c825f04bc2d5877087d704bc2d5801b109a134c313803f07d61fc2313c6270f8518b63f8873d03be16ca313c847108605c43ed86270c962834327462782e21f6c165801b109a199c569864e89a71f0c421801b104e346c42684d30fe20334423801b109a05c43ed82cb0ca105c60b8841f91b21fc20b8c1711986331c230814e82e3107c00d884d0e7a05c4242441f831a006c42683eb083e1fc21f5c7c3056a1cf413683db106a110452283ea825f18ac31688470c4e1f0c42685870c7e1fc416a87db025e20d403b865915f2205a097c627109a161431688470f860ad4223812f1086194613d864f81c6156c312463f8f861cf41ed8485106a23fc0b8462d8c4e1f0c2c2862d106a12dc4218453104e18ac42681ed010918b62bb80830b0a111c42188ff104e189c3e1884d09a607b43f846278c5a189c423462d965e1f6c39e81df0c5621342d9894d0fe118ae2bb80828c4f1614227863e8c4b165c42440ef830e03bc08a42b98572226230fc5bb03c5186e69588a68237288c028811a85370b4c14d461980ea109a300c07f199917fe3e2883701ce34922fdc0d3155903e62b2856701f202422fbc5f7103114be40a852f107517de297885086c316142d58360883f073446e82d511c2107c14b45f39926045209bc137065d10de62a84368a130a4428445e58b2620122f0c841087a215a2efc7490ab61d322edc5510a9e078a2ebcc93086917562aa8a3b03c5174e44686488ba30b1c1354131826220da294c2ab0862192c29445cf8576078a2e4c55303c51706454823d036d02164fe84bb0fe101e613381e280df0b54037404189b201041c08b530db619bc03c400980120212029c0530e6516f600480530dd9001e0048053000d09060048053048116ee0298009130116de0298009128116d602980090e3d16ce00480530e550fb6029800907d916be00480531101169e02980090f350a8e004805305451696004805312a50fae004805307d50dfe004805306fd0556004805302a9004e0298009002509fe029827e8b1b00240298b0c890b002402984848b17002402987908b130024029892880630024029803087b7014c00483da826f00240298136836f014c0db40e98012014c074458180a634422b1c0530e6d156602985588aaf014c0048bb68a5300240298bc889d70024029898e892b014c24a44d580a600242f2449380a6002463343cd80a600241e6447780a600244cf443b80a60024344443180a600242b1440d80122c52203c00900a62da21ecc0530cbd0f5e0048406878f0024313435d8012014c1ae43ab801225aa1d4c0090bc10db60048a9c8683014c00485c0867f0024029833e8673014c27542eb8012014c2f942d9801216ca163c0090b6d0aee00485ae855f0024029887884d7002402985de84cf014c00485da8473002402985d480e7002402980728463014c2dd422780a6175a02fc05300bd084e02985d2840b014c2da41e380a6173a0ecc05303b106e602980090ba1068602981e282cf0d04432413b99b229943ef402d90ba20c443184d907f200b208bc85d10c613640168862807300e4211409d96ae11441b6408996ae2c1a01cc66b06ed00b6407802d0fc900de13a880e806b031464981168067014c004865504ea26ac51a8b3b0be601cc050809d0c5e1a5450b82ed04622ada014c2e505da04ec0b3400980121e2c15b857d0dee220c01b8035140d002600482270ef500261a382050012252c014876e801308143b981a103721e0c004876b040a130c22e85a70f1e00cc1ef87628067014c3b986630e1200dc01a87170e5e25f415582670c9e12ec0a1823b07aa19bc01484ea801308143b98009068e0682004c2050ee600cc01c876f00121d6c109877f06b6089c3bd80890d561a0c1d485350e4e1d7a113c205096e1dca109c0090eb608143b981b90f06))) (q (q (ReplayFast.packedGroup 6 0x165c40243518e06171c0f182050b76182c68742a7859a14b40ef82a70af50c6e1868c00857b1f0c40282bd181209d416ac0e509a9059e15b84c6816b02d40b38862816b07cc13e8b63016a18f45d240b583e62d8c42c827d182a0b541ea82bf15d61be431e86cf03661d241848555050a1eac146827104e614040a3858d042620b42f582c7017e0d4405a881c82cf216400d816685ab164c43240b590e221640d9839f08160b243a4857b0df21b3c31e85550aa602d4445805f03c6103433b850106be09b419e42c5937e1c0c2e386f911be0b3c25f89b50b3e16ec19641d78dee220c37c8a0b03ae00ca15ccacf0909086e61b85b2842b09040f14201812a0a82042c085081601dc1ef801f008208544598447040212ec60e83b2842b085403b808507be111c205801f008211f42d5891513621d5c017859701c6244c38784bb0c960c6a10ac8b300ed021603b86ad00ee16ac10a8585088e021410d4215805e01dc45a82d5008212ec03b88b308c20ae416a8041071e08543f788150fb220ec3e0826d03be14bc162438f80ee1c9c04242d580ee0ae4205801f05aa22d410a42d580ee102c00f85ab0b0e21d428d408588ce0b543f780850f710b5616a836189761f0216ac47d168d0ae657c8076840f09b434d40cd804e008c20c40778816081c15c80770b32038c00f8487019a000c6068c0b031e1c3c3848713198e177432985c716960d0459542b9896a081a15ac0970272048a092c1250c060aba154c0b9000d00fe1c7801f007e21f2103c20704ea038c15487f30816033442885970a45081e2058207031e0aa43f980cd003e2c844e482d50fba214448787c50572148c32489070b2e3242154c207031e1d0413e84850b662284231893516c1086e2ca8040840f1d0410387f305521f1445082b50b32086a15ac40b0f960102154c18f089e081c3f98741176a16cc2898851040e1fcc3a08170843713ac0714207843600fc10d88510552013c20587c5003e01041fc8b2109da20643a081f116c20ad43ee85f7008617e41b086230c9219fc103829f16ca12f4130827906fe00c21b0c3f911be241c50985a1047e0ab62ad80528553243c0c7421b8816086c00f885100822c84427855307f2102c3a08bab0d3a1c3c25e862d0ba9086e20580cc8407164c01e41098542191c08440c7803600f601e8af9018e00f44c58ba2818f00f457c80c707c900f610182a9007a217c411821b0fce080c06388330f9e1ac43fe82ad088e21045eb8b01019a2192156c03d10be208c063883304361f9c3e786b10ffa0e9c066801e84370ab41d380c7007a086a156c203007a031c22388c9109a086e2ca821a855311842278ba284070d841018cc30fcd080e154803d1046217c29a83930746166402084b510ae16ac28d81d5007a217c0d982ad04da0a7c32685c315ea080a1d1c3930552038c01e885f055a1c3431d88830cc104be097818487271ff415480c701990aa61b082a90fce0e4c46e87fc8727031c419801f00820fe401e885f10ca208c1368cc50e4e346a154c0c7106600f41b08a1b03e61b34063801f008224e42d5821d896a215a063c347018e0d842208ba2825f08e430640c7831a1f9c22d803d10be29fc15482d70ffa2f9c13680c7108204bc4328935104614d4552863d139e1c341c28256825f09b42e98898818f29fc16b845b0b0a16ac00188110976103a01ec0c7068e04bc06385ab0b0e0aa435687cf07be1ff4419803d108208742cc83bc843b00f446d412f807a04bc00f88da825f0d1c063c03d17450146300831c807b109401f803d0f9e1ff445a8857018e01441c98832818f22d41d3405188820d8201ec425025e0e8c4b9844f12ee00fc02888b5043a10cc65f803d018e332a212c8b509890b1652782c48747331c1d188b506c211041f2c01f074d0e8e45a8cc7007e0d842208cbd0b320e9a1c7c935003d04be1c788b508960d8437d846310ae000c4088599096a04ba1c9c59911de038a1c7caf91745096e12d8d08870b165c40843498c520aba0c7c18f0ee10c5605980bb0b9d063e2cc80e3062a07b40c7808f0c9225443974315862a1664071801f031a0d240c7808f0c9219942ff84b7180d0d2618a801f031a334c02781f106910c562cc80e30b3a0c5400181ed003e2e845008a0d0c96199c2ca855b18090c563ee84b70fb102a602582d30f4e02a208dc2270c71042e1c7839281070c2414687ab015a14041a5842480df01bc020884b059a15f438185c702ca25c4020884b059a15f438185c713221cf437c89071476247c218816b02ca020c11885ed03c60b342be87030b8e0ccc38089270dee220c5b282a505420ea40fc827911da042c05e40838082212c2be86f711061be446f848f07a62f64209406f8082212c166857d0df2241c51d84c30e06171c37f8683106a1cf426084d50d7e1aec13085610c1e19e442389910666017c0c28935102e0f3c29b838480830c54071806f0fb604bc42285770e7a020c42680410fe206cc13782bf07d9010608d884300de2be440b85ab062a038c3ed812f108a24541ef884709b2010444f837b1669010641a811b108601bc3ed812f108a0f7c57c88470082205a08dc4c300de0c54071800300ee209c261806f07461f0c16b811a874704bc4228577010621340f68847062a038c03787db0e7a) (ReplayFast.packedGroup 6 0x7d60c7803c837706ec04282028377166400686e30b32003445980c7010a06b6223819b897620920cbc25b04ba0bba0c8c59102d300bc01e414d829a0544501415583560b620a7c023004a0a32080c0e3101d01061618b24803302842be400d801a1fc400c884d0082212c161873d0896028648f8430806b0f4c2ac403381420baa00cc0330bc900360068843097200d43e18033003204044264019801a210c0c1804110960b3c39e857d0e760064380870306161b142e3833304a229d42494101801a210c0c1804110960b3c13e859d0afa1c0438189270d8a171c199832f04a216ec11b86310cba1a3c188805b028a05242658a3f07cd00d601988050b2600d204cc099040101c62f782670202095415240358082212c15b827d001a210c39e884d00e2209c68d886d0032109425c8c5d006a1684185815480e30104425800d1086213403882b70066201439e80d3171207ec23a83dd06262f340a781a90fb606ec0fa890d0df21bfc18589070b8616e4207849282ab16940294035909a003468d80350b4100ce020884b056e00ca08cc3c70656180c102822d05d100ce020884b001a210c2be87030b8e1c0436284b90e7a00cc0c189a106660bd417b85bb14ea078a019c00d0082212c421857d0dee12dc44184b90df2001613a8033000a0baa05ec6d31645011e2b784f7175900d607e804110960034413873d02322c842be830b061a1be446f8553042617ac01a84131916106a01ac7f101fa0464020884b001a210c2be86f9008e1f6c169830b0e7a0c342a9805f0d26084c2f581e30e021b1446f859d06960d6c1aa88170a0e012c0bb81550322001405e8925089a00d41c483ba82ab154c1d48b1b02aa23b2023c30b0e7a0c342a9805f0d26084c2e680411096046400688430afa1c0436286ff0b861be446f86cf0a66011c0d68196808f23942838047065608220a7c0d3177504ce13982c6824b106c1ad850680e300340a7406f946a10ea006c04110960adc2be86f71106003442685930b1e20144248a0b0ab607540b4400d8082212c15b800d0afa1c0c2e386f711061be4483840b09861cf451d8125061601bc21784bf06e20c841a882550e9d01be020884b001a102c15b857d0df2241c38185c71476049418584c30e7a01bc21281e3040a1ae431984c100e2066a092c32f065a168411d8393078d040e21e86ea81170dfc28b400d8082212c15b88270986022c4268593100a00343f884e7024a232a045c0411096209c15b827f0266112c39e891f00261fc408182f10116010409c80d5043f2b84034413985320a540e68bf68207010442582b70206205c41384c30e7a08c43818c61068504ce020884b056e040c40b882709861cf44028133001a09d43f881390af61be410f8342827301044258531037604e4422427f84fe08ac020884b056e130c39e857d0687317417dc3d5067109fe0208103102e209c099823105e20c243f8827f0117165c045427f839e236414942318082212c15b85a1121a1c3c3898531037614ac2ee85c705f62112099c04110960adc0818817104e130c402800d05f2244c3f8890d0e1214c40dd8125108a17ec3ed4103904e01044258103108e0adc099884d06861be438189070b8e156c424823108ea244c1c74231826621341f9845109a205dc19782f9071d022e020808b1095040e020884b056e209c438884513ee20d428684c30e7a0f143ed81bb0266213457586ff0dee1c0c1f985c31106171c25f855518ba154c2a48569046210ec12f860d0b7229f41998185020609fa1e2c3c5026621321e2c04113ee20d4425873d06861bdc48f888300261fc402b87c316de2c74503857303aa289c36f4343808221b442543218232010442588350e7a28ec03c41cb8396186217dc7db108e0104425850d056e1cf4276841f058b0c242d9826d0c2d03964d580e501c2068215ec26d146907d608c80410af6212a0ddc041109614dc299881710e221120dbc553040905a628d8846827323643ed4125900a220c020884b057a09d451a411980820adc42540a988b202a4644409585e609bc33386650bba195414382e51786094c0b4809702720492006c2f304de0b8c020884b0586046416286f90dee1c0c0dd834d0c7a220c2e38987050e282c4d58217065a00340fa809501fe06da162c04112c2212a08cc04110960b0c2be81190e05089e31882648377010442582c3100a09bc17986f90c7a0a1c38185c70caa12fc196832f178604fc1e38097154d06de07682650c6e17d20cbc73d047a08c42f682050d22078c1908041109613fc27d84f50a92102c2be86ff0d061be446f81b7075207cc20984170d2a121c5908099032e103415d883501fa0bec0268817088a0fcc3ca81bb0ded065e020884b047a1cf411885ed03c615f437c88df07ee065c22d84fb09ea105c5948099058a10320ddc3c50685065e11e82270c3a014c0dd819709d22c1222dc34b035213fc285884488a71394163444b808215f442544258082212c2df848f12262014207c54f0c4903ae07582a0881b105c5f880bc80f30dc403c43e584da266c2be43df9066242c41843bd83822d0200ac48100290ece2a98588874f14140e7874a802b1acc00a43a3916e0f5a1c9c393090211f439a820487271cf4413848f04090d3638185c70dee220c1a6832e871f)) (q (ReplayFast.packedGroup 6 0x7a053c39f0a060d2c1c981cd074e06b41598201039e0404049819103da07c40c68043014e0cdc1b4897300d2068c09a83f701ce02c42ed801f09d20aea053c3a70406029c2818bcb07360c841494093872607b40f8840b02a206ac1938291035a0e3c13e8ae10a0a23644ac86e91836071c10082b300ea04d4049808902722db42c081a3062606342f580e7006e010c0608108871f0e4c1938291035a063c13f826d03e20d4652783ec85231c742c980f706a22a84148850486ef0fbc282432782a20e4c03b824301ee1c742518351064e108a1a8c43d068b12ec0d143278b26128c2d48427015a0c9c1e0800a864f0404178818f04fe28541c7835106ee18ec1ff8345110610dc0d141518726114443880770b52128c38e83f3084e05640cc82490ad900fe0fd836b088607ec3b083dd064e2f4c0a881c7007d0f1614a8299039a080a1e1c569057e140a03fc5030a0a21c403f8bbf0a3101fe03f85410a350ece2c981ac87270e4c1d943bb8ab605a21d9c20703590e4e12e83930b3a06ec0ae8409002d0e5e136818e872713b41038076871f063c13f89b686fb12d40fa42f785ee1f3a0edc35903b50dd61fc8b0b13650ace15b82b304010d461378582868f14c4681434383120c0426843338ae20dd2151c38105450cae1fc8a2486532ee40ae432788ce12ba190c4670b3504ae23384b0801b04ac0064315893e0032188c49d00190c0624d800c8583126400642bd892e0032047c571011d0a7636a829c85630ac415e414d829a04020a9c2c102a502c61fe80b085ef22ec0d642f5888603c2174c5130b650666228819885a30b444b442e180460c5216fc0270b190aae1558a4c85b712ac57442d793b206b2161c3f503e10afe1a28722852711cc006428f8ffa0b0c0d6428b8376159201fcc93007d005e00b8acc8273005c09c4283802e0f7a13fc01719c5097600b8b9c83a7005c0e94037802e00da121c017050508de00b8a568463005c653422d802e2e5a114c0171879087e00b88848413005c1494207802e1db2101c01705c1080600b87e483eb005c42a41f1802e1d420f6c01710cd079600b82de8377005c2d641ad802e21aa0d5c0171041068e00b883e8323005c418418f802e1fea0c6c0170f9905a600b886282bb005c42e414d901625144044127896a045e2ca800c82230f0c23840ff80ea1864461842881c708ec0f240d9802e21ac408885f14861f9a016c0170059031e00b8116818714c435440a58a4a0362047c4dd09be03a2042c017056e0f4203bc0171751014600b857910d500fe06180aa807b1fa4408890b0201007e13a8afc803728cc2a34017802e038c00f8077000601dc00d803d010a005c071801f007e1fb400086651a0e063c2278206807f005c00d803d133a049a00fc08f014a00fc16b801b144600f40638085003e00342598825198e0142063ca01007f031c05280ff007e013c0f8814d005d03fe00d803d014a00fc0288126807f044413e808f003621c401f80fe822304440a6819081ff00f407f8085190905362ca8110824f01dc0c74111811e12d400640ff807a021403b80171139023e0478077024e1f741658741002e038c00d803d010a0be441480ff02222144028887104ea1bf4696884f04c60cbc0bc83b28223049c088808f01fa0b6c052c01b0149044603b801b007a0214414811110a2049c3ee808f0e0e20640288659106d04460938077002e038c0888002824f031c03b80ff002e02144ce882881ff01dc00d81f481ef1644006408f8036023a057c59101ed023e03b87c5007a021441480af1402023a057c0770f8a00f4042818d1051014600d803d010a01dc00b80e300a220a43eb801f105a28bc607405180ee0142047c017072d01de0638085068e01dc3f681ed018e021400f800d035a22ca03bc0c7002e038c04786650c9201dc04283470e6a1c9c64287bf1356121407f842c80ef031c042834700ee1ab43df4077818e02141a3801701c61f5c03b87ed011e199457c881305f20afc1968261065e1a9c137873502a622d441283ed0b1609ac0d580af01fe0df41634077916a031c04283470fae0d1c0638085002e038c03b85ab122901de13a882505f21cd435e87bf0c92192c48386550cce244c18084bf00ed03de25d800c80ef0f542c44051802e038c02880770ead014600b80e300a201de500800280a3005c071827508822a9448383eb08ea006c01e80171226038a01dc1a30485005e10180850076005c2cb8bd5068e063a00bc597002e006c0b44017802e166445a801b007a01dc334401792b2014466e821f00a200ec438801708821c644538d2301ee1c446908c4505de068c2824051802e110401d8597114e2fbc07a828b0852109c028806302ba348403f822906520bba028c8a717de16642208d1f116a0a3a00bc14d0b32005a01dc1bb0076049c100820910e2140c282837306d61c140288441045a0bbc1188cdd1622138c2134231840200ec09382090376141438288710a060dac028822d05de16640948016845b1bd41938932802f005c45342018b2e080401782028403049c01d8505049617140e841278b2602960f6803c81471664006403b8b26028c49a81bb068e06ec22080a515c225dc2cc81eb0e7e00ec1b58cff12ba032c09340a38376080405182098b26108401e42018b26) (ReplayFast.packedGroup 6 0x15f437c863d11be069c0208af309ba011e170828909e2011a088c1b5060a2752004c3f911be104c1aa8415117e069c336869504ea0024302868d056a044207bc5f501d9003e26c85250afa1be4367893101ee09ac19f800f036a0cc207bc4d90a4a15f437c893116520eac15740098ae61b9c004400b8b1e002c1c980f70016164c1b484b5100e0adc111c27504450b9e1ec832e85b71adc5c34025804e008c01283990e510b0616187288563245c39c42a184de0bcc56e89868537202c3fb843b04a2320a14cc27305be31e42804269859a2b8a119c3f908fe2d9a005c58f003e163c0054219910600e425e856105420a7c13581e10a2a144c28883a3053900e644184bd00dd002e00582330072164c10c857d0df218f42828c5914c22f0210cc3a700170adc01c8b9f0b26002c07b857d0df22f541fc8a0918b100e62c98039043208cc1d382439662088e2be86f71106343210cc0f70016043c15b857d056e1be437b87031106171c25e82190ae2343210cc2b704320fe434a8275101a1ffc404872d0abe0d6c298835712be0abc5f8816f0409086632a882f1002157c13a826b0d2a0e8c23782c0840f2d3c3fa40398b1e081c1198223040e164c005857d0df21bdc31e865517aa3164121803904322f02121c8830b26236444a80f68447081c2c980f7044608ce13f88d90565088e2be86f7110612ec3428d0c84330bcc1a04207801603dc2c982070071083625d883a840f146c0ea84bb104a2a2c40183f9056e1c6a0ffc04b0be507a60c28a7a83af247447189ae83a71b3c46f869518f222a20e4c2b71415070e26184d4834f0fe44b240eb81d601ba099c57104da09dc1ea85c081af0d3c007400b8b1e002c00f400f84e204ca005c00b001e09fc06b85050352069c2c980f7114618520d3c00b001e25d208fc11f178504c60d788a481af003c103800b001e035c2c9813101ee09fc25a89f71902213c40387f310a2149426c857b0df2195434a846f1785069649a87f68263003c34b40d781ee035c007837c81af03dc2c9800b001e09fc25a87411902213c40387f3015e0bcc2bd86f90e0619542e382e719060cbc090846f078e0db44e240af909e14c440c40398976307441d400f801e115425184270b26002c2d480d10e3a28142b3400f89461d0c2c785930072003c05740398b52128c119843d078200e41bb85a2807310f425184230b52035c01c400f80162cc413f857d0df21bdc31e888317ea03dc25d8361097a1fbc41e88030562323c3978a6305e609ac070800f058d002e0d2800b095604c45c481a70d2d060e37c87010e06195449385c7178e0cb4197816504a213540c1818102321eea098c58f034a0c5c00582f104860c9c0d381c305b615f437b87031106171c09884b713421f020e1c1a7034a0c5c00584ab0632088c12141a7834a002c1788243064e16a41f8886d0e06171c196825f0ad506962c781a7034a034c22c8aa9134a072418884a9038610a41b28337192622f41b441c9834a32240d341a5834e069443881d3039212a20e9c1a7034a2aa407b8295084e10ac14c83b10406083428f8368834b069418881a70e3a074c49a8368834b03540d381d303fe0b6c034843f0396070c104826919da069410c83b50ad1074e38e8696834f163c17681e909520c442518243064e069c07e80d305360cdc2178593096a213c3ee880703ae269a0d3c2ed03d212a40d381c98532070c0e441a785da128c188838f095210741b4804f08660e5403a81c3034e08220e4c2990392074a1c7c2ed09460cdc18842ed8b1e1c741768696866f12d43ba42ed8e3a090c5c483370b26088e07b84b50e82213c4298819100e136c298827512b62ca437c84bd08de157c32a82ed04d6088c1eb4369896a2cb219bc3c501aa1ba218cc00b062e0dcc284842a815f02bc0d1429b86320a6a193c08505662a6c27382b704b90c0603e8b5a858b09fc2be42c184460bb2148c117002d049e0fa8127003d090e2c7801e83db112468a40c9889203242eb41c7820206ae2cb801e82c7165c0804151822e007a08ec4bb022d04262cb87e881d31bac06880888193112437840b1857a1a02031c06700c604aa049c2c1060201a200fc01f0146007c1d980c90126064423e81ed005e0fe40f882b30a060d2c05885db14760c34387855d0d3a04fc20c40c9805e024c0c883f903da07c429d88d90aae063a060c5db0163157c12040a7812e106203bc4070bb500b620381e2803f007c13f818f020207b40168077035a13b40008665035a07c4218855b0bba0b12016c0f7012606441fc8101003e063c179803703da00b43098ad6805b040400f818f05e600dc0f682430a86141417281a91a16195a00fc101006e024c0c8839303da007c03b82430b5203dc1fc86130d2a184432b86490d3214fc17885a308ea129c05382b30cc200b2053c19104d207244958299046e270200fc50503da0eec0e682b3038e073c080809303220e4c26181ed03e20e9c0d685510a9e0be41c880a703562864034813501920814305810f03460fdc00f80df01ce058c055855d08fa0032053c1ed012606440808037039a0e4c1d38391035a0be42a78551056608040e381f1014e031405881a31926112421a40b187ee007c06f80ab023a285c32b86550d3a192c543866516ca26bc074401f8a76)))) (q (q (q (ReplayFast.packedGroup 6 0x16c0128533027613bc39289350fb20ffc2ab40258af61be448f86cf0c7a0094009405b80160cfc3aa82d70fce2f9c2bd80d90df21c0c17186cf0c7a19b42e3805b047602e202dc05b07a60f541e58501073215bc26f84dd167211c43028097058d02e62bd87030b8e1be431e802d060e26f409f832e805b002c25e8755005a1562057c5970fa501be0a381490519012659d806e808f0fcc0fb400f801e0124093400f8016011c3f688331056003c40984d7123e03ea023c27f00160124023885f1732242c3fa40478092003c05c857d0df2241c098804705ba02ba098c00b0afa1bfc34186f90c7a237c3aa88231436215c29882db126216f41a3878903a615c426e804105c1011e2be86f911be18f42aa80470d9e009414040478ae2011a05cc00b0ffa1ca43f987eb090e15f4298835b01861be437b84b90aaa154c486857311be220c20d814500c3081451a82ae801f09fc005800f1066069c3f6400f80160124030800f10be2e64485400f809215f437c863d120e237c0308131001e155405c8bf5008e0a0429282dd10a1003e005857d0df218f446f875510ca215c2b084b905b6003a098c04900c204c42be86f911be24d415882ec8263012449a80548173002c2be86f9120e28ac2aa88df0ae215cc138827301720b7c2928bed0825011e2b784df008d03b608b802e80ab002c5d1404789ba0154023406180161ff439487f30fea121c2be84b90aaa1be448385a1061a12dc2db81a50fdd012613f804900c206440b4815d072e002c0d68555001606b42a9818f017607c411480ed07fa0fec10982c7035e0a142ee843081db1364309843081770c3c24880bb168902e636788df120e24c434a855514560a62024c061009220ac00587ed106620b429285790df2000450f8800808b14942bc86ff0db215842aa8683070202942008403127615cc25f85b704ce0f340ec80b90b960b24022405f8802100c02f40b9861e24340a3822e80bf017c0f1867705760d7c098404980160184103804910be21643a280b901fa09fc2be86f90002001c07640b98016217c3e38ceb01721be446f80010c8603b605188088093130c0308207009233ec0a080ed0af2136467d86f90d9e234410a827f126103b63a4881d06b603b42b784df09ba0b141a34141801633ec26187551046286c43284d901db15e44af86f90dfe06cc0d781b511be074c34185730b7a0ea402d85cb0d1e11dc5ba814915b60112024c20700c201240a080ed02ae14943a480130bba0a3e27d8b0282af018410380490282055c07642818af61be448389310aa6155451581e30752283a0abc27f00c2055a108c4650b6d03b60058865001613642928755085e09fc07e857b0df21bdc498888304da1a541fe83ab08ca03b20a0c207009209fc22f83f300c205040ab8b63009617f467283bf070e0de42be84d10e0615a418481770b8e33ca0abc57b0df2247c36788d108610506005828f0016018443284d917ae081c08986ee80930e7c103806104fe01240a085250f921d241084141873e0a04024c00b0eaa1f3c43280b90a4a13645b5826d0df21c04193867311be18f449884c9124e0fec0ab83a9036606d416385cb00920504109835d11610a062bd86f90d9e23442bc86f90aaa237c2568931042a15bc2b884d900aa2c6c19987c8842b1554256855303c60ea4594827305be0a04452420780161fd403082070fee1ff4394827f0af6158437c89070aa60cc408b89b3047e28ec10a406b86c215e2030c06b069e0182162c5550aa60b82030c2c500c204740d1433b801606b40f885b4858b007c030c00b00c220cc3f6827f034f1cd400c40fb8e6a004a030c2c504fe01ac0d38935067603ec09d857f0df20d54005863d11be1b3c42f88231262018207dc9e90191018600587e717ce03ec45488e500c21eac1ea823f05c10da625f8078834f069c13f833b00d60d5607e8365022d069e005884117ae002c19d82c504fe217c68281a7022d0b1600587fd0e520cec03580fd06aa0b1219dc06b069e0cea1b2c57d05820d8600386f8869f1124078433b805e002c198884104ae3412035c00b00d607c40d6818f032208440c6406b801609fc1a7806b0e6a006441942ed923e004a035c00b069e0bb4035885f0f8e32bc56d82ff011f165c404406b811e0bb449a834f04fe0cec1b287210f7a01ac1aac6f9000e045a19dc00b126a1f3c41180b900d61be446f832b022d0bb6005833b069e09fc047802f0016130c3aa886904ae1f3c13680b9064e0fe4087882300d61be446f863d0a9615344f882ed19410d3e13f833f8afa1bdc44183310a3607542cb83a086670ccc0f1408f8016023c0d6818f032206344fe81a2811f0d3c047811d1049023e1aa827f067e0d541a7827f06c20b042be86f90dee241c4418a2b0aaa023c1b2c0b906c9023e3e08371011e34121b2c27f0afa1be446f8643022d0d8600588410f9e039c4f9886c86ab0d3c0408116869f002c1988b8304fe00bc1a7433f8f8e20e407383e4866715f437c863d11be02e433e83a9082e0ccc19f434f8016217c12b87cf17ae09b4193433f864e258c138827305bd0cc60058b32864f02e427e431994de156218bc26b07ae1352188c26b055e0b1c102847b11250bb60a48494856b0fe451e40ed8be203b44c64289837a114c34a41a78ae2) (ReplayFast.packedGroup 6 0x18f432a83408033006439487ed0fee1fbc2be8c5d0e06171c2b0823b06d10066036872d003104be2b0812e80bb01dc00784ed043a017410f87290fda1fdc3f487eb0a5615f462e89e70e06123c113c5c704760ab210fc21d022e01b462c421d82ca00b40f981ae80bb017408b8bc083ef11d44804091869a158426a405d9816000c21784c3044e024402e857b045a000410e866510c2157c10f4091800610bc261800f012207dc000864904de28d423284d483ef11140fb4227981614e4048857b044e08b40008665043a2ebc14d422d901609a43e94227812215ec0078539000611140fb80010c92199410e84650535087e5d784d483ef0fcc2d88a190f760d0c67f40778522028c03b41198a5a14ac3ea40778006003c43884c300ee15f437c8703120e19542e381f70e5205943f487ef1816303425f86a107aa317408c832c83ef1c0c2e386ff0d061be431e8091028a04440848055005a07dc2b084bf190614ac4c381fd0799024637c863d118e0bb2047c95d125d01de001800f166201dc4ae808f0fee221c3e8408f817e06b203bc2bd087a2afc5838bef0869017637c800118b1000e001837d02a2000e11384b50005008e4bb80910ac9000e01180030046028c5fe402380ba008c0478164804715f437c80a3120e30340118487043d01760f9807700ba059203bc00f15c201dc67f40038006028c02a41b984b21c142824077826a12d408b80a30afa0b040dc87f9097201da0dcc6f9000206e4406422988fa0fe44bf8006844f1fcc08d87410031087e0a48001100106e637c8907037106d62cb8bc0833f247c161843082e3165c60b40238fe6059460584c71819003e011818f001e07c40b8816681370f6c0c6400f8046063c0b381f102d2003c0d1826d0a5210c4200864b0ac5003e011816902ba063c0cf800f02ce07c419d826d0ac216cc242852907da078404d81b5043e10141eb82bb0c6a09944c48665120e0eb42e4421f887a0af415c41c785de291c583419f8046097401181f5085e063c0e384b902ce07c413780010c9219940cf858b01320baa0dcc4b903710876000864900c71444505400b8016018a01fc00b007d085e00582f6842b002c190412b801604aa109c00b051500f6005803c8423002c1414207801617820fbc00b188d0766005832a83a7002c50d41bb80162f5a0dbc00b04ad06ce0058bea8363002c66f41af801608b2028c00b00a106b6005821e8057002c01541a780160c8a0d2c00b05ad068600587548327002c4344181801606ea0b3c00b0359059600587fc8297002c3e74149801620ca0a2c00b10c9046e00588568223002c411410980162102078c00b063d0296005885e813f002c3f340558016204201ac555036d008e005802310be00bc475800b0a72008c3fa885f0e8a241c31e897d07aa0ca45818147047a014a019c1a1053d008e01a8023006621443fb88eb00162194184890702ce25f2019c0350046003c292857b0df21b3c468800b0a4a00cc3fe87f3008b155425c809f0b6d00ce005804510ae02940198054814b14942bd87030b8e0c1c0c0832e806714942bd856109720abc2f487030b8e1be431e840b00662c940c9827310ee29ea019c5250af6158425c82af040a31a421785250af61bdc26c88830df2283c2b98033191d01be2ad80f0808b0114292857b0df218f4187890d016a06cc03740458a4a15ec2aa86f71106084201ac035008a008c05285250af61be436788d103e602d6292857b0ac2154c2aa87030b8e02d40b28c5d0236038a05ac5250b6e0c3452c890c815f15842a985550339029601a88eb00461fdc31e828f0e92020e176857a80bf149402083030a7901062aa84bd0b6d00d6005802310ca050400585390a4a15ec37c863d0d9e1ff401a8117001613642b087fd0eaa12f413583d7141d00d600584d90a4a1d5413881af0cfa01041428501028a00d2022c111029204240118cf10df2241c5b186cf11a21c0c2e38001001e02d402280af087a020a022c5530ac21554261840b029606cc041845512da16dc02281530f81011626c804500be02920a5c9070aaa1f6425f897d0b6e099c113831a810718f448386cf0366020a05ac7e1016a25f2084c149029604220cec24103c6055e186853c8297008c5b187f70af61bdc3e88883003905260178111804633c437c86cf0c7a0504005853910ca1f9c5f3835307a61ff41c2800b0eaa044418c414180162ef2098c26f11e9044617e88b881e3002c150881081b3220c310402380460cfc05fc57d05820bb2012c2bd09a2052c149811707c227fc2114023867e008c012808f83e60176051802c80b3002c5ed402d80161d54408826f05e602546418baf065e09442dd863104ca016402e82170bc60462012c02301da002c19f80a301b1008e005833f004a008c42f802d109e11e4485402d801e016c04740238afa00b419f86f9123e008a02dc43d0de214640f589e916ee03d421a40238c7a004c01182aa805b0cfc007800b043a002c01685311046043c464402d8016130c2bd86f90dfe1c0431e8683124e044425d88410bc2043c411843301e210d41bd87cf01be23c401683d3079e0e92012c33f004a016a05cc0590362098c11a828d066a09cc0c28b5d017d016e02d813b126a023e25d883880b7002c42f802f0fbe06740474025867e)) (q (ReplayFast.packedGroup 6 0xf6019802d013600cc005807702be00b4001800f007a068408881490a560fe41ab857d0df21c0c46f863d0b8e08cc2b0824104d6182431881e3060a01e40a580d1035d01e612780d712f500f601e81190af61be44838411017100f605f857d0df21c044938bc7007a02e2019c001036a003c0198749028a09b41a84033801603840018077087a002c03e802d001e020c03c811102962e3437c86f7110600ca03cc00f121611d455f842712ba33845f78438801700b400788710016026c3fb400b8006003c43883f300ee00b403c8165035e05241fc81a102be002c0a585b1138609b437c847f15b61a540de88df060a13942b0831080f3000c007887107e601dc016807903b61fb41fc847d0e5213b400587b9137e258c37c88df120e104c2d0855b011b0f4c185805280f3000c007887100ee00b4184807906b202b423e83f9121a270c0594079888a21c41f9800b00f2023439a85110b6501e6184857b121a11f403c400b888a061c079804b09a2002c1b78c71022901de00081b500ee032c0788749028a20743f080a1137103c6065807701c306bc08c819f0af5036e2b0819c819704bc03b802d0006003c06581110a5615ec37c86f70e0618f444185c70ac212f412086090c6203440a58033897a068463e826d01c206f401940d183e6130c07e80830292038c136891d0309032e261800f09da02fc065857d0df21bfc38087030c7a1a0c49385c7178e00f43df88130422054c18485610a561204133819d0ce21a3c53d823d07d20a3408283628197003c21e830901961cc4009891f0b6614442bd40cb8a56243423a8abf084e108c4ae80cb06e633fa05fc00f01fa020c1b280b9902603ec29589ea8107023c25084a519fd01de03b87f70002165c5a640778006003c4388001005a01dc041809a816714b43db40ad8e6a086a04dc1450d9220b2041c59710e2020c0a4814b032626fc1fc84e10225020e041808d88fa0fe44e187210a51020e1f98871088a15f403cc7350df21c0c48385c7075a25f42b0824108ea12040f1890114f501de001800f10e200b403b80790e92051441687e108fa16ba03cc00300ee06bc0078003005a01dc07e8871098601e41fc80830af614b43928528810711f438540798e6a1f5c184852d04d2243437c8703090218f42e38561097a02e40ce407787e617f41c6808680db0a8c2bf403d91be0aa432140198b2e0502000c02d0032059c0f8818f02d20404137800105fe192433283ed0ac20cb40b782410c6208c413240198032057c016803d00f206840b2814504de01b4088852b0af61be431e8655037a261c09881b30ac2065409085d080db01e40b2803d05e609bc0a281a1003200b4001800f10e205241fc8adb012a026c0a58445065a0cbc0c380f3016614b404f804b064a045406d8174807b00b402a87e90e5a00f40368082803300b400184c30032059c0f8818f02d20404137800105fe19940788077097a064425d858b07da2e04196816f034602b40d4813f04be16ec0f18089049a1204110808c80df06440b38aef03190066016801900f205940a281110a5615ec37c863d0caa158403784bd069101e603c8475130a3032036c80b0a561ffa00cc02d00da0254036800f10e20062036c003088a003c4388079005a01b40d08165028a01540a4826f07f20bcc04d832f065a2b6c0bb825f029602cc296809f0bfa012c1c6838906de0044095815b03fe079c0e08ce881670fe4137857b045e1be405989c5037a139416c83c680db003c438807908ea00b403687f70fda0fe46058c0d121a1c3c28788ae80db01b401ec00f10e200f203cc02d00f2020404a806d12cd01e603c802d001e13b405f872902ca1fdc3f487eb0a5615ec4f3870318ba120411340bf80f200b405f81a1028a0154088826f0a5615ec37c86550362047c2b0846f02420a2413540bf80f200b405f8c0b005a000c58380ad16620a1c5a2863b0c8a194c2358469128e15d4405872d05d102fe036880b0e5a20043ff892d0a5608a437c407980f2003c438802d0032025625d810880f3000c007887107e600b4222807902ca1fb4605847d1202157201ec055100211f401e4079801e000c222802d00f20254137887107e605140a482f307f2026c480832e8137199c48f86130a1e15ea04ac003005a01e4605844507e613440bb80010cca0cba03cc00f10e20154405872d10020fe4294402d814600b202ec09b034500b60168101005a01740b3818f00021924330402d8146017400184c3001e13b4016872902ca025403c840b0afa1be43818c5d120e171c606823b05f501e63f781650e521fb41b8857d0df21c0c62e88df120e171c03c823b00a501e60b285510fde1ca43f6816d097e157c03c4095898610bc1a787b90afa1bdc4418b31146a0b52016c05d0a1a000c007821d017e06840848055005a0bcc25f826f012a320c19782610b760f1c21d860901a2052c2be86f90c7a0f8c4fd8aed02a9034608484c301fa03440c281d70291034657082bd08aa109c282892f01a2115a10ec00300ba043c1a780bf02960154016811105e609bc0f9853715b624640a480ad057a2c1a097c57d028a1d24176405d814601740a840bb967628d426a407782ce000433282ff04de07c405d84eb175e04bc197405d80ba01dc00c8165029201542be82f30df2) (ReplayFast.packedGroup 6 0xdec01840038002004c00188d90359004e0098003003a202c17c8275005220b44d983750e12194c01c85450eb100a613a82f910e2207401488610afa247c56b4029800214e446c80390fc21bdc4dc401d8026000c01d801d05f200a4022857b00ba1c244d98bd48053000417c84ed0a72236401482690fae09d44d982190e11007600080030076236400e403b8006013c00084ed11b221c4019857b00761bfc39887250b86253a027c0010e5a004c00188d910e208b43e980330ffe1bdc44382a70ae215cc13b8279053a158425e837e808b1be43818c5d120e171c489855b097a158411d83d5111d00a617c86f90e06317448385c71366244c39a8028803b004c3968801045a1f4c23e83f90df2247c296890d11be0c2c18684bd0ac2067411c801507a6181c05381228027004c02c882d003a2184022883b10da0dc425f855f18ba3102022c059009e130c2178045119500760008059101609d4009882d009e130c00184ed0a7223643f0801d110603ac022401d90161d24384866318ea2a3c4c8801c80b3045c02c88cb00bb220c28881c918b1013e009804f00ba14b402f87d70fa629ac3ee406191b2000202fc00111b2000a009c00100be0af460180030162004c20588d90afa1c044938bc70e06171c37c89070986000c276803300c21f8463a8c5d13220bea030c57d0e02249c5e386ff0d0600ec26187d30f761ffc40184bf0ac2010c1c083cc80bf000c02e88710002316c027405d809e016600184ed022e31642ef803a809f202c42882f90e7501061588734807b1ba400040338232207429b87e0802710f415e8abf084e10cc180818a8007000c0098095022e0502009c01310b215f43a286f90e06317448385c700662f3a01dc57b13ce1c0c62e85c70067156c014c23b003b0f54029401380261d2440582f90afa1a843818c5d006a171c1e3832c8027000c292857b0df21c0c36789070b8e23442aa8561003a004c401880114760da200ec5250af6158437c86cf0aaa234438185c700060074009c05f002600a425f8c5d0b6d00a641b82f9175e070a00ec001081614942bd84d90ac21be4367855511a21c0c2e38701124e154c0018803006612fc13585b70cea0c344868475091a051c18d8143100e300c3dd810d05a207f40fc850107060532002c00108a2072a001c003085e00a40028859101220ac17c82750e7615f437c839d012100160148003009e00143a4882d007633ec00e844507e6010426182f9085e00f4384866318ea07dc197401d8e920072002c029009e10bc292857b0df21bdc367888311a2155400280130079013e405872d0a4a00cc2bd8555054e31740b585b68053000c217814500aa0294014814909b2149426182750af61be437b869507f200f2022c80b007b09d444180ba80770be42bd89e70e06317424785c70aaa2ebc30f832c803b15f437c890711be1c0c292880b10a220b42aa8487152e12e42a9820503c613e427d84ef055e104c2b983a904a609542ec4003800600740a2805518ae027a00ec00316c615ec37c86cf11a21bdc4418655120e10bc076801d000a31d417c846b142d00765b186f90d9e234440580af1011000e00e8003028a029426c852500aa0684261842f0af61be437b88830ac209d45058b3b0d2a078418b40038002007421e803b01da1b9401e8cfb033208ac020885900061c3c325806280071d1448984830902000c01740418a4a09d42be80410ded00f62bd86f7003a00f401d40418a9200e2002c4bd04ea282c00281bd01c900f621e80d8807707cc019401d885e00a401d803d16c633c437c86cf11a21bdc441804110b200743ef4041920e155402088510aa62a5c25c827500c101062aa8013003a1f7201ecb6319e21be436788d11016201c0228808805306840a28055014a046c29284d904ea15842bd86f90dee195444184b50ab612e450589ab00e608e400280e50c5e181c19e8029044a229201dc1f300660be4020803b007901060008cfb0152013c2928040809f213c05e87c680830be442887c9098e09ea01ec00105f210bc2bd89e708ea2e241ea81828077243423c848310a21d04020884e8067202c39680b5101100b613e80008043165c0c9400184fe0002009c907152e12e42db400f88f220a2005c8610e9a20f440f8c1900da1f8a001c53900a50006005802d068a0004005802d012a000c07e83650335000e25d82b5034604243f787c1104a11f44e140018016003c000807f001e2b84005802d000633fc252808f0582004c0b3805d031d004e160886d0dee247c441808100260162005c00f00060004016800b004200cc03d831c8067003c0018001005a002c0108033021e00ec4b989e9025a03d405580dd00ca32a201dc00f00060004016800b0066090c0c7806f020100ce2e280c8804325dc008851919760f0c007400b92ee2b84438843d0de2002c03d81ed086a013c0f2817301ea0ef40dc8505007607145ab808900d208540ac81c6801725dc0088933197e07ac0dc821505ea32cc65d81eb0a3632b4282856903a2092c26681c6800300040d5802d0006002c04a8081041a130c2be87010066249c01082ec80670c2437c8703120e18f42e383ad12fa053c25e85610482120430481e903c5002e016800b006600f439481650fee1fac3f6852b08fa0d5c486830b01b5))) (q (q (ReplayFast.packedGroup 6 0x9e23e89b3011a1e32000c9b305e223a40004013887a009c081401180b6029402c81930a9606842a680130022078a009c04700b60164203819280230014016805b013e004c02680110292052c4df87030b8e1c0449386f911be0b3c55980430222043c4d78108808f016c016809f0026130c0268005029626fc38089270dfe170c16784bd097e0424023810f022100b602d8011029200140a589bf00b2064c2af80a50a961c0c2e38701124e0b3c0d0800305c607cc2a6802d04ce18c40f1817d01c500b60d0817902d6041c016403f80b20502009c05b014a00440a480590326014437c854b0e021b1446f811b000a052c0d084b9080e1a3c2a681e3091205fc05b81248023016c02a809500b601640c98055000a052c167857b009a00fc04f8011098612f437f8683087a24d4088855f002610ca008c05b002100fe25d84b50212081c08d8973021e00fa026c05900b60502025c43d0de200fe4f4803e805b00b41734001878a0002020cb89000100fe07f8000806302a4000402b91220002013c6e5000100861048000803b0c4c000401992ae000200ac0d50001003e14a80008017073c0004007839a0002002c001000a001c0058055001e02544ab80c8801f000c00380188017017c003c001000e000c002806101fa002c019800f002a0adc4ab80c90afa1be446f80410096028a005c0010006001407e80550016003c00a89570192013a00ac0011836034c57083130271003e00080051836001c030802a801701540038003000a018400782b7003a00542cb800b097630aa00ec2b70af61bdc44186ff0db2007439a87d7102620b425e856103be2d9444c857104f2022a00ec0fd00b90056000844901a607ec07483731885003e000805500060014007803f02e1001e0008003000a001c22f83f3004e015400e88d909da005401040278002236401d836714320c4c03480cf13a604a40cb851a802b0adc07e80270afa00b423e83f900060b8c37c891f11be241c3368014804f1f5c296882c8043015400282b7003a03f42bd86f911be0134000800511b20adc2bd86f71106015400e84ed01fa10bc49a80210fae00c44164021805a15ec37c866d120e237c48f80fd00060b8c1fc847d002b03344d9823f097a28ec2d28053002a0f4c1e584191672025c52540078006001405182b7003a03f4010857d0df2237c02080070dc500860108003000a028c00088d9096a24d43ee852d10a10086002801d0006028c007c00f01fa009c3714005805a03f4010805b013e02940d2800515d61be437b88df110601940a4806b03a6015425e83f903b212ec5f8809900e2179a035c05b00ca05240528021000a027c57586f901fa015425e8095097624d40a2856109b20a9c11c84c901ed0196000805b014a0084002809f15d61be436781a50006034c031845500ae12ec084842703f612841a58bcd0352165c0db850080af000415e8c028063077c25e8561053e281c11c827901ed008600080fd03e6015402d81a1014a018c02b814907f2008408881d30a62030c5f88bad0af21be437b86cf110612f415b84bb013204cc17540218006018c02d80310041018e02d805f823612d402a405d88fa009a02dc059005d009e1fc8026806300c42ad814480b3165c00140558146000a013c9e5004e01aa011c00112e627a40628023034e2eea027c5790df2237c026c0410097001c0cd4003856e000a024c05700010016166809e8007001402a82230005011e0218c5114fa1352022c10f0129004625a811a800b000400280110006255c000850311b2146428d82bf0ea607ba015c1810e8e03e2008c003000a00440154039830203e2015c0010006001401d800915c201a406a831508560dac4ab800c8053204c29b87d680230854004c03b0d8e0962002c02f022e001429c88cb0006143444184bb0052200a002c117000a002409d857b0df2241c01580110e06171c29c80030a1a244c25e859f065a094421d40118ffe20040bd8808801300ac00181170a7207ac4bb801102be15f437c86f7120e220c01c83f908fa01145e784f3001100ae00181170a7200142868047027615ec37b8883005610f425e843b086a095406f82a4805714e425a802a808f000402d851b13d225cc0c0856700ea083c10582968073000c28680291001003e23e800e805715ec37b888300061434403802984ea0122002c003005600a401c82150002000c002802b009a00a401c83f3005e286401d83b912ae01a4049800d801a0f241494005800600a40158039000a00bc01dcc1b00010016014845f000624d40158039000a0fcc0178a190a0601a41a58343056a00ec23a80458afa1be446f89070826168417c880080770624268403987e615a428c80471976133a015c00111b200ac017403180020fcc22f82d3009617f40df810b0716021c06280ee8057001400189350afa1be44838117097600ac64b40058052001400083f30ad2027412482470411001600180050051009600083f308a2015c012400580020fcc22883b713d20012015c47d03350016002807516ae32dc2b440298002000c01d80310afa1be438188df0b8e01045fd803911b2140c60d8a1900520d2c034802b026a0be42ed8baf080d00ee018887100730cdc0764031926a000a014c2590a06096c28e83af0425007643780008027) (ReplayFast.packedGroup 4 0xdf2007c0010356000400781a30976001a007c0010006003c1008025031a0b2c0b485610022130c08082f9085e08c406386490c96241c32a86671226285c4b7846d09a90096000800f0022130c08080fd000600040b482010ac20be415982310c92192c32a8667026e285a007c001000600940c88101001e0be40b4815d09b200dc1ba8116804b00040028003000e04040088049031a0be40b4815d010a158425e82af006a120c320401d8c9608c2008c001024d003e000801e800f00040a84005800207c2001c167000300140008027000e00040138011014a14c40888063008a018c0008027002206940528531022200140a58025021e04240dd89bf01ce1bdc441894b0086281a000c003001e0014016876900b615f437c88df120e000402a400f801e00b401480108007016c01d8a1900d2000c00e802d000a080c50e802a801f016c0168005001e000a016c06100b5009e0268011004e00cc00280030076286450e801d00d2080c015402780c2013200ac015007900460028027002200b4003c055096a025408d810f0a3614140ea81a9000e085a016c03f004f0adc016805500b200142bd8701124e00445e386f9120e237c27681570182009c417402d805a0042021c1d50a4100b6002800300c2003e570803b040600740348015001d)) (q (ReplayFast.packedGroup 3 0x40018005001606340ae840b02020044261801704020be416580370036068c48d8649120e19542aa8913142e12ec2a9813d0671006e00182f9000e10f449a8aa5120e1954017891305ca11d4110801a802f00040018011002e068c08e802e802f001c087804a8017000400f85970002005c22a80570016040401b82b3068a000c02081611549005e00081f5096a003e07680028017012400081ab006200040c081f5000e12dc01181a2800f000400f85970002000c003800f0202002c0c8847d12260184387801d0401002e0008007068a000400b800f00c2001c012843d0026019c0058021048a077421940258002) (ReplayFast.packedGroup 2 0x400380030076007c12c851b0b2e2aaa001c001001e0d140018001000e00140c8800f08fa007c49a82370f1a1a74387891302c5001600080050076002c00981a309760014003803b00162d5c5708069002a0024215836b00320032004c007000a165c004400b800a00ec570887100c200e2002c0010356))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457713 : (runProg 6 (evenMask 217) (s2457713,get4 s2457713 0) p2457713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h32 h44 h54 h58 h59 h63 h64 h91 h116 h120 h122 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u39 := (R u55 (R u47 (R u7 Z1978 7) 47) 55)
  have u111 := (R u47 Z2382 47)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2457713 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4079,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,(R u57 Z2078 57),Z3441⟩,⟨(R u71 (R Z314 u69 69) 71),Z1277,Z2337,Z3654⟩,⟨Z529,Z1490,(R Z2565 u58 58),Z3863⟩,⟨(R u32 Z755 32),Z1754,(R (R (R Z3077 u44 44) u59 59) u64 64),Z3966⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4110,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,Z2161,Z3508⟩,⟨(R u1 Z383 1),(R (R (R u27 Z1345 27) u31 31) u59 59),Z2366,Z3713⟩,⟨Z599,(R Z1530 u96 96),(R (R (R Z2645 u116 116) u119 119) u123 123),Z3903⟩,⟨(R u65 Z821 65),Z1803,(R (R (R Z3181 u58 58) u61 61) u64 64),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4130,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),Z2252,Z3568⟩,⟨Z446,(R u32 Z1387 32),(R u47 (R Z2404 u39 39) 47),Z3759⟩,⟨(R u6 Z647 6),(R u1 Z1656 1),(R u54 Z2706 54),Z3923⟩,⟨Z875,Z1857,Z3333,Z4022⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4153,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1168 32),Z2268,Z3613⟩,⟨(R u27 Z477 27),(R (R Z1426 u91 91) u96 96),(R u57 Z2499 57),Z3816⟩,⟨(R u7 Z688 7),Z1716,(R u63 (R u55 Z2824 55) 63),Z3946⟩,⟨(R u27 Z913 27),(R u71 Z1997 71),Z3386,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z977,Z2086,Z3469⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1293 u58 58),Z2342,Z3661⟩,⟨(R Z551 u44 44),(R u32 Z1494 32),(R (R (R Z2592 u113 113) u118 118) u122 122),Z3873⟩,⟨Z778,Z1774,(R (R Z3101 u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4115,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),(R (R Z2167 u105 105) u122 122),Z3519⟩,⟨(R u65 Z405 65),Z1375,Z2371,Z3719⟩,⟨Z612,(R (R (R Z1585 u91 91) u96 96) u127 127),Z2651,Z3907⟩,⟨Z845,(R Z1823 u44 44),(R u120 Z3304 120),Z3999⟩⟩,⟨⟨⟨Z164,Z4135,Z164,Z164⟩,(R u70 Z1097 70),Z2256,Z3574⟩,⟨Z453,Z1391,Z2450,Z3764⟩,⟨(R u6 Z653 6),(R u65 Z1679 65),(R u54 Z2758 54),Z3927⟩,⟨Z882,(R Z1901 u69 69),Z3341,Z4026⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4160,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u120 Z1202 120),(R u47 Z2277 47),Z3618⟩,⟨(R u27 Z490 27),(R (R Z1452 u31 31) u61 61),(R u57 Z2506 57),Z3830⟩,⟨(R u47 (R u7 Z701 7) 47),Z1725,(R u120 (R (R (R Z2908 u116 116) u118 118) u119 119) 120),Z3952⟩,⟨Z928,(R (R Z2035 u39 39) u56 56),Z3413,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,Z2135,Z3479⟩,⟨(R u71 (R u70 Z345 70) 71),Z1312,Z2348,Z3690⟩,⟨Z570,Z1506,(R u55 Z2601 55),Z3878⟩,⟨Z792,Z1780,(R u125 (R u121 Z3137 121) 125),Z3976⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u6 Z1065 6),(R (R Z2194 u44 44) u59 59),Z3545⟩,⟨Z425,(R u27 Z1379 27),Z2380,Z3735⟩,⟨(R Z627 u69 69),(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2661,Z3915⟩,⟨Z856,Z1827,Z3318,Z4005⟩⟩,⟨⟨⟨Z190,Z4141,Z190,Z190⟩,(R u55 (R u7 Z1120 7) 55),Z2260,Z3579⟩,⟨Z460,Z1395,(R Z2483 u111 111),Z3778⟩,⟨(R u70 Z668 70),Z1696,(R u54 Z2762 54),Z3933⟩,⟨Z892,(R u6 Z1923 6),Z3373,Z4032⟩⟩,⟨⟨(R u7 Z295 7),(R u57 Z1225 57),(R Z2301 u61 61),Z3632⟩,⟨Z504,Z1481,Z2545,Z3840⟩,⟨(R u71 Z723 71),Z1733,(R u57 Z2927 57),Z3958⟩,⟨(R Z950 u91 91),(R u120 Z2051 120),Z3424,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4105,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1000 u116 116),(R Z2142 u58 58),Z3489⟩,⟨(R u1 Z376 1),(R (R Z1320 u89 89) u122 122),Z2357,Z3707⟩,⟨Z577,Z1525,(R (R (R (R Z2641 u113 113) u116 116) u119 119) u123 123),Z3896⟩,⟨(R u1 Z802 1),Z1794,(R u125 (R u121 Z3150 121) 125),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4125,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u54 (R u6 Z1073 6) 54),(R (R Z2221 u111 111) u123 123),Z3550⟩,⟨Z437,(R u27 Z1383 27),(R u63 (R u47 Z2392 47) 63),Z3750⟩,⟨(R u6 Z638 6),(R u1 Z1644 1),Z2700,Z3919⟩,⟨Z868,(R Z1848 u116 116),Z3323,Z4016⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4147,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),Z2264,Z3595⟩,⟨Z469,Z1421,(R u57 Z2490 57),Z3789⟩,⟨(R u70 Z676 70),Z1705,(R (R u54 Z2777 54) u56 56),Z3941⟩,⟨Z902,(R u70 Z1938 70),Z3380,Z4038⟩⟩,⟨⟨(R u71 Z310 71),(R u57 (R u27 Z1232 27) 57),Z2332,Z3645⟩,⟨(R Z525 u91 91),(R u32 Z1485 32),(R u54 Z2553 54),Z3859⟩,⟨(R u32 Z745 32),Z1744,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3962⟩,⟨Z957,(R u57 Z2070 57),Z3433,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4080,(R u1 Z11 1),(R u1 Z11 1)⟩,Z973,(R u57 Z2080 57),Z3443⟩,⟨(R u7 (R u6 Z316 6) 7),Z1286,Z2339,Z3656⟩,⟨Z532,Z1491,(R (R (R (R Z2588 u113 113) u116 116) u118 118) u122 122),Z3864⟩,⟨(R u32 Z758 32),Z1760,Z3097,Z3967⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4111,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1022,(R (R Z2164 u105 105) u122 122),Z3509⟩,⟨(R u1 Z386 1),(R (R u27 Z1346 27) u59 59),Z2367,Z3715⟩,⟨(R Z601 u5 5),(R Z1531 u96 96),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3904⟩,⟨(R u65 Z824 65),Z1806,(R (R Z3210 u118 118) u122 122),Z3995⟩⟩,⟨⟨⟨Z161,Z4132,Z161,Z161⟩,(R u70 Z1089 70),Z2253,Z3569⟩,⟨Z448,(R u32 Z1388 32),Z2435,Z3760⟩,⟨(R u6 Z648 6),Z1661,(R u54 Z2707 54),Z3924⟩,⟨Z876,(R (R Z1875 u5 5) u39 39),Z3335,Z4023⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4155,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1174 32),Z2269,Z3614⟩,⟨Z478,Z1428,(R u57 Z2502 57),Z3817⟩,⟨(R u7 Z691 7),Z1718,(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3947⟩,⟨(R u27 Z916 27),Z2011,Z3388,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,Z978,Z2117,Z3470⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1294 u58 58),Z2343,Z3663⟩,⟨(R Z552 u44 44),(R u32 Z1496 32),(R (R (R Z2593 u116 116) u118 118) u122 122),Z3874⟩,⟨(R Z786 u96 96),Z1775,(R (R (R Z3102 u116 116) u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4116,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,(R (R Z2168 u105 105) u122 122),Z3521⟩,⟨(R (R Z417 u89 89) u105 105),(R u32 (R u27 Z1376 27) 32),Z2372,Z3721⟩,⟨Z613,(R u32 Z1601 32),Z2655,Z3908⟩,⟨Z847,(R Z1824 u44 44),(R u120 Z3307 120),Z4000⟩⟩,⟨⟨⟨Z187,Z4137,Z187,Z187⟩,(R u70 Z1100 70),Z2257,Z3575⟩,⟨Z454,(R u32 Z1392 32),(R (R Z2461 u44 44) u64 64),Z3773⟩,⟨(R u70 Z661 70),Z1693,(R u54 Z2759 54),Z3928⟩,⟨Z884,(R u54 (R u6 Z1915 6) 54),Z3351,Z4027⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4165,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1210 u96 96),(R u47 Z2280 47),Z3619⟩,⟨(R u27 Z493 27),(R Z1453 u61 61),Z2511,Z3833⟩,⟨(R u47 (R u7 Z704 7) 47),Z1727,(R u120 (R (R Z2910 u116 116) u119 119) 120),Z3955⟩,⟨Z931,(R u120 Z2043 120),Z3415,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,Z988,(R (R Z2138 u44 44) u58 58),Z3483⟩,⟨Z368,(R (R Z1317 u89 89) u122 122),Z2351,Z3696⟩,⟨Z574,Z1512,(R u55 Z2607 55),Z3879⟩,⟨(R u1 Z795 1),Z1784,(R u125 (R u121 Z3138 121) 125),Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4121,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u54 (R u6 Z1067 6) 54),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3546⟩,⟨Z431,(R u32 (R u27 Z1380 27) 32),(R u47 Z2383 47),Z3737⟩,⟨(R Z628 u69 69),(R (R u32 (R Z1612 u31 31) 32) u64 64),Z2662,Z3916⟩,⟨Z860,Z1836,Z3319,Z4009⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4142,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u55 (R u7 Z1126 7) 55),Z2261,Z3589⟩,⟨Z463,Z1415,(R Z2484 u111 111),Z3780⟩,⟨(R u70 Z670 70),Z1698,(R u54 Z2770 54),Z3934⟩,⟨Z894,(R u54 (R u6 Z1924 6) 54),Z3375,Z4034⟩⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),(R u57 Z1226 57),(R (R Z2324 u105 105) u111 111),Z3633⟩,⟨Z507,(R u32 Z1482 32),(R u54 Z2547 54),Z3841⟩,⟨(R u71 Z729 71),Z1736,(R u57 Z2928 57),Z3959⟩,⟨Z951,(R u120 Z2054 120),Z3425,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4106,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1001 u116 116),(R (R Z2143 u44 44) u58 58),Z3491⟩,⟨(R u1 Z377 1),(R Z1321 u122 122),Z2359,Z3708⟩,⟨Z579,Z1526,(R (R (R (R Z2642 u113 113) u116 116) u119 119) u123 123),Z3897⟩,⟨(R u1 Z806 1),Z1795,(R (R u125 Z3155 125) u127 127),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4126,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1074 6),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3563⟩,⟨Z440,(R u27 Z1384 27),(R u63 (R u47 Z2394 47) 63),Z3753⟩,⟨(R u6 Z641 6),(R u1 Z1647 1),(R u55 (R u54 Z2701 54) 55),Z3920⟩,⟨Z870,(R Z1849 u116 116),Z3327,Z4018⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4148,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1148 71),Z2265,Z3596⟩,⟨Z472,(R (R Z1422 u91 91) u96 96),(R u57 Z2493 57),Z3791⟩,⟨(R u70 Z677 70),Z1707,(R u63 (R u55 Z2817 55) 63),Z3943⟩,⟨(R u27 Z903 27),(R u70 Z1944 70),Z3382,Z4039⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z1235 57),Z2334,Z3651⟩,⟨(R Z526 u91 91),Z1486,(R u54 Z2554 54),Z3860⟩,⟨(R u32 Z749 32),Z1746,(R (R (R Z3074 u58 58) u59 59) u64 64),Z3963⟩,⟨Z958,(R u57 Z2072 57),Z3434,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4081,(R u1 Z15 1),(R u1 Z15 1)⟩,Z975,(R u57 Z2081 57),Z3445⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1291 u58 58),Z2340,Z3658⟩,⟨Z538,(R u32 Z1492 32),(R (R (R (R Z2589 u113 113) u116 116) u118 118) u122 122),Z3866⟩,⟨Z761,(R Z1772 u39 39),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3968⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4113,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),(R Z2165 u105 105),Z3510⟩,⟨(R u65 Z396 65),(R (R (R u27 Z1347 27) u31 31) u59 59),Z2368,Z3716⟩,⟨(R Z602 u5 5),(R (R (R Z1582 u91 91) u96 96) u127 127),Z2649,Z3905⟩,⟨(R u65 Z830 65),(R Z1820 u44 44),(R u120 Z3301 120),Z3997⟩⟩,⟨⟨⟨Z162,Z4133,Z162,Z162⟩,(R u70 Z1091 70),Z2254,Z3570⟩,⟨Z450,Z1389,(R u47 Z2437 47),Z3762⟩,⟨(R u6 Z650 6),(R u65 Z1670 65),(R u55 Z2713 55),Z3925⟩,⟨Z878,(R (R Z1876 u5 5) u39 39),Z3337,Z4024⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4156,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1186 u56 56),Z2271,Z3615⟩,⟨(R u27 Z480 27),(R (R Z1450 u31 31) u61 61),(R u57 Z2503 57),Z3823⟩,⟨(R u47 (R u7 Z695 7) 47),Z1721,(R u120 (R (R (R Z2906 u116 116) u118 118) u119 119) 120),Z3948⟩,⟨Z921,Z2022,Z3390,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4085,(R u65 Z22 65),(R u65 Z22 65)⟩,Z979,Z2124,Z3472⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1295 u58 58),Z2345,Z3665⟩,⟨(R Z553 u44 44),(R u32 Z1497 32),Z2594,Z3875⟩,⟨(R Z789 u96 96),Z1777,(R (R Z3104 u116 116) u122 122),Z3974⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4117,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1060 6),(R Z2169 u122 122),Z3522⟩,⟨Z421,(R u27 Z1377 27),Z2374,Z3722⟩,⟨Z618,(R (R u32 (R Z1609 u31 31) 32) u64 64),Z2656,Z3911⟩,⟨Z849,(R Z1825 u44 44),(R (R Z3313 u96 96) u127 127),Z4001⟩⟩,⟨⟨⟨Z188,Z4138,Z188,Z188⟩,(R Z1105 u118 118),Z2258,Z3577⟩,⟨Z457,(R u32 Z1393 32),Z2475,Z3775⟩,⟨(R u70 Z664 70),Z1694,(R u54 Z2760 54),Z3929⟩,⟨Z886,(R u6 Z1918 6),Z3353,Z4029⟩⟩,⟨⟨(R u7 Z286 7),(R u57 (R u27 Z1220 27) 57),Z2283,Z3620⟩,⟨Z496,(R (R Z1454 u31 31) u61 61),Z2541,Z3835⟩,⟨(R u71 Z714 71),Z1730,(R u120 (R (R Z2911 u116 116) u118 118) 120),Z3956⟩,⟨Z937,(R u120 Z2045 120),Z3417,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R u65 Z27 65),(R u65 Z27 65)⟩,Z994,(R (R Z2140 u44 44) u58 58),Z3486⟩,⟨(R u1 Z370 1),(R (R Z1318 u89 89) u122 122),Z2353,Z3697⟩,⟨Z575,Z1513,(R u55 Z2613 55),Z3881⟩,⟨(R u1 Z798 1),Z1786,(R u125 (R u121 Z3148 121) 125),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4123,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3547⟩,⟨Z433,(R u32 (R u27 Z1381 27) 32),(R u63 (R u47 Z2385 47) 63),Z3746⟩,⟨Z633,(R (R u32 Z1613 32) u64 64),Z2663,Z3917⟩,⟨Z863,Z1838,Z3320,Z4011⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4144,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u55 (R u7 Z1129 7) 55),Z2262,Z3591⟩,⟨Z466,Z1416,(R Z2485 u111 111),Z3784⟩,⟨(R u70 Z673 70),Z1701,(R u54 Z2771 54),Z3935⟩,⟨Z898,(R u54 (R u6 Z1925 6) 54),Z3376,Z4036⟩⟩,⟨⟨(R u71 Z308 71),(R u57 (R u27 Z1229 27) 57),Z2329,Z3635⟩,⟨Z513,(R u32 Z1483 32),(R u54 Z2548 54),Z3854⟩,⟨(R Z735 u111 111),Z1741,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3960⟩,⟨Z952,Z2059,Z3427,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4107,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1002 u116 116),Z2156,Z3495⟩,⟨(R u1 Z379 1),(R u27 Z1336 27),Z2361,Z3710⟩,⟨Z580,(R Z1528 u96 96),(R (R (R Z2643 u113 113) u116 116) u119 119),Z3899⟩,⟨(R u1 Z811 1),Z1798,Z3158,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4127,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u54 (R u6 Z1076 6) 54),Z2250,Z3564⟩,⟨Z442,(R u27 Z1385 27),(R u63 (R u47 Z2398 47) 63),Z3756⟩,⟨(R u6 Z642 6),(R u1 Z1649 1),(R u55 (R u54 Z2703 54) 55),Z3921⟩,⟨Z872,(R Z1850 u116 116),Z3328,Z4020⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4150,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1153 71),Z2266,Z3598⟩,⟨Z473,(R (R Z1423 u91 91) u96 96),(R u57 Z2496 57),Z3792⟩,⟨(R u70 Z679 70),Z1710,(R u55 Z2819 55),Z3944⟩,⟨Z905,(R u70 Z1949 70),Z3384,Z4040⟩⟩,⟨⟨(R u71 Z312 71),Z1269,Z2335,Z3652⟩,⟨Z527,Z1487,Z2557,Z3861⟩,⟨(R u32 Z751 32),Z1748,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3964⟩,⟨Z963,(R u57 Z2074 57),Z3437,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R u1 Z16 1),(R u1 Z16 1)⟩,Z976,(R u57 Z2083 57),Z3446⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1292 u58 58),Z2341,Z3660⟩,⟨(R Z550 u44 44),(R u32 Z1493 32),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3868⟩,⟨Z772,Z1773,(R (R (R Z3100 u116 116) u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4114,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),(R (R Z2166 u105 105) u122 122),Z3512⟩,⟨(R u65 Z399 65),(R (R (R u27 Z1348 27) u31 31) u59 59),Z2369,Z3718⟩,⟨Z607,(R (R (R Z1583 u91 91) u96 96) u127 127),Z2650,Z3906⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1821 u44 44),Z3302,Z3998⟩⟩,⟨⟨⟨Z163,Z4134,Z163,Z163⟩,(R u70 Z1095 70),Z2255,Z3572⟩,⟨Z451,Z1390,(R u47 Z2439 47),Z3763⟩,⟨(R u6 Z651 6),(R u65 Z1673 65),(R (R (R Z2749 u113 113) u118 118) u119 119),Z3926⟩,⟨Z880,(R Z1900 u69 69),Z3339,Z4025⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4159,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u120 Z1196 120),Z2276,Z3616⟩,⟨(R u27 Z484 27),(R (R Z1451 u31 31) u61 61),(R u57 Z2505 57),Z3824⟩,⟨(R u7 Z697 7),Z1722,(R u120 (R (R (R Z2907 u116 116) u118 118) u119 119) 120),Z3951⟩,⟨Z925,(R (R Z2034 u39 39) u56 56),Z3412,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,Z2126,Z3475⟩,⟨(R u71 (R u70 Z344 70) 71),Z1307,Z2346,Z3689⟩,⟨Z556,Z1500,(R u55 Z2595 55),Z3876⟩,⟨(R Z791 u96 96),Z1778,(R u125 (R u121 Z3136 121) 125),Z3975⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4118,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1063 6),Z2170,Z3524⟩,⟨Z424,(R u27 Z1378 27),Z2379,Z3724⟩,⟨Z619,(R (R u32 (R Z1610 u31 31) 32) u64 64),Z2657,Z3912⟩,⟨Z854,Z1826,Z3317,Z4003⟩⟩,⟨⟨⟨Z189,Z4140,Z189,Z189⟩,(R u7 Z1116 7),Z2259,Z3578⟩,⟨Z459,(R u32 Z1394 32),(R Z2482 u111 111),Z3776⟩,⟨(R u70 Z667 70),Z1695,(R u54 Z2761 54),Z3930⟩,⟨Z889,(R u54 (R u6 Z1921 6) 54),Z3372,Z4030⟩⟩,⟨⟨(R u7 Z293 7),(R u57 Z1223 57),(R u47 Z2289 47),Z3621⟩,⟨Z501,(R Z1475 u89 89),(R u54 Z2542 54),Z3837⟩,⟨(R u71 Z717 71),Z1731,(R u57 Z2926 57),Z3957⟩,⟨(R Z945 u91 91),Z2048,Z3422,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,(R (R Z2141 u44 44) u58 58),Z3488⟩,⟨(R u1 Z373 1),(R (R Z1319 u89 89) u122 122),Z2356,Z3701⟩,⟨Z576,Z1514,(R Z2618 u59 59),Z3895⟩,⟨(R u1 Z800 1),Z1789,(R u125 (R u121 Z3149 121) 125),Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4124,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R (R Z2220 u105 105) u123 123),Z3548⟩,⟨Z434,(R u32 (R u27 Z1382 27) 32),(R u63 (R u47 Z2388 47) 63),Z3749⟩,⟨(R u6 Z635 6),Z1640,Z2667,Z3918⟩,⟨Z866,(R Z1846 u116 116),Z3321,Z4015⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4145,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),Z2263,Z3593⟩,⟨Z468,Z1417,(R Z2486 u111 111),Z3787⟩,⟨(R u70 Z674 70),Z1704,(R (R u54 Z2776 54) u56 56),Z3936⟩,⟨(R u27 Z900 27),(R u70 Z1935 70),Z3378,Z4037⟩⟩,⟨⟨(R u71 Z309 71),(R u57 (R u27 Z1231 27) 57),Z2330,Z3641⟩,⟨(R Z521 u91 91),(R u32 Z1484 32),Z2551,Z3858⟩,⟨Z739,Z1742,Z3052,Z3961⟩,⟨Z954,(R u57 Z2067 57),Z3432,Z4057⟩⟩⟩,⟨⟨⟨⟨Z35,Z4108,Z35,Z35⟩,(R Z1003 u116 116),Z2158,Z3498⟩,⟨(R u1 Z382 1),(R (R (R u27 Z1344 27) u31 31) u59 59),Z2362,Z3712⟩,⟨Z596,(R Z1529 u96 96),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3901⟩,⟨Z814,Z1799,(R u54 Z3178 54),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4129,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u54 (R u6 Z1077 6) 54),Z2251,Z3566⟩,⟨Z443,(R u32 Z1386 32),(R u63 (R u47 Z2401 47) 63),Z3757⟩,⟨(R u6 Z644 6),(R u1 Z1650 1),(R u55 (R u54 Z2704 54) 55),Z3922⟩,⟨Z873,(R Z1851 u116 116),Z3331,Z4021⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4151,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1163,Z2267,Z3602⟩,⟨Z474,(R (R Z1424 u91 91) u96 96),(R u57 Z2497 57),Z3811⟩,⟨Z686,Z1715,(R u63 (R u55 Z2821 55) 63),Z3945⟩,⟨(R u27 Z907 27),(R u71 Z1991 71),Z3385,Z4041⟩⟩,⟨⟨(R u71 Z313 71),Z1275,Z2336,Z3653⟩,⟨Z528,Z1488,(R u54 Z2560 54),Z3862⟩,⟨Z752,Z1749,(R (R (R Z3076 u44 44) u58 58) u59 59),Z3965⟩,⟨Z964,(R u57 Z2076 57),Z3439,Z4078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457713 ok2457713)
