import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2441208 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162451) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 5167996997) (lf 136904835899561)) (node (node (lf 954848893111279762) (lf 3375481) (lf 954848893111279762) (lf 954848893111279762)) (lf 1482805) (lf 6107619411) (lf 7584210991)) (node (node (lf 4093878293) (lf 123157516910646) (lf 4093878293) (lf 4093878293)) (lf 34638576115755) (lf 51133398278171) (lf 16980484285)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 117111478853827) (lf 122610245099727) (lf 3178785))) (node (node (node (lf 630813) (lf 3178845) (lf 630813) (lf 630813)) (lf 7315365933) (lf 15906480325) (lf 61030076801067)) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (lf 101167217803412) (lf 119311307415701) (lf 1657386792661942320)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 68723570810909) (lf 51133398294557) (lf 141304157569248)) (node (lf 2751782947) (lf 47833655337027) (lf 123709890961617) (lf 3309867))) (node (node (node (lf 1812111379) (lf 3424613) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 13893198023) (lf 68726792478765)) (node (node (lf 101715094462613) (lf 98967321215016) (lf 101715094462613) (lf 101715094462613)) (lf 104465886920854) (lf 122060287959238) (lf 679987)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 4228309039) (lf 123709890977949) (lf 3383707)) (node (lf 22542605918217) (lf 40136939708425) (lf 811043) (lf 3359035))) (node (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (lf 1369155862660497452) (lf 12396716473473078771788) (lf 132507057823949)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 136904298930389) (lf 1153058409375531192)) (node (node (lf 3422855203) (lf 131955757547606) (lf 3422855203) (lf 3422855203)) (lf 6644392003) (lf 53332690001999) (lf 3178773)) (node (lf 128105521160357) (lf 1663051) (lf 129757943210148) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (lf 1053944578930204834) (lf 6241787981) (lf 132506789159081)) (node (node (lf 30238650343447) (lf 3473785) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 6107586579) (lf 7449960527)) (node (node (lf 10805813403) (lf 136351656640566) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 12765561280206010400794) (lf 7449862207)) (node (node (lf 99517145063587) (lf 138554169589866) (lf 99517145063587) (lf 99517145063587)) (lf 125908377182403) (lf 1004422578034032798) (lf 3457315))) (node (node (node (lf 1679517) (lf 3211615) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930791) (lf 118761551593620) (lf 141303419347153)) (node (node (lf 6375596059) (lf 1785946) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 68725987057749) (lf 3195139)) (node (lf 3691307043) (lf 5839069255) (lf 9445746397716005191888) (lf 3391797))) (node (node (node (lf 5570224147) (lf 3359079) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 16040714439) (lf 68727060930605)) (node (node (lf 119307280490633) (lf 109962437656616) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136309) (lf 122060220711062) (lf 25233924152)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309471) (lf 123709890928845) (lf 3195149)) (node (lf 26940786647049) (lf 1477220814650114056) (lf 59930162520133) (lf 3178813))) (node (node (node (lf 10182836931263069331474) (lf 3375473) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 97318457409704) (lf 132505178595529) (lf 139104127590605)) (node (node (lf 837756402579759250) (lf 123157382692916) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 136903762026649) (lf 1925339)) (node (node (lf 6644129827) (lf 125358956118106) (lf 6644129827) (lf 6644129827)) (lf 111063963566275) (lf 6510338079) (lf 3227927)) (node (lf 8560118005452542083208) (lf 58829979607107) (lf 7449894983) (lf 3375433)))) (node (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 7315628109) (lf 1117020815994978472)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782356) (lf 51132995624981) (lf 132507192090831)) (node (node (lf 10805813397) (lf 116560715481146) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 999920078253801626) (lf 7382745150)) (node (lf 125906229436579) (lf 125908377247941) (lf 53332555735073) (lf 3408169))) (node (node (node (lf 647215) (lf 3375457) (lf 647215) (lf 647215)) (lf 15906349229) (lf 7449731147) (lf 62129722712165)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 52232641470535) (lf 9445818464107210014928)) (node (node (lf 10805829787) (lf 1966192) (lf 10805829787) (lf 10805829787)) (lf 851282596235411612) (lf 68725718556749) (lf 3293443)) (node (lf 100616656707747) (lf 113812943986883) (lf 9445746397715736690848) (lf 3522869))) (node (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 53331750412361) (lf 110016382146554406048989228)) (node (node (lf 7969822190145161576584) (lf 123156577386536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 119311441764505) (lf 141303956185305)) (node (node (lf 123705863954585) (lf 128657088397396) (lf 123705863954585) (lf 123705863954585)) (lf 105015575691422) (lf 139103322218653) (lf 3326221)) (node (lf 10920724719606218145800) (lf 128106595147973) (lf 1603340847750594596) (lf 3211583))) (node (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 1008921229322191048) (lf 9298240007368015970476)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (lf 1116994424628740264) (lf 136903761928345) (lf 2072701)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (lf 55531042021443) (lf 6376054863) (lf 3424537)) (node (lf 58827831894059) (lf 113813212455107) (lf 196819964149798) (lf 3162443)))) (node (node (node (node (lf 11275534473) (lf 3539287) (lf 11275534473) (lf 11275534473)) (lf 4094042157) (lf 14027432133) (lf 61030211084331)) (node (node (lf 100615582834835) (lf 3441021) (lf 100615582834835) (lf 100615582834835)) (lf 101716973625493) (lf 1531270608053633044) (lf 131407344681134)) (node (node (lf 14832345237) (lf 125356808634426) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 68725987057755) (lf 141304224686305)) (node (lf 125906229502117) (lf 1026937276964839618) (lf 1585320401323032608) (lf 3162411))) (node (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 14027448523) (lf 68726792478821)) (node (node (lf 10330428896601853558792) (lf 128653061865496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465954168998) (lf 1540282755446358038) (lf 9445818464106941382832)) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 105181121531399715726917660) (lf 3449251)) (node (lf 100066833784994) (lf 113263121064130) (lf 6778806339) (lf 3473719))) (node (node (node (lf 29138736029715) (lf 3441003) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 50031738724379) (lf 138549740404776) (lf 50031738724379) (lf 50031738724379)) (lf 11511308765289750265880) (lf 136903762043081) (lf 140754200363224)) (node (node (lf 123156108132504) (lf 119861129461846) (lf 123156108132504) (lf 123156108132504)) (lf 6644342851) (lf 9298167940976408625308) (lf 3260687)) (node (lf 128104984289447) (lf 128106595131529) (lf 130307766132901) (lf 3547567))) (node (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 5839167571) (lf 7584211051)) (node (node (lf 6241361947) (lf 109963377180726) (lf 6241361947) (lf 6241361947)) (lf 34638710399027) (lf 1794139) (lf 208915598639164)) (node (node (lf 55528088969251) (lf 136354475212896) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 123710025195727) (lf 3195163)) (node (lf 96218878664867) (lf 1053955576194228418) (lf 136905372803301) (lf 3457357))))) (node (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 6241755211) (lf 128108474212521)) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (lf 31339638579237) (lf 5839151171) (lf 909419)) (node (node (lf 6241361941) (lf 125356540198966) (lf 6241361941) (lf 6241361941)) (lf 34638576115739) (lf 12765570287955625001034) (lf 16980353213)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 125907571876035) (lf 122610245099679) (lf 3211553))) (node (node (node (lf 630829) (lf 3195229) (lf 630829) (lf 630829)) (lf 11879686315) (lf 15906611405) (lf 13355938164705535475786)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 103366241058964) (lf 121510330671253) (lf 141303419363561)) (node (node (lf 6375612447) (lf 1638472) (lf 6375612447) (lf 6375612447)) (lf 11658617006051033448476) (lf 68725718605901) (lf 141303889133792)) (node (lf 3154452519) (lf 4899528771) (lf 141302345474265) (lf 3178801))) (node (node (node (lf 3422724115) (lf 3457381) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 14966972619) (lf 68727060930661)) (node (node (lf 101715631349911) (lf 100066832859176) (lf 101715631349911) (lf 101715631349911)) (lf 1515577) (lf 122060287959190) (lf 203416228479026)) (node (node (lf 14966841503) (lf 131954818023496) (lf 14966841503) (lf 14966841503)) (lf 4228309023) (lf 121510733455565) (lf 3178761)) (node (lf 31339370061863) (lf 44535120453641) (lf 7181459523) (lf 3391803))) (node (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849709) (lf 12396716473473078771784) (lf 132507057823917)) (node (node (lf 87421711769747) (lf 116560312827956) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297257) (lf 123709622493337) (lf 2072811)) (node (node (lf 6644080675) (lf 136353804124246) (lf 6644080675) (lf 6644080675)) (lf 13356277955) (lf 6510338135) (lf 3195157)) (node (lf 101716705222793) (lf 58829040083011) (lf 127558718357668) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 7315529805) (lf 136904835670185)) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 102157552558725185994768402) (lf 7449960495)) (node (node (lf 10537361557) (lf 138550679928886) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 12765570287405265141786) (lf 901214)) (node (node (lf 125905424130211) (lf 136355548954736) (lf 125905424130211) (lf 125905424130211)) (lf 117111747322053) (lf 1843297) (lf 3227941))) (node (node (node (lf 1679533) (lf 3277151) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 6376005711) (lf 15906726091)) (node (node (lf 819742003801809042) (lf 1245208) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638307680295) (lf 120960574849172) (lf 141303419314385)) (node (node (lf 4228112407) (lf 1835104) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 53332555767837) (lf 3219847)) (node (lf 3691372583) (lf 5839052867) (lf 8302034753247350751392) (lf 3424565))) (node (node (node (lf 5570256915) (lf 3408231) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 16040845519) (lf 68726792429645)) (node (node (lf 119309428007061) (lf 116559507521576) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 123709622509781) (lf 25233924152)) (node (node (lf 53328528777241) (lf 119860995244116) (lf 53328528777241) (lf 53328528777241)) (lf 105015844192430) (lf 139103322218709) (lf 3244301)) (node (lf 89462576903014139050622984) (lf 1477224663142154248) (lf 59930162520101) (lf 3195197))) (node (node (node (lf 10182981046451145187346) (lf 3408241) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 131953275027628) (lf 132506252353743) (lf 139104127590573)) (node (node (lf 981871590655615122) (lf 125356405981236) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 136904298930377) (lf 1925307)) (node (node (lf 87650737709102135901454371) (lf 128657491050586) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1613893) (lf 6376087639) (lf 3277079)) (node (lf 8560118009301034123400) (lf 12175256455500821782594) (lf 7449894951) (lf 3424585)))) (node (node (node (node (lf 145138219417609) (lf 3424599) (lf 145138219417609) (lf 145138219417609)) (lf 4094009387) (lf 100344827939109294114947140) (lf 1117024664621220008)) (node (node (lf 10256632915856673923090) (lf 3375485) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363446580124630417428) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 12684894365) (lf 117660227125306) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 1810525) (lf 7382745150)) (node (lf 99517413531813) (lf 954875284611965122) (lf 1585320401457348688) (lf 3424553))) (node (node (node (lf 148439304618014) (lf 3408225) (lf 148439304618014) (lf 148439304618014)) (lf 8707709976289488486564) (lf 6375989319) (lf 68727060930667)) (node (node (lf 18143619768341) (lf 119856968712216) (lf 18143619768341) (lf 18143619768341)) (lf 11437233557518980268054) (lf 47834326425623) (lf 9445818464107210014896)) (node (node (lf 10805829783) (lf 2031736) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913260) (lf 68725718556701) (lf 3326211)) (node (lf 100617059377319) (lf 118210990497987) (lf 9445746396616225063072) (lf 3359031))) (node (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 62127843434569) (lf 132507057873125)) (node (node (lf 7969822190145161560200) (lf 128654135607336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 123709622509769) (lf 141303956185273)) (node (node (lf 123705863938201) (lf 131955623329876) (lf 123705863938201) (lf 123705863938201)) (lf 4765294659) (lf 139103053717709) (lf 3162383)) (node (lf 10920724719606218129416) (lf 119311039013061) (lf 1603336999258325028) (lf 3277119))) (node (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 1080978823360118984) (lf 9298226494919463764140)) (node (node (lf 2214830107) (lf 138550545711156) (lf 2214830107) (lf 2214830107)) (lf 1116994424628641944) (lf 9150562459341049888920) (lf 68726792364093)) (node (node (lf 93469629776035) (lf 125359358771296) (lf 93469629776035) (lf 93469629776035)) (lf 46734412161093) (lf 6376054815) (lf 3490073)) (node (lf 58827831861283) (lf 120410416455883) (lf 196819158614054) (lf 3195211)))) (node (node (node (node (lf 13423018121) (lf 3359067) (lf 13423018121) (lf 13423018121)) (lf 7315267629) (lf 14832771277) (lf 59930565173323)) (node (node (lf 118207768879251) (lf 3473789) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 12544200348022960848916) (lf 1974385)) (node (node (lf 14832607389) (lf 128655343566906) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 53332555816989) (lf 141303956250849)) (node (lf 810742502202319010) (lf 1026937276964864197) (lf 123710025212113) (lf 3195179))) (node (node (node (lf 13825851550) (lf 3514795) (lf 13825851550) (lf 13825851550)) (lf 7449485359) (lf 14027448519) (lf 59930565189709)) (node (node (lf 10330428900450345598984) (lf 131951596797976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 104465954168982) (lf 1540278906820018198) (lf 9445818463007429755056)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (lf 4228341815) (lf 123709890978005) (lf 3482023)) (node (lf 100067236446375) (lf 117661570228418) (lf 6778806307) (lf 3506487))) (node (node (node (lf 46730922074131) (lf 3457387) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 50031738740763) (lf 100067638165556) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974313) (lf 119311441666201) (lf 140754200363192)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 5033746499) (lf 1826911) (lf 3293455)) (node (lf 128105521160359) (lf 8560262138234951729288) (lf 128108474179749) (lf 3178821))) (node (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 6107603027) (lf 925807)) (node (node (lf 2214830101) (lf 116560447045686) (lf 2214830101) (lf 2214830101)) (lf 34638710399019) (lf 52233044189267) (lf 17249050861)) (node (node (lf 55528894275619) (lf 138553498501216) (lf 55528894275619) (lf 55528894275619)) (lf 11953868503918762827842) (lf 123710025195679) (lf 3244315)) (node (lf 102815948431523) (lf 1053962173398221003) (lf 132506789388489) (lf 3178833))))) (node (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (lf 1053937981860438178) (lf 7315497035) (lf 136905372803273)) (node (node (lf 30238247673875) (lf 3424633) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579221) (lf 5839151123) (lf 7449960527)) (node (node (lf 6241624093) (lf 128655075131446) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 141304224522429)) (node (node (lf 10773132750418941878306) (lf 131957099724906) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 117111747289283) (lf 1008928926708908190) (lf 3277089))) (node (node (node (lf 147339658756124) (lf 3277149) (lf 147339658756124) (lf 147339658756124)) (lf 11611234469) (lf 8707854109071898132676) (lf 13355938164705535475754)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 120960776315076) (lf 141303419347177)) (node (node (lf 2080595991) (lf 1736788) (lf 2080595991) (lf 2080595991)) (lf 11658900734477227884572) (lf 68725718605853) (lf 3162371)) (node (lf 3691323431) (lf 47834058006599) (lf 141302345474257) (lf 3309873))) (node (node (node (lf 5570207763) (lf 3506533) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 16040714443) (lf 62129722662989)) (node (node (lf 119307817394327) (lf 102265856147496) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813353) (lf 118761685827734) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 136352864600136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732412989545260630046) (lf 139103053766869) (lf 3227913)) (node (lf 31338833174537) (lf 1477224663142154308) (lf 7181459491) (lf 3440955))) (node (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 114912858317001) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 136903762026697) (lf 2072795)) (node (node (lf 2886000675) (lf 138552827412566) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 53332690001951) (lf 3227925)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 129757741613220) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 6241755205) (lf 1117024664621449416)) (node (node (lf 47832447000599) (lf 3539321) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286613) (lf 1744981) (lf 909391)) (node (node (lf 12684861595) (lf 1523770) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 14967087323) (lf 901182)) (node (node (lf 99517413499043) (lf 138554572243056) (lf 99517413499043) (lf 99517413499043)) (lf 125907840344261) (lf 53332690051153) (lf 3309861))) (node (node (node (lf 13691617436) (lf 3318163) (lf 13691617436) (lf 13691617436)) (lf 12684992677) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 963857191877664914) (lf 109961363914776) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307581975) (lf 990910679573102740) (lf 141303419314353)) (node (node (lf 6375596055) (lf 1867876) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 68725987057741) (lf 3227907)) (node (lf 10846928735012546469922) (lf 5839118407) (lf 9445746397716005191840) (lf 3473717))) (node (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 101715631349897) (lf 117659019165736) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136297) (lf 119311441764553) (lf 25233924152)) (node (node (lf 1297054836638056472) (lf 123159530176596) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105015844192414) (lf 123709890928797) (lf 3260685)) (node (lf 10920724719606218145828) (lf 1477224663142137864) (lf 55531981545509) (lf 3277117))) (node (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (lf 131953275011240) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 981886983952629915) (lf 128654940913716) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614182553) (lf 123709622395033) (lf 1794235)) (node (node (lf 11208532131) (lf 131956025983066) (lf 11208532131) (lf 11208532131)) (lf 46734143692867) (lf 6376087631) (lf 3375385)) (node (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 7449665575) (lf 3457353)))) (node (node (node (node (lf 145140366901257) (lf 3473751) (lf 145140366901257) (lf 145140366901257)) (lf 7315234859) (lf 13758980293) (lf 1925227)) (node (node (lf 10256777031044749778962) (lf 3391869) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 131957436268750)) (node (node (lf 14832378013) (lf 119859250413626) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 53332555817045) (lf 141304224751857)) (node (lf 125905692598437) (lf 1026932878649893058) (lf 1585320401457348640) (lf 3457321))) (node (node (node (lf 1433759) (lf 3440993) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 7449731143) (lf 62129722712141)) (node (node (lf 84626873552489231146975240) (lf 123155503644696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437260579666835849238) (lf 52232641372183) (lf 8892402629997261095088)) (node (node (lf 12819112095) (lf 2064508) (lf 12819112095) (lf 12819112095)) (lf 1135011022429913244) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 100617059360931) (lf 118211393167559) (lf 827491) (lf 3408183))) (node (node (node (lf 84672462880915) (lf 3359083) (lf 84672462880915) (lf 84672462880915)) (lf 12819226791) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 136904298930391) (lf 141303956054201)) (node (node (lf 88521290514584) (lf 136353669906516) (lf 88521290514584) (lf 88521290514584)) (lf 5033730115) (lf 139103053717661) (lf 3211535)) (node (lf 97318121824421) (lf 128107132035269) (lf 1603340847750348836) (lf 3309887))) (node (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 1080987069898670284) (lf 1957999)) (node (node (lf 1946378261) (lf 102266795671606) (lf 1946378261) (lf 1946378261)) (lf 1116994424494424216) (lf 9150593986187843141784) (lf 208915598770268)) (node (node (lf 1351717) (lf 128657893703776) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 105784551419033653416149022) (lf 3522841)) (node (lf 10994520702001000833058) (lf 120410282221763) (lf 196819963920422) (lf 3260747)))) (node (node (node (node (lf 13423149193) (lf 3391835) (lf 13423149193) (lf 13423149193)) (lf 4094009381) (lf 15906513101) (lf 59930565173291)) (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (lf 103366442524836) (lf 1531274456545656852) (lf 1657386792662171728)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 51133398294605) (lf 141304157634800)) (node (lf 1026915284316102818) (lf 1630279) (lf 141302345490653) (lf 3244331))) (node (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 14966989007) (lf 59930565189677)) (node (node (lf 10330428900450345582600) (lf 136349643374616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101167352037526) (lf 1540282755446259734) (lf 811091)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 123709890977997) (lf 3514795)) (node (lf 100067236438178) (lf 1646665) (lf 876643) (lf 3522871))) (node (node (node (lf 46731190509587) (lf 3178861) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 12396644407632502292552) (lf 130307900350637)) (node (node (lf 50031738707987) (lf 102266661453876) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 136903762043033) (lf 140754200232120)) (node (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (lf 5570617411) (lf 53332690034775) (lf 3326223)) (node (lf 101716705222821) (lf 8560262142083443769480) (lf 130307497435301) (lf 3195205))) (node (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 5704933443) (lf 7584210991)) (node (node (lf 4093911069) (lf 117659958689846) (lf 4093911069) (lf 4093911069)) (lf 34638710399003) (lf 52233044189259) (lf 17249050845)) (node (node (lf 29140078370853) (lf 128658162139236) (lf 29140078370853) (lf 29140078370853)) (lf 11953940561512800755778) (lf 123710025162959) (lf 3277083)) (node (lf 129204227498147) (lf 1053962173263995074) (lf 132506789388457) (lf 3211601))))) (node (node (node (node (node (lf 141841429446674) (lf 3424597) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064430763) (lf 5436448837) (lf 136905372803241)) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 6107586627) (lf 7449960495)) (node (node (lf 85837127663781805736280084) (lf 131953610063926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455804051482) (lf 12765570287955624935450) (lf 1153060608667254972)) (node (node (lf 10773348923201055662114) (lf 136355146301546) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 125907840311491) (lf 1008928926440472734) (lf 3359011))) (node (node (node (lf 1417373) (lf 3342685) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 1695823) (lf 13355938164705535279146)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 120960776315028) (lf 132507057856721)) (node (node (lf 4228112411) (lf 1753174) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 53332555767885) (lf 3187075)) (node (lf 3154436131) (lf 5302198343) (lf 141302345474209) (lf 3375413))) (node (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 14966972615) (lf 68727060930637)) (node (node (lf 101715631349909) (lf 1376296) (lf 101715631349909) (lf 101715631349909)) (lf 31339772813337) (lf 999917878962077846) (lf 3080313)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 105015911309487) (lf 121510733455517) (lf 3178765)) (node (lf 31339370061861) (lf 12101424440460528091144) (lf 1876069) (lf 3506491))) (node (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 123709085573321) (lf 139104396091565)) (node (node (lf 120407194820755) (lf 119858847760436) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 119311307448473) (lf 2072763)) (node (node (lf 3422904355) (lf 123159932829786) (lf 3422904355) (lf 3422904355)) (lf 13624729795) (lf 6510338127) (lf 3277077)) (node (lf 8560118009301034123428) (lf 58829979639883) (lf 1062977070777794724) (lf 3342663)))) (node (node (node (node (lf 13020446866) (lf 3359063) (lf 13020446866) (lf 13020446866)) (lf 3288703019) (lf 7315497029) (lf 1080992018976014504)) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782372) (lf 51132995625029) (lf 909359)) (node (node (lf 14832345243) (lf 109963645616186) (lf 14832345243) (lf 14832345243)) (lf 12819341499) (lf 14967070923) (lf 770110)) (node (node (lf 125905692565667) (lf 138555109113976) (lf 125905692565667) (lf 125905692565667)) (lf 125908377215173) (lf 53332690051105) (lf 3227943))) (node (node (node (lf 385055) (lf 3342687) (lf 385055) (lf 385055)) (lf 15906218149) (lf 6375989323) (lf 1941613)) (node (node (lf 963870386419851410) (lf 116558433779736) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437260579666835947558) (lf 1761367) (lf 132506789224625)) (node (node (lf 6375858207) (lf 1917034) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 68725987057693) (lf 3260675)) (node (lf 96218610196643) (lf 12027664488512367419458) (lf 9445746397716005126304) (lf 3506485))) (node (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 1712209) (lf 110016824881924623630630956)) (node (node (lf 7969822186296669536392) (lf 119858042454056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136281) (lf 136903762043093) (lf 25233924152)) (node (node (lf 1297089471455674396) (lf 125358553464916) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 105015844126878) (lf 139103322218701) (lf 3293453)) (node (lf 10920724715757726105608) (lf 114912455614661) (lf 1603340847750594628) (lf 3162431))) (node (node (node (lf 117108257235091) (lf 3457393) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 132506252353737) (lf 9298240007368016167084)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (lf 833265998702641304) (lf 136904298930329) (lf 138554170359994)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (lf 46734412128323) (lf 6376087583) (lf 3408153)) (node (lf 58827831877675) (lf 12175328519692063694914) (lf 196819964149830) (lf 3490121)))) (node (node (node (node (lf 110512261243017) (lf 3490135) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 15906480331) (lf 61030211084387)) (node (node (lf 10256777044239291965458) (lf 3416479) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11363464596172608667668) (lf 1531274456545771540) (lf 131957436268718)) (node (node (lf 12684861589) (lf 123157785346106) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 53332555817037) (lf 141304224751841)) (node (lf 125906229469349) (lf 1026937276696404162) (lf 1585320401457250336) (lf 3522857))) (node (node (node (lf 1695903) (lf 3473761) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 7449862223) (lf 62129722712109)) (node (node (lf 10330428900450345598996) (lf 125354526933016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579116744491030) (lf 1540282755446358086) (lf 9445818464107209818288)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 1135011022429847708) (lf 105181121531399715726983196) (lf 3416479)) (node (lf 95668787273890) (lf 118211393151171) (lf 7181475939) (lf 3424567))) (node (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 32437539397651) (lf 136350717116456) (lf 32437539397651) (lf 32437539397651)) (lf 66524279021593) (lf 123709622509721) (lf 136904835801273)) (node (node (lf 123156108132508) (lf 138552693194836) (lf 123156108132508) (lf 123156108132508)) (lf 5570601027) (lf 9298167940976811278492) (lf 3244303)) (node (lf 128104447402149) (lf 128107668906181) (lf 130307766132933) (lf 3350935))) (node (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 1080987069898653896) (lf 7584211051)) (node (node (lf 4093878299) (lf 1490998) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 9150593986187708924056) (lf 208915598770236)) (node (node (lf 29139809902627) (lf 131956428636256) (lf 29139809902627) (lf 29139809902627)) (lf 55531042054213) (lf 123710025195735) (lf 3162395)) (node (lf 10994736874783114616866) (lf 981897982156300482) (lf 1612349146315407398) (lf 3342667)))) (node (node (node (node (lf 368669) (lf 3440987) (lf 368669) (lf 368669)) (lf 7315234853) (lf 14832738501) (lf 61030076801099)) (node (node (lf 118208171548823) (lf 3539325) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524820) (lf 121510599237829) (lf 1657386792662171696)) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (lf 68723570810925) (lf 68725718605909) (lf 141304157634784)) (node (lf 1368103) (lf 43435608825923) (lf 141302345490593) (lf 3260715))) (node (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 16040730831) (lf 68726792478797)) (node (node (lf 88520954929301) (lf 138548666662936) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552431766) (lf 119311441649815) (lf 811059)) (node (node (lf 12819095703) (lf 125357748158536) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 139103322218715) (lf 3547567)) (node (lf 1384489) (lf 44535120453701) (lf 811075) (lf 3227961))) (node (node (node (lf 46732801122323) (lf 3195245) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 12396716465226540220488) (lf 139104396091621)) (node (node (lf 10404224882845128286226) (lf 1474612) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 123709622493385) (lf 136904768684216)) (node (node (lf 2885984291) (lf 128657222615126) (lf 2885984291) (lf 2885984291)) (lf 6644359235) (lf 6510338139) (lf 3522835)) (node (lf 128104984289445) (lf 8560262142083443753096) (lf 129757943210180) (lf 3227973))) (node (node (node (lf 810733705035423890) (lf 3252619) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840787) (lf 5704933395) (lf 7584211023)) (node (node (lf 6241394717) (lf 119858981978166) (lf 6241394717) (lf 6241394717)) (lf 33539064487963) (lf 52233044189211) (lf 16980484317)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 11953940565910847266882) (lf 123710025162911) (lf 3490077)) (node (lf 102816082649251) (lf 5436448843) (lf 136904835899593) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2441208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8633d8899110e21345a3486f90e221ba55ac6c7156a1252547c5fb151d2d7e2af870a94370e74260480b9016286c1484b5d8dc61a62542c3a915090ab615685f48eaf1d5c0194a05940a1b1a5adc3a9109f12dc40a8871109e17ba5acc6750d6d2d5e19d870e907320ec41c4b558c661bd25a9c08309792d4618c86f8969f18bc4424b4d93be224a434c8a110d12d2e03d80d2910b22143644b498cee2d1e2de85ee9583015c5a342f381422b02178c2f100f60bca5a3c36b09512d160c089da968713745594b4189b21b7a59fc06505252cf60d285f09677069436185f1146728cc43a47b7910e1eda59cc88710992cde0328ad395a61b3259ac0a101a12cce40b883b0f7521ce57a82af10ea225c3da47418e8221cc3614b319022225c43a49bd88f20ea41bb84b7137a1252597c3130df1203e407874110621652596c2d70d992cae55488809653023425c473d8e7a205a593c803011a1d0440784b8964b0ddc24a4b2388f21252590c56316292c7e17486da963b11e424b4747804a0fac3f88746957f2afc2e84b1b8d9e27342e84b198abe2c5258bc6790e152c56341870a962716dc2e84b1195be0ddc5104b0f8cf22c362b1870a961709dc4df499b93362102584c2df05392c1e22d869c960b01ec1514b0386ea173a580c5290de92bfe38c870695fb06942f947b38b6e18ec1bc85ce8edb1ecc450876c95f7015c1504af9875212ea57bc6390ded2bd613b86c295e716dc578c6310b9d1ca64488728937726ec0194aef811a12ea576c6290c4a10141f54aeb80c20a424d5c9ab10912ba634185f095cf1d1c0124ae58e6e1be24ceca3f0d9522164ce888495c711e4570c065092d2b7e1bb85ce8e4f0b5436547258e4e1c9256ec6c711022b6e3a0880f15b30ea425b4ad78c721bd256ac6c700ca2b4e4458a23092d2b460328290959f16dc31c83770b9e26744204acd8dea1cde39b889495970ddc2e7884309291fc644787f0866b0d9420a839886670cd40138332883b107420c85de8ce7108c01685510ce52b2620f8392958f2b1c49e84d512712b1e26c84eb12b52b1620f839895870b4400880bc955713b42d847a995561ea2560c4d109892afe4e686c6835f06bc0f448058932201439bc737157b220c3634abb8e721b1a3f6c8710fd9131e2be83b5098d167e2cf80d095730e3c2564ab78676296255aca1911052ace17586dc95630bac36d4aaf833e0af2556c4dd0dbd2aae44b87909027221c4094aa99142203a553c9df10792a9601983450eb2219c3e94aa3832e17f42f047cb91221f2a550c5bd153f0ea42f74a9d832e17f432985e094e710ac539475d905e1cd601987350eb92a6e18c830695330b0c36e45918b220f32516c08314592a5e16f86de952b0d8c1dc47978cc200b239fc73f0f2d1e4e443879295271a343854a9194422772547c38f0bbd2a363328667022200b2535c66514d52a2e4cd87aa9513266c4034a878cf62a162da85ee950716d42f94a818b6a19ec2f84a7f8d1e1c3253ec55f14a91dbe538876e94f7095401d4a7985be1b7239ec73d11161b2a53bc56714eb165c539c42d0e150c963e4832494e3225c3d44a6f8ab61c2a536c577098520fe44b883e94d7199c0164a6991161dce41d877294cf181436c4a658d0617da531c38b09491ce639c88848eef223c3bb4a618e7222143644a5f8c16285a52ec03301c21d543bcc8910ef1296e32189da94b3158c38743f187e20da252bc56314ab19ec3854a538cfe1c2a528c2e30575293e2b5870e949b271c2f94a4b872200b23cac2df05751cee39d879494931b0c3d388a110e5291e1c284a4948b19ac0164a438d1a159c3854a418d9a1be451fc883147b225c44a4a3b899e1b7a51cc4cf0db928de3d487370f22073a51ac9af0f4d28ce39b884a9463157c38749f193e2073a517c583099128b6261855b0e1d28ae3868a298eaa1a3c01947b18e7e1ec2513c8050e6e289644186ca94471cf44054a218932210e42188711011287e24c8293143b202c50dc83b0f5d286644b8804942f0ba436f4a158b6a0a4c2e98a1393861eb2508c68d0e19283e2de8a0d8d0617ba505c54b0949282633d870c940f1b3c502c5ef1407277c4404a01939a1b324ffc885110e21b24fec5190df127ee1d385ee93f316d42e9478f90fe1e3a4fbc3050f831d043e049f58e8227ce44086cc93e31e5439d88890d991fbe39e87ee93df139436c47e590fe1f924f6c5bd0d8527ae1d684b693d31b344e5c9cb0f51279e16f82bc93cb1c6c36c49e3879210a41e6479f8efa219c3cf49e184e20c6414749df914221224eec3770ba5276e2da85d093b3133c26149d78bc617842108663005927562f185e108420e4a4e9c5b70c6218924e8c5b70c72188a42ac8a110a9273e2db8628939b20fc4e5c897110527263dc89c790e2213a4e2c057092d270e39d88429383023415849bf834a0aba4dec80f0e82200a4ddc7550e5700943958748937319dc2f847258e4a001a4dbc067136b001c0128725111e1d1a4d9c6cd055e26c644089af91421eca4d6c80f13571d044d4c8810d8d269e19d870c934b0ddc49e49a3835206ac4d0c00700661ca44488754933f1d54019499d8dea266e39c889893330284262499780f612a24cac99311ee26541668197118d2656161829d132723dc4c8c2c911bd) (q (ReplayFast.packedGroup 6 0x319605084c2940f31642ad8c451882157c2b48567119e239c4b8896f05a61b8c4b58c65099a1a0c2de8a0698cb1b8c4b582d312761b2c44188891116271c3b98a7104e21a0c2de8ae90bde1f640d181a1073a0e8c3ab872d00920114260829309a2070405c88b298c71b24441816b111131862e18c5f890e1f6262ec14d0b3105ae4e382710b7a1f64244848718b617c434387570e5a07cc0bb816a98b7068c0d089a098b3314c49a4c578a2e315622a859298a71c2c3418c518dc624ba627c1750bc1313632f86b0883b10742384c439886129a625c0a10575312618a817d051d311662084cf0db217e4622897112f629f44c64c45988a24a42af892a988f122424380db1341311626786d90bf230ba621c4a500ae175c14883130e0d30be3858683185d310649a86e3187f2f9461ecb15125d30ee0328515092d30e652a898c986f19e42de8b5a986b038403587650ef530ce19d82b098631b8c58a88d2985f19ec3718984985b17e42f04c2b91d230a647386e3163223b2613c68312bd30963ec8abc98471b8c341896a984316f44be4c1f8d0625f260ec5d1133e18ec3954c1b867e306619e89ba982f0b4c3644c158dc6261a609cb1512bd30463718b1512d5303e36e82e5115530362748c0b85ca1b72604c0dd13692fee467896f03020b4c3658bfb1105301e2da8740980b0b9436d4c03867a2df2600c7690ead2ffe0a687330f091fd60a683ed0fea1e125fec6e312d52fee1388a1914e21f641498b7b0b7216ec033805f062a1c94573852717f30de424a4bf78d96220c5fac5b50fb12fce45a8bef11652fc63c0814c97df11ec28a85930b2a29cc3a68785029a03cc07d8505092e201c40f4bed890212e253bc59514ee149c4dd4beb918e0b4c46f4be98d922f9e5f382cd05a6236a5f3c8c10592230a5f2cbe512ce15ac4ad4be58abe158c4ac4be384ee0aba5f0c9790a3225ba5efc43d088e0f725eec08d09792f6e5ed88c305ae229a5edc2cf059a228a5ecc9050c72240a5ebc2d70022074a5eac66f005a0e442f24bcd92122d5c48f4b87888e0eea574c5bd15d12286448890c912f0cec47b489196ae23da447c907162e2412443c6770c4521fe2da86390b9d21f62db85ce90ef21dc4c2863912fd21ee01a858690f3050405648778c66190c4be4871895204642524867814e0aea411c0091045217e54586f6907700a4074482d83022782411c075103b0a8414f822d0339206e1ca84a4902f13943ebc5ff0dbd00963eb8024800f1f5c0034033905a00ca398c82d0e611d36433874c8e67219c399472f90ce1cba3fac8670fe91cb643f872c8f7f21fc3df478b90fe1e2a3b4c87f0ed11d9643f87648e8b21fc3a248019122217a3fcc89110451fce44887f28f3722443cd476391221d8a245c88f09151f3e44787ce8f33223c3cc475b910e1d6a3ecc897170d1f0e44b881c8f13225c3e1475191421d423c3c8a1103501363ec804c8eeb1f643ba41079076041a3bfc83b102d104e438841282d721c40b546c390fa1b0a3afc87b0d851d6e43b86c28eb321e4361448b9002122a209c7f9082505ae3c4816a8ea31e1c0b541078efe041a026c75f009900ce3ad80328e9b1d6401940258ea200923a5c74b00491cce3a68024800f1ccc00347318e62001a397c72f000d1cb63968006970316d45c04b838cee2a82532c5bd14c92d062ff8b4093db10545c14875912e21d44f6443f8d6610fc35d4895802e0f7242dc87110b5215e44a86ca8f57221c3d54755912e215a3a4cbd10d1200cc3aa88910e922f34320863f0049225644a888297a7016405b47538ea600ca5d0c3a917412f462978bcf86421be25e6c6f70dea0c8418f852d00492f2e1238245055d2f261a18bc78ad21c3a5e2c06106420a425e1c10305211d3e012882d0e9d2f062b58481096d2efe31986f6977b14644a54bbb84de023416382b3166612f25dcc6010dbd2ede33d8952976b0d742f74bab97561c2a394c729000d1f7e43f87de9767015c14847dd91221f725d8c5190de9225644b88950ded2ebe27886de975b06a42e085f08ce3105c3384bab8ab613025d0cba10bdd21a630086da909321a44244ba98c162d025d3c60b0dbd2e962de8950974712044a54ba18d7a12ea5cfc6eb12a12e7634f86f7173728f44354797871a177a337c6630f2d19b6336802b0cdd2e663718950972f09dc19d8306972b269c47b434d827e050c4ec434b869a00d41a54b9387521b1c59584bc96e3226441a852f16e21be22a8c5550aa600b22a7c54f0aa200b25c8c02900560cc25c7c143069d2e3622d86770c661a725c5c2a1053a045c0404acb8b6a2b2a5c4c607163d2e1e43a86c294cf13645334b8584e209bc47a4b31899e129a509c18114262d1257acaf516622ca2519c3a90d8628cc2f74753911e1d4a509ca13051d2e0e1b283f8970317bc55385ce96ff1b0c59884b696fb00cc049875910ce1daa5bdc271051d210e24a88430ba52de65b484b696ef067c2f94b758dea2a2424a4807910e201a25ac4b50795210644388408ee3221c3b84b738d06269a426c64310991fae44387ea96e303f42ca4b6f8b7a1a0c59e47bd8fb21ef25b6c3390e192dae0c0829296d3271c40a4a0789820e7450349f593ea21225b3c56b14a9213637a8899110e21345434b658cf617ba5b1c3390571) (ReplayFast.packedGroup 6 0xcfc6694cd9871e129266bcb7b17de05dc4da4cd5890a011c25c4cd38d96220c5388bef0e56267c2b38cc299a30e242524ccf8bd60732666c27117de0a4439980410efa0382665c6e9130d330e41a87831986267a664c9e91845331e41a877d0eee1d343c08567198729cc0a68596980b0d5c6028cc312551886138889911261eac3ad87c1060e0c140b4862103ee007c0be80e100be0a5265ec27106321d343a9877d197a2d4437b85310a662b9c4fbcbef042a27dc3d34cbd84e2226444987ab0f8232f41834cc5997e249a661c52916a2224c38785670ad21c3418c82710f820c14120830711321eac40384f919561d344cf877d01c2019c14a849702be3262660c067052932fe26e8c64997b09c4620829100be038265dc06719730a5424b8177193132ae23f805f092d30161ab8cab180a24aa65bc9c70eb127ae2b889ea996b10d425b4cb38ae22a4a602c8c70a522d4444e883911321eac19e833f04e20c6465282d1112e22ac6028181052a017c4208c891965301622c8c05124e32145864cb3933e3274249875a98f731ec44b4cab9956234446b85290e6e2d42655c33d067e13e4655897919630b4c3648caf85a609c418c8883110228f4538878916a21bdc6118b7b18820a44208817700be1244573874b0e5a1d043bb87990b860384656c1f7061532ae6528ca985a624ca653c39d0be932962948b51113a20e444c87ab100e0cf419f827106322dec6208bef052205dc02f836f1913159c644436f8ea60dbc4cf4ca38b6e23b2650c39d0789327e3a9899f0a4e327c64c8ad2993f018c02d836f95ce0dbc3944c9d8b7616e43944c9b8d0625d264cc47d08fe1ca264ac047012d16463d7877314461eb43f689c300ca00441bb8c990b222b0a645c36b0bc5300e0b8820294ef0cfc6014a2d8f6a28b41584a298d96220c5388bef1882222c41c817706b2325419f833d0e12115222cc4dd18151156645814d14ed072e13886cb110629c4149806500be2fbc620888b1072222439d87890e1a1c3c2b48567192e28a43a9899f0e861e043d18ae70ef2149c0a680e10b320c3422a845902ca005413081ca99330ddc24a86bd13b9325e11d82450399324e12089ba94531b2c4418a1919250d66365870f0ace15a4386888314e231043c48a1902ee09c41ac817d0a4e28a21accc8f192e11f424a83590fb1325e397872d0efa1d5c070824106193256365888314e2310450c870b0e1a15a42b3833d19271d4c3ab899f15ce149c1b78c8f0e593246365888314e22fbc620888b10722864138870d172a0cf43a98757133e1e04573852706de323c396817705260194455814d01421664261845509b6248a647c47f00be2b4a1b7c47d06de1252646c2b11796300404a4c8b8f021e0c3a98527191329cc2c94c87925e2c5c4984c85925a17e4641c67b126132064978679126131fe0328377093931f60cf8ae898f7249c45584dd181d31e623e85c30eb531de4378808989311e425c4c4184e20c5c0338290976b158c2b385690ab631245da40f5852203d41834bb592ca23644c7895705a61b244418a71184622244e3878909f209c438689a7067a242c4cf8c67117e3104147829102ee01640308c5d0e52170c5da87d898831c3419e899f11b2263c5388c23062e0bec3958c410eaa16f4314c625080a18a262ec7790f3607dc185804101c131263418c418dd2262261ac011079930c62db863b0c4930762db868b183930ae0c089e916f530660c085d486af0d5c5fec6e5126929761208a5c97f7010461a435786ae30ac47947458b7e17044d044018ade15b463085c50e521d144cf40db88f61b2c4418a190f86125428285030e1e1c2c06d8401086230621abc35712552fce2de8740973319e44d34745867a1a2c386435786ae31046188bf305a62e642af85690ace252c4b88bfb12d21b2c44188891116286453887550e7620e45fe899f0eae1d4c3c087a30e8a308c2938ae1092a125c033872b080e3172293c52b0a4e1caa611c2d317df09c462447458e8a252c16982710d7a11f423f872d02ee0a4c5bd806700ca124418a814d0e561664227845507fe116449d801512da09842fd81cb0dc631340b2896b0cea18a25cccc3105a62e64365888b10721c2c5f78c2312e12fee16986cb110629c441f86c504e206045fd8c758526124e35e84930ba52fbe387833d067e31c45f74b999732255a5f9c93518222fca639c67b134d31b626e86d90dba17e4172896d0cf62e525fec33d0e1a1a2c5fe4c118abe24a25f9cc1112661c2c387833d067e09c45cc847b0a2a31c463684dd17e61b8c41a883311721d6c3e1861f0a0531c628a847b04e20b440328ae1100620343c387b10a0a0bf41484b998e161a0c5cc4c6f88fa11fc3924c6d981e2242618c8d9119e157c618435786ae24aa635c6e312e930a6341870c86af0d5c61488f2988b1224396435786ae28366288934940f2fac364435786ae2c644674357940e31041388357162a156c2af896912de16dc0c084cf09821b741ce82c3188a212c506448b899e1b621abc271091a12bc1698b150abe25a42db81810d92220c41f8a710fb217442e9828f0526011431d863d06ae0c5c2458ae698d30604622c83f14e2174c5608292940f311462c8a0712f623444b3897911d21b8c169856d0ade318c4ba4c6789a2))) (q (q (ReplayFast.packedGroup 6 0x2baa667c4f9199e24cc1acc06505a209c4393888314e20d641494ccf867a159c2b48ccf193f019416882710e4e331c4418a1914e20a4c0bb8c9e9453231c5148ce1924a24cc66dc70f067a0cfc66389cb08ab305c445883908a928a65148c918dca255a514cc911451333e372898e9993136c1dc4a2989f224cc0e5c2d31452072a4e5c2d30d96272c6204cc785a63322648c563124e331c16187090ace15a42ad8c911265331e19c8c4b1155329618d86f7042a0c1263dc33f067a267a636ca73086a0f2a619c277186500fe01f88de98ab1c3c19e833f0df21bd42c98c890636102c4dd4bbd84ee28ae19d89b3834a26ca3fac27714591e0e3958a2a873f05fc32689da86af316c2f8403f918e0e7c01f82c505a60b441ab87f5120225e43c188b48feb28c447f896f11661e0e62a870e86af24ac1cf82d1007e0d5c3fa878319520e7a3facbbd16a22264449889d0f0e20e4494855f0e1624942af8807067e09c423d875b0a061414218861f06c2036424a85950b26101c3fa4c5588b22f925dec52917790e7e463839f12552fc64418789060e13fc38743c78a3e324a1cfc03f06ae0e7c07a8a3118aa1b244b783c70f62227c66343c7946203d44168969078e31ec45943c7946229646368958873f0e7c3d8889f16a21464494439f994a0e7c19e833f04e20c645bd8bef052205dc1e385190abe2d44449889d0f0e20e45f889f700b233325f8cb51113a20e44f4cc890b2a1d4c07d8bf0878f0cec47f8ccb181a0f1c459439f93d214641cf8b50999b157c6448593133e1cac39483ff090e140a65ec11501a527a64b7899d13d2298466d4ca584e20c646528a31129614a45a888930f820c14386870f142209042b48cbc994b32944924047824a011c0704c93933a2d42602c24304720742412c99f0f5311441d283ca8edf049c666403f807e24aa0bec27106322d4437b841102fa14d407f8103178a1dbc05e45358a6a1ccc412417d82fa2fbc10d87a903a529d6081858f93d20a421f1c4110a6a209c6648024807f301427c8357007e0f8c4658a750e1e0b0c2b188cd0b1e28e446b458f97ce0b542c788a294eb1c3c07a8271063215a42b38a751132224c3d587c105220c1c182870d0082297253ac563119a159c2b4855b01ea09c418c8b510dee144c296858d14ea1b2c46b84cf1662122c25284c100ae0dac1ce83d1052223243d687ed078929d6138888314e21e245bd83050e1a087c64943e3924a333c16182c505a60b44387856307c629d436e43e392120f8c45e4ccf81ea333a345c70f0d1603d6138831901e9333e27c82710632331c44c88930f561f0414883070e1e01042b480e10ef61d943e2806a998f1a2c38740f597a2226444987ab0f8203d2661c70f09f209c42b1868b0f8a252451e88af09ba28b263dc7c50e1d27de5e88a8b17891f162b3856904e20c64345889911261eac3e08291060e0c14386805914b91a2e2b3856906322d4437b852d13ee1cac3a7899f10c61c3413883190d16090434083050ca21f143d5882c93ef09c44fb4c5584e20c644418a3d14e21e245a88bd1060e1c3c2968569199900fe01f88c68f8f14b462a4093897a12dc02480928b1f156c2b18c67119900fe6028357007e163c49282d10f07225c60784e911551d2602b84a68b1f0d5c6028ca9007d0f8e2ad856318ce258a01fc03f09f2163c3c183c7863209c43d5829100b22f145bd817717de0cf419f87491136224c44e885b0f8220e41f1870b0f8e3334573830b0f320f1c3a947c78e160cf419f8271063214b4644899f0d0631721f1c33d067e09c418c85670e121d5c4cf872d0e5631741f1863f0b86188a3a4c31904e21eac5e2882d17de0cf419f8b510dee14b4573874f0ea6218c2b3870b0e9219fc32847838f560c64138829109f21e0c44e88390f8e14bc07d85950ac631ea53ac4cf09d222c23e3c783113a20e444987c10f562fbc19e833f0f8e159c6448a730a5a2ffc2cb47c786321eac5bd817704e20a445f7874d133e1d9c62e806b008a16f43ad478386321eac5bd817704e20a445f7833d067e2d445e886f70a5a3334573872b0e661e643c18767029a01ac02287530eb6159c64a830b0f8e20e453a4c958c3a07da2c7c4f90f8a226466587ad0f4e1ebc39d877319862d4429683190dee2f4427c858f0e1613e45e9ca93067a0cfc3a6899f0efa333a2c7c33d06760cfc13885670ac6163c3a6899f0efa1dac39582150616038464a8bd2998713e466587ad0e761e9c44c8b510a5a0c6437b8bd10f8a0cf419f8cc719c2330c3858ccf96a214b418c86f717a20cfc138872b02fa085410d830b01c2012c667874099c30cf419f8567133e1cac3208cdf8dd224ba66ec8fb115e32fc4a44ccb9132336a01fc03f073f226439c839e911b0e3c2f343c78d1207da1cfc6cb126500fe5a88bd10a2614b444687ab0fd6204c39c827117de1ccc3b383190522015c395882d067a0cfc36589551302267c2b384a709560dac1c7894508a200fc02c801119ae0e7c1e3403f92aa01ac45e8045007e134425c8962911b13e466d87b1111a0c6437b8b510a5a2f4419e833f0d96337438587491995337619e833f0ace267c39586411995336e3e28b510a5a2f4419e833f04e20c645bd8bef199a05dc395874f0616267c3d0856703ee1d243854cd3867a) (ReplayFast.packedGroup 6 0x346650e84989a2f26343718d15962a26121acc359118d344e3fd845c9a2315fc25ac57d00750d666798359096a24d264ec2fb0e1919160c0827117de3104149872b00be191464e8c7793861d6228ec99f17de3104676851d18ee18d2687c86f0d39343619e8cdc948b19a45224d0b86ee2bca4b5c6e30dca25aa684c7ef0f5d341e1b983c4993f053c64f435999e624d41ac8cfe968f19e4260839d168d341626f8d038a96129a680c6790e1900563a180148e931d241494cf98dca252a56ac4df15a9330601287fe983309c418b8cc08c8b0de43228c18896b33fc49884b519f2282228ec74d133e20ac2ba847b0e560dcc28e849499f3156c44b88ab19f2249c67ec4d718c912d64988ca912661b24441888914e221bc3f68bef15d628244918011096a33f267fca55126112d65398433079502ee575801117de15cc2b88cfd0e1a1a043a6899f0f0a33b40a78457096a02ea67ec7091836115c34e840f18690d6649883591412156c44b88ab09da33e467dcc65124d0d66498835914112b562a58cd886b30b442ad827112661b24441888914e221bc4e38c2315d633e44938cfb124a0194149817719fa31ec1ac8ad499fb15b45e14cfb89a6152c2608cd9073a2a1c4964cf98ad62f0a56acc9915a933d626f853b19b133ce01f88de99d317bc35e84b699bb1a043864ccb8a5e331618e86f899870c6c64ac6490ded08ee11d824503a132160e881cf042e09825fdc6410ded2f4e2e081a10be12b461b2841507292b06252836b13f1297623d849493ef0e845e949e9871e1a2a3e2c05709551a2e26684a48c431344253424182d2325201fc03f1255072e2988533199a306a07ac4f10fad03ce3a787a1063209c4079403f918e33a40e5803f0d1628c418c870f0ad2159c07a852916a21c3413888930f820c14120830711321eac019874d133e1e843be862108fe32640708177198103d63e2870f0ac6156c518894b19ba0b1407a8cc2904b17842f285ff07251f163e2870e8edf2a2c5a8468b863209c419f833d124a225c2948b511132227440387ab107203ec4558c8918f632e44f4855b0ac6331207dc2d115a103ce4f0876f19e900fe67483190de2072c138803f091a1c84079855b0abe15a42b180fb0f8a209407a868b1132224c3d587c105222fec1834825858a29723e2c27105a227dc2af87c481f7225c4948927099e319c26088ab01f60b44289854716a222643d5882d13c224b40ba85f913ad03ce079870f063209c419f833d112e22ac27482e50dbe17e449681810b6a2a4c3a98cf3113221043d585d315820a52079c70f04e20b444fb8319067e0cf441289290a3203cc5a8489f871e12a2412c2d109f2227c385827105a227dc18c8c850dbe133c27289271246209444c889d0f56204c41c829117de1f1c02c8c1b19ae10d45e9c483096d209616888250f5a1e9c39d87c117a520965a8852d00220cf419f82d1199633b43f58824990b0c641388c8514261934346864b1835227e18c82710daa1b4c44f829113c220b402b8175125a129c2a389d6913f1c2c27c87ad0f4e1ec439d87c1113e2f4a67bc1c70d41336e374895e999b097c324869e81f72764598804f19b503ce44c8893113a1eac3c38839052227845f7805902ee333200fc01f04e203ec079829519eb0c2c0bb81f699e70c645a88bd10dee14b43268ae699e3033c068811102ad33be23c84b699d32ff4674893499db0b445758bef0e5533ae53e892899d300fc0e5871519cb24a4671ca7d126133862728cd8945322ac5148b9499b7133c59884a5179a01fc1b1851100521ba41fcc44107f1072e01f81cb0de21c7a669c6530bbd333e3948c7a992714a46494c718a3631c25b5c05716d5072e0e5892a8c6b115c31a869c993f00445618c918176016404b4c7181b21412636c5050806142a0e5c933007e072c38f4bbd8d0626225dac01107911c9e3448bbc8397231c0e58727176905360a6874d0f092ed638782d3067a0cfc60b888311161ce45388839176a334c549874d0f0a05342cb84090b291c9e169870f067a1c9c6638883111629c43e1883915d61b944948a9318f61cac28b859307fe140c28382fd188e05dc5bd4c1d802231b21afc0870e52120c3ec835f096d30460da82b8979b042c028807e976b1c3c19e833f04e20c5c29589e90521072e0e58bcd0abe25c42468bb4979b157c5e1c6e5125114ae138852a977b060460e4a5d91ee22ac514cc67124d072e0e5892a88ab09c41488307060a017c0948a5c86b331ec51484090e55072e0e58c11118e3384492870f18e22ef44b741cb86b2072c4638455192224cc5dec70f067a0cfc5498c9e88ab1154492452b862e2f0a22ac52b12661c3c19e833f198e11520e5c1cb0dca23620e5cccf039528a63848c7b0d3a104439541cb992213e449985670395149e1b384410771072e663852718f6072a1acc2f714520d645ab8bcd118623ec6728cda86b309c42b485670ac60d6446b88cb11862f9c365833b134e323c4418881143229c44d78c8d17c62f2c0328ae1133e0a4c0ae8c9886b32ef449284f91266159c2b48c9f067a0d625decce312aa23ec1698bbc99c713e44998897039528a65148ce3118e3396492870f067a0cfc672893299cf05dc1494ce58e4e327c44588391911338e4638ccf999e3242575c271062e)) (q (ReplayFast.packedGroup 6 0x41e4a789690996041c4ae4097812e24cc49a827105a61b943718929125e11ec0e5c8751449071e169827103021b24441883f14e20a4c2498bf482d311ec2824097812e24ca0b1c04f00fd025e0798cf3012e058c0b4895682fb1c2437286e3129625442b68c31183505a6169833f0dc61b944a8894b0ada318a0b1c2d304e2058c615816913061b2419d890b0ab60b4c19e833f04e2162c441888b14e21dcc14880571a3e25c42b6856b0e9a25943b5878518ce12a445f838f15d6327c4a3416985a605a20b1c3130ab624d438c854b1a0616b45468706812f03cc6798097124a058c67941698a96129c02b858e82c70b4c36482d304e2220c538829100ae340c49a414f890212e425b835f086a31ea04bc2d314c20b4c36480970e16207c17e8315062e0b4c138888314e2053c3468c7b18361d8c6368489090e01ac6738728829f1c2c341896b1269025e16986c9103e0bec17e8315062e0cfc1388881012e2a4c63d8c1b18da1af424484870e5205dc62d8750820f120425b850b0a0a10d42018c1a812f1c2c18a8317067a0cfc2c5810702c61a3463d8c1b0e6a1d343ee87f30ff220043ff876b0f0a14dc0a7817d0e160c54169833b067e1a6c138858b110629c4149818111161dcc4448ac3016e118c04b800300920dfc3ec81690c2e187c20941698c9e0fbc2094107862a0c5c169833d067e09c42c5810718f61d343c2814f038e015c0b48162838f222c3b988811552220c5388293016e05dc1af410791022aa444487ed0e161a6c344842d086210d460e84bd096e021c241810702c733e44ab4107910629c444482d30b16041c0b1829302fb015c0b4c4a70a9614ec4b8416382ee0604396872510c21d2c3ed864f06fe104a083c88314e2144c29b88210e4a05dc3a440f3803e231a05dc15f042207da033cd0f1135008e0b18186803f0d6467984ff126228244988cff063209c42c58709003e13bc27084d509d6008c16888af00ce345c63d88991136224c40387ab10de1f040e58ccd038e32e43238cba804709c418c802300ce2a2c19e833f063209c462089e105222fbc0bb805f1886345c544836e80cf15c4219842b158e22c400880fb1a120f2a011c8af129224dc2b5801102fa226444d87710f561fac43780ba803f33fc4988169063228a444c87ab11261f0444d886f113a03cc19e858b038e191c3248633105e008c2b68c7b18361e6c033801f01b2041a011c58b01e628a444c889b10de224c3e081c70c92191c3d582d10e12156c4318571004632b2431c8ab19f6225a417c51f0391071e18c87ab100e1c2434e8a7318f6072c011847b105e2e7466681c718321caa417c4070929008e19f833d0e6a20bc3ab827106321eac38481cb18f6201c2ba84790eb6218c2038023093631e42e2805f0e59218e18c81cb199a3172011c02310c503ce384833d063209c451488991136224c3d5886f0f8231044f0829117de05dc02f8bc519221a743238633183615b40794c91900e0cf419f8a7306dd2f1613883190f560a4402f8bef1882147c29880f318f2335a514c31916a21bdc28f863303911e06374892882d324c467f816905a21c242ad831904e224943c088990f5628a42b589291a3e015c14a81c7173a18cc66f47818632162c5a886f71986191c3198cf70a4a072666f892882d333fc384833d06760cfc498855b063209c42c5892502d222643d589e10522015c68f89290ada15ac63d87530e9a1e043b58a2919da2f14323814f03921dc464841c983922e720b4c9250e120cf42ad831904e2162c5a886f71986144c323863319ee03c4292852b01f21eb43d389c70f820c2c68e857118f61e6c0fb816902ca1d0425885f69a3b336c59889d9009e01fc633889699b7336c4ac4cf78a6a15b460d44ff86b233cc27f8d1c9977019c60d4a8b9516345a656cc1b19ee306262ecc7b04e232ec60d48638ef209c401084070936017c62e80e102d20c2a27fc86312660c6413882d30d92220c51e8a710f122d4437b8cc3051e3434323863302ee2824295827106322b9c079879909fe32b2431c31904e2162c4c582d31856305c6638883147a29c43c48b510dee14ac208874f10c6194465783050c321c32657c883147a2d4418c86f7082229c4169852b067e0cf460d856d195e0f8a68ec35914aa0c644c582d31856305c6638883147a29c45a886f70e1e1c2c295841118361d3c34488630ca1345e5a88cc3188714cc2988c1a980f148c2928c1a96d71ba44b74a99806e02b21acc359118d1476511875e86b30d646798d17126a147426a86e50c8b3494493451d92621c5c2ad82710dca349454c851d0f4e24a44938b6b125a1914492847b180d191638b854b1a06276432280bf0b592dae38b855b0dca349454c851d1a1a1ebc3b98a230b1624a4493856d0ade19ec3a686d9172a1e142ff8c0b181e248c322892508f601945618d1d092d191638b854b1a0627642d6804f022201fa28ecd25125215b42b7851d16d6249423d892d0c8a34344cf4b6b84e224b45b58d028a3b15bc2b687170b16310c492867b0db217fc491851d181e2e5228ec67b0dc614744974c4384e2249c38b8c43091534962b589289a472cc425485491a430f441b183949a3f14ec2534d1d81fe053a28ecd0d0a39346e3ae85749887152c6214d1794aa345a50fc377143d) (ReplayFast.packedGroup 6 0x9aa112c10d01d1080e112820299f315ac3854c978abe2d5a1e3c42b078d05fe0d18c970be105e60bf8179136933de3028cc699cf31e415d4a1d80ca287266bc60713c91dbe3b789e0944315ac58b4a1d86ee288450e4cc98e2e331e27586d899770ea4240855d096d32e60508c6519921322636cc6d0be1327e0088c9e9963149437c42978ade1c3a030c32100c20a5a3a1c4810e8528760c08a1d0d7e2772657c339185132b60418aae8e8715ac25c40138e86004a64fc3a3079132562da85f0992314a459141238242048c3874c8f8142135c5364c7984aa06da63bc257036d31b60cf82c098c7144c37a4c5d85b60a82621c2430e1930ee13d847f0fb130c62da85ce8b3310a4230445f8b3210ac22f4c2b86da26d260ec08d1891306628f86f8982b11ec28f849697eb13442544bf38f16061a5f7c4330bdd0e962b883a5096d2f1e09980ae978b0dc43964b298aba2ca25cec60705dd2c9e23d8ae30ad62c9a2c8c0650b212d8e26a84c28edb02e43b682b28ec706943b14b5987522eea158c343056204b43874b3b881a1bd206fc04101bd2cae38485ee96270c7c64a4089868602241584aeb965612ea3c2c3770f092b1e29886f488ab115429a4ac38f7a0aca3e6c7330f9a0c8a560c6770b7a2cea546c33f178d2a2e203840916452a0608281011639294e2b88a5294ef1cdc37b4a6186822f2c38645c9947a1bd450c87d90b921252514c2d3030216dc58d425d8b6a06945f187b50f7220fc39d87ed138e173c0e883cd0be218bc12e844f16b1289604f8156943f16e42dd87248b2306042c88292943b06041bb89dd05261af468c4a1589ba278e17686dc93b716bc36885aa90bf217c14849cb81a6033c099815693732b645fa881092d717cc0458c5a917b0de41b889b4916f16f442748638ac62282430c4cb094d060e0c18b128cbb197432d802c909b06942df82b3011e1cb2424c2eb105f01ec14f482189762da42f9480b8c0a0f7a400c3ab075a26823fcc32d065e00b23edc7d910211f1623d8c3a8f5b226437b478588f20194405849887770d8c1dd45618ac22f723b8c7d90f691d8e42585f08ea31a744ff86c8847b08f40b281f48e93065c2f0472790821eac2e886bf051d1a2e09b81548d1331dc2e7464f832e187e32e865b053a0a8408b802c8c2f1c340cf8b628b1b0c7c29fc64d0ded10b62dd82730fb10efe32185b50cf61c34385812f085a0efc2f78b81109a212c59c840d107e28f443689db0dee1a74082821d15ce29cc3a943bf8cf61c34216870b0b6a190c1df886d10d6210451e89db0b9e1bd437b8537881a041410e846289ff0b7c15c43bf8cf61c2c21983bf0e1a10b409785b50c861a743a987350ff61f9c27f85cf1386226c37a84090b1a117227fc43306a6101c1d7856308b90efe33d83bf0e15124e26784c0877f0efc33d85b50c8621b44358841147a276c2e786f50dee1c3410e8375020a10b4231c72b07c50efe33d85b50c861a7434f8457077e173c4e1889b0e1a1bd437b842d07c6041410c872a885b19ec321824304722a04424869e882726bc3a082b1055e16fc04280891345100618c851f0522287424b43ef827202aa1f1c433078f04bc4cf437f89060e8425d436f894e12a408d8a4a86bf180c00b83da86b316f44dc431787161a2a17ec56d1525041e240810682d715f454a409782d624cc1698097067a0cfc1e38cb082d7025c18c8cf30b1632a449986c9110628f45388b510dee2fbc29583e3180e32bc549414f898a111c54a41078ad62b6204bc0f319e6025c49a8271020e0c4c0a7816b09de135427588ab124e248c03280fb08f21ebc511849906d60ddc496865f0bf2177a0a7c107029e05f4189871b124a225c60786d905a217e4496818116f61eb44e18ac082ef0dac252410784e2041c0b584ef09aa13ac455892712460b44032847902ee24b40c08a1e82ef1c6c32f85f90e0e16842a786bb045217820b5c71b04e2225c60786d905a201942fc8605125a248c0c083771429041e083814f89c213544a486e50dc6252c0a78950820f1c6c4928d030a961c1c53586d90222036e35385b2812f03cc679809701b624d41898271020e05ac4aa86e50dc625bc4c3847b02ee22f426b814f12c505de07d8bf30f4d05ae2658c150dca258c4b7814f8ad62c52083c2d304e20c4c60b888314e20a44083805f00ca2204554833b115613b426b8923124e11e41d48cb314ee12ea083c31305a609c460b888314e20a3c0bb8881155230ac083894f0996138c372895d116e25a418b814f0e15041e18982d304e2305c4418a71051e05d4444833f0dca1b8c083816b09c622aa0b5c94b12a21a0c0b581c78ada1c2a0bec54b1249041e32f87ed0dca17842f285fb06d63144494892302d600444f140db926a24cc0838cc713960b4c1388c17110605f4289853f191e24a423d80db0dc61f64200892e82fb071c38c87070cbe24b2083c719124a138c2a586e511561b8c383862f0cbe0b4c1388c17110629c44408aa9020e30ac147894f12d20c5c0bb84cb0e16053c4ae410785a6305c4418a7115d61d5441f8cc704e20bf417d8107062e06042ea817d05260dac3e24317929e25a426583158ad62572083c2d3182e220c5388aeb04e2220455487c3107e331c19f870b020e06042ea829306d6015c39384ab12a1)))) (q (q (ReplayFast.packedGroup 6 0x21dc4c2897f12c238bc6dc417f84de05fa71bc9650ac625ea71ac3bf1c5b38b44ae4e3392c2158c4bb4e3192ca295c4bd48b7930a38bc34188b69c5f0ea44a14c218b6a30825bacb7513152c3e4c6896513122c3c4bd4b75930e25545ba89789c5b158c4b94e2b8a5225ca714c5b71aa5389e37a89250a5224aa712c3d308320e4a711c53b09be11bc68f87459b9616aa209c4130e820d043a243c5875211e41e287ef0ebd38860698bb9003927d64fa8c949c3f18cc33b85bd0bde18943aa884a8d0f068c34385f09b5b16f46d642238d6e1ac412482230bfa09a270ecb23092a11ec4ac4aab88de2aaa70dc5fd1bc1386613f874093ab062c4ea4e1789a2350a70ac4d117ea01ec253841f0aa21fe4709c19305492fd603d8bf4981303646044e1186322efa707c4cd1b913836254887100fd1006032890d080224d2705c5b30afa11ca704c24d0d6d381e05384c88b331e2c3a543cd879216641e6415985b605625c5cb8b023237440404b8b97160204702c02d072212925c5c02902222e2a701c3370052044c08d8b8b88e616aa534cb8b0102009c0ce40b985ae00443678a69017127c616b801113e138062718dd1094d37fe0c882a09bfb066466e85e49bf71a4c13286b49a0f11e45bf4a8b9516341a575c47915d61b1a6fcc51f0a11360e35686a504652ac65588d83156537de30584e505c61b7a6fac2db19b937ce45582cf859e23da345c5b30d1616a26f8c227040d0c36186830904fa09fc18e831b13692c2e47e8b0b119935ae0c885e497e3220c51e831904e22fc45a84c07919a025c472467f910628f46868d6b180e071e33f81c6980f0cfc6618c070ea634c26b5cd0d110628f4661870f142215bc3a9899f1ad634c26f7c52513750806100803a9bdb06c430946ab8d5616b26f5c26f10e90bc614e82f105452d6e2b58b5a97cf0b0c1508be69bd308843e64b3585c22cd26f3c5470a8600b26f2c113105d35462db8d509bc70b846254de1832e1d242f1842119b9377e4ef89af15fa1afc1594ddd834a240220dc5ad0b62106c2394a678e36299a6edc22d1bb3046c19b4dd7846208bc1524dd58f1e1d5a21ac4c3064b013c055417f858a06942da81810ba620f442389df135e1cfc3d88c950be60abc159817f039a0a3c14984350256086408087530649374e25384ab09be0e526e8c5490a9a00b25b4c00913ce0b7c027881c81af0e3c66c85df0bc621c4211822f005901765b484bc809b1cac394805d01ae01326e7c00b015937362d685af09a611ca6d8c1391b611aa62d686a90b55372e08881549b930ed42604dc791de23ac1df88f281bf1424281812901bd098e13186b6814b029400743bb8c5e113c35841e38776078c00c42b7867609dc15b4dc584b20ae26e1c14102860aea6e0c39d141d36fe26a84c09b7b0ddc5c0416782ce07da6ddc3a91b731a0c5c04db78d0623b26dac3a9170136ce46e827711b536c602980e89b5f190c4964dad996e2d220acc1b30571055e0ab81590222005c0674dab87b60f7420c83989b53095c01d46978152130a04bc281012d007e0df801e8b230b442c8440188f6100201fc281007d060e31e81828d2b1a5401c86968f9f0c843e74097837e025a200c271080103ce14080f29a7b16dc69e4c038996340a120c2150481080e1288c0282df05bc10143ef80a60fba6d3c3db08760f7a406c06f00a91dd63ba880c9b4b0b9407a4da3814e339a6d0c00903222e2a6cfcccb183536762af85190b25366e50c8b228d0308e43404d9981420b7415e4d97801201fa51bc011146e2cfa6adcb8b1ab600246734d958a52221242fc31910bd364e03282c7052136463008d889b1f01ec6c6c2e70541362e18c86f69b1313a46c3c2ed0dbd361656188529b0713c43074d8180f612aa6bfc31314ed35f60d882b88ac30eb42b04d7b84de0aca6bcc5b70c622afa6bbc68f0e1a090c64a453f863614fa6bac83f0b9d35ce005807e8777202c1dd83dc9ae318e42db8af70ba235be1898175053935b60b6819c8d031a043504b338ac627045998bdc9ad71494291872a9ad314cc37c43738a620dcc24a4d6785ca1b7a6b2c479156907862ef85e503c2184a2e4c5c906f9358e1d4896b0fd132d634083410e1910de21b8cb493d72aa44f54d6183220a8a544ca8918291cde39b8c189abf10ac21b869c9abb16f43124d5b8542013c5c54d59829216526abc27f0fb1355616081db0575354e36389cd0ba5354631c85d09a9f192c37a4b758a5218cc5ba4d4d8a3e1bd26a5c47916b535265c6852910d6351e51e8b549a8b09dc65b4c438d1e310c2fa4d4380f6129a6a0c3dd07760f7a69fc60705c61b6a69ec6310c4534ee47a8b6f1235339e67382bc9a73002c0404cdd85420a7408b8cdc9a6f0a7469ac327065200b2699c2a1053a17842f1811708423376118802c847308e466e4d318dea1be4323831d15cd25ae4ef8aa919d212dc25e868d0d7a120c242896a99d3277c5548ce89a5f0ba417580189a5b133c2524c45890e3112084c5110dda04c408480e89a571c1c694c4ab0bba0a8a581c64b16051f3e18c831f068a1f3c57344518f8e164c2ca845101fa26ea693c53b10c1347601288650ca12bce36489cd15e5346609f80ac9a2f045c03f4b0b9616244a687c3d7159134264d58b8299f710541fb426b8456) (q (ReplayFast.packedGroup 6 0x3bc649a8eef877e24c2776c3bf12a53bae2ad8c869dd3355416d82b903ae06c4007804f18b93b9e4b983bf12ed089e0c68173044e0a8a770ce7505453b7e2c18e52882b1ba420a4edd8af61ab276dc31906153b662628e7b809e003a6d9c927161a24aa608ce4f05452e165c28db2882b1b9420a4bdb867623ea388ca290e212f662c0858310ce00ec608800e882b10545e3c55b187929b67468c210d8e220c39c883f0e1e1c2c60f8d530b9e087c5de887f1236257c4ba8cb316e2306a514c9210676242a351c44d06761a8a411c0d310462f1c06746ad87ae0f542d446a38d462462226c44d12051a8e43f891a889b24145ec887c882b3a4420a8e3f06d628a453683d707a20f5430485ab0b5224d449986a30d5a0cd45ed8e7b17d6225c497892d1db6237219ac399066a00ac2888109089a04c4004803b0372082412d4a6d9c7e0dac5688395072e144401480d51b6229b449986c71106222441f8a3d0f12271c72689f51da724844c48e238d062e52595c5110b5604c47454a6d899629b2514c36b14520f5c1ea86090b5624cc5958bdb17d624bc3648883107e24b45f3c87f12692f6e25380751a86042476e8e2296570e6419a80290a2236c416082bb033e0b0c585cee10d9128a656883950a2200a476f441586d62cac20a8ed307ae1824723893514522c2c5ed851317ce2b125edcd431db12c2e5ed8e6d111222044e389af1a76225c5858a59185225d276cc36b1db13b4e20a8b2b06d62b441ca841f0a22035472386c71106222441f8a3d0f12271c72689f512f6218c4b249f59842173c5ec8ed710fe1bcc5cb891a882b3a444fa8ed30052105420f8ee58a2236c46aa49f596563a4430883d7126628a44fa85130d8e220c51e8ed7126927d649989f5094e350c03e80750d8e3b9c4f68037015a3b92773c5111b623b961608ee3833e3b8644489c715d224ba4fac36b07320cd401485111b620b0415d819f05863b644c1898f13121a0c4fa4b2b86d63a447298ad1072a00a420f85111b6213241ce8ee11c8e2cac49a4e47923e242419d8e44965730843638883111220fc4e388a11656391a770ce53072a00a4568841f0a223b7e6d88d550c2138fe29d8ac497cf128c6108ed71132210439c8e3f10fe174c4c3817517ce1b2276ec03713d93b6e72586391386222444d86c91b16247a76cc92f1db226044a7895d1c56359276cc87f13863a1276bc92d15ae24ba76ac5f90c0a0e52769c5fd0c120e52768c95f0ac625d2767c38f0c253b364828633120d2d6648b88f5118a23744878913115206942b18b589a1f127c6874ecb961a244a4d9c2cd13653b262a0802c9cd71b1c7354ec792ae11e44b24ec58aee2e6c2ac4ec398522542760c8ef16aa23b275cce9d09913aa6151829d05ba02025cdc1191d71262e3008cf31236248448b891d121e2e6c5aa49798a260a8c1898ea8928b261c4c78979128a262c7088b9b97362e3275fc989128e25945c1898c9d7b33cc4888e5715693aee48880f311c53ae608d82a2944f289c5914eb785ba0a8209dc13f0276015602a800e9d6b0c6446f4e0984b23822759c72114f13ac636e8eaf85c6183a756c2e90c1d3aae73786f5113221042e7892c9d531b1c4418a3d0df224d2748c6e91d213a9e69a82a29d4b2cc4267804f0989384648f8987131e262c70888f09d470ce4750c70d185219ec4c24bb59282234c4af8bb511713a5672d84791d292dd67508b7511c93a865c280f31236395c47a88c5158224725bac8ef11ba236c47688e316ea230254dce4517d2220c4448789138e1c346db8b851a762a6c7244d3b9a762312735c91f1cd6235a74fc41506ca0e4a1dbc4c3076e130274ec0a1014e003c27b836309813a6e6d885109d33248407988f29d2f244c07988e49d2b18cc4af4bb587522ed2749c92712462e0c4984e918672390a731ce631d2203cc488891b121e24746a489169d2323bc47088e911da35244714e8f90822ce42e78e4c9d173a2c2884e8d9302261c4c7894512c636ee31c8dba9d17393c25343b7814e0edc0074e898d0624ba743c05301593a164448e838d8e24ca514ccf312362464490891f118a237431c8a289d0311c435b86d10e3d39fe173829e88e30f5420c847086b306941ac4e67932624ca683c3a91a0d393e0288e6696eb09dc23c8ac090ef308457886c7110620fc43b4af192aa263c4b1847916e921de51e8af110ee393a587cb0f077e38ca578c98313122bc44c64e7d90ee1bda73dce4517d61b24441883f0e1a307c725893490770e5c1cd800b107539e61ea8419073539de08485aa9ceb00a401583369ce70f441b183969cdf21dc73789829ce307fc0b94e6f931218c44c64e6d9be61b22735c01f11e139a67318cf312320efc48e4e67821603a2732c5f90c0233cc489891714ae2472731ccf3124139866798c291235397e1388a9a9cbb16f42f84e5b92a611e44b04ddd9bba234272cc03700720d3a72bc91308f22442728c00d072637b47284e55801a002428880e900520e4c729c3d707a21302728c1730056081a727c5cf0dea38ae715894e9c9730847254e4d92fa257449f83a9141d392e2e9887f11da06044694e4998522622723c70d183e21fc4974e459852261a721cc29125d390660f870c9c7f1b1c4c04e3d84d21c7c35b4e319c62263271dca551c73) (ReplayFast.packedGroup 6 0x10f47454a99894e01d45e38e768887028c2ed85f90bfe039c29386e913da00dc221843909262a64564c4a10dae0a8254cc4a71a8601f40aa85ab104b32046d944418f2a0b7c15084a100f601d43748a790e42209476e844101592096374850f0a4e27b42608a9881cf028c2ff85db1d2220945648e9f0052106437480e70bfe18042fc8df116ea398c26a85771ba937c62fc86011be21b5c7034df18bf217fc3008df11baa15dc7314df18bf218047328df11c0f0aec6d885110ab62c542bd4df18da60b9434540e78bfe3a7c56485db01cd375674d84c281cf00a473a841505460a7402882df01ce14426e0c92b0a5224d260bcf0112c925e64c6852912ed1056151829d05d60202051c6e5014610542ed8c170bf617f456484a3126614ec4bc4d659b8213024bcc51312f233cc3638921110628f44784c179266028c28984150bb6305c5648613094635943638883147a23c449a4d6598ba324637483e0982f343c20f85130bb60dac1e8838f0c06242460b84c10ab615dc6798a551239305e7628e52921324946b2892691e31be446bceb512190afe37a892f0c6624c2051c6e5014502fe07988de8147105437480bf0bfa028c15f8e4689ef33cc78742bf840e1a0c3638889138e2e5469d42538d8e22244e38d3b040e1a0c57489a70e1632446ee4227811a30ca103c91b11a60afc4824171923e261c46b89551212258c13b8b6f0b7a11e465b40a3882a02fc2fe85fb01461ba42ed8e91054e05c427b8441040e33cc730891f1236231448b88dd0d0616f460b870b111204bc2b389c70d0e2a92103c9330dd2105405f85fb0bfa05c474885db014613dc22086c71112271c49785db0d06283c574870b073a067c2ad84c11c0e1284007822702e6081c129803904923a0227bc39311e2156c2bb8581077213dc5acccf3162a246a27bc02916b20b7427b8e75098a029c7544b599896356a478c39300523a7c72a85111b62132416083b9007206da0b8c415017e028c3748e9116b205c4415c92f0fa71a0c6d9417189f20dac2fd85fd1be223c41b585fb0bfa13e46f881708af31a0c2de8a0f15d21c2c1218433025e1d3441587d30aea0d1454f88c9012e23820b8c58b0bfa17ec1b584f9066637542ed84e3094e01e40378bd5001e38f40da81710076360c23585790b5138f615c80c1058137c62c5893318da3752501c68314062a7a6eac6c711121fb44e38bb5141e2ba43418c290486248c1d3870b025e1d341d4882b0ae931b62718d4296b3105405f85fb07263a7c2fe80a30dd2176c748836b16b231b2478c91f11ae391404b88f098db0e4c0148e9f12662fac3648889138e2f1c2888db1125e1a0c2de8c6c96b33b8472785110ab639d4499829d0d8e0b74444870b0fda1a0c5da40bf8dd202fc1f04b0b888e0ee2220c57709963a2c4f6844109812a6e2ad888e928b2efc483480d8c661a7a1f0cc8104472e5448640e78ab6228205fc0a30dd23a4405f80e70446184c0df82a70e3a355405080a7001e056c7748c8107c22514363870b1112271c386892f025e2ba45078243035a10cc6ea43e19a4e15dc2658dcb0b59088e74f83930052203430940e79dd6394a05fc0a30dd23a440738223017e2a6a078cae9123502fe640871d126635545858db30af202fc745851109c63a1a05fcc8107c210e405f85af09c6055436380f1110622243aa89c71d7e1c2c386892f0b7a2ba4507862304860f8c31f86410e552c2e4f68efb16152a6e74f8a9b07252c2e5378510953700a4406cc810e16156c772471f923a03cc477457b923603cc47644718ab61442111c0e70c25014e029800e81cf1ba420a836b07ae0f541c7871d15e23bac2d440a3806a105405185fd0dd200dc4f68edd0bf60ee451785db1d0a2c2c0dd869901ce14442bd84711c7a1c7c35b8223045605cc178800f19e620345ac40e7806a06ec06a80e7001e05cc6f882f11536391c44b8f0f97d61b245018d3a9e13246c48b8b2112252c2e01b89ed1dba3a4416082bb0586067c58589329d0b00dc4f6839308323a12767c921122e14a44884e85806a00ac10380370d3238f42bd851101ce003c0b9819f125e2ba44e38e8481471ba401b89ed1dba105474880a3071e3b3c1dc8d55145e391c76fcc811e121b1c44489c7134e246c4878f0f12393b760a08ede9d9f1ba474884151d9e028a648c56311f9028e01b89ed0146324430183b90726106438e8e511dba160c2648edf82721442648cc910c253b764508e33125e19e46d94e518af63c4c2884c9186d61c744998edd1dbe3242051c0350bb63c543018e51001e028c6aa4f158c261c741b583d707a23b74578858309812bc66488af09d973b2c48b4f13826216ba6f6c319134e236a515c0791c010afe13b82cd145502fe25385b31b96031c03780bf057e37b40074f1185b60a72648c6c7110628644928935125632444934f0f9706244a786c305024e038210dc6a104361a720fbc30b060e08fc0fb4f0b875217d2784c8f9120e241468488fc9e0f2b6447c4f0587ae0f542d54b7f84ee2dfa781c06510093c064ad8529129110563728414830b16640c24eff84ee1f62447c70f111e0cec48d8b1712393bb64a78eed12ad3bf63218d8a9df700ec0d982b905820b847434415882a3bca77cc19305393bde2bb84c09deb07e40b94ef3925a))) (q (q (ReplayFast.packedGroup 6 0x13ca084c5130a1a00b42ac810909fe067c6408935125e0afc5a68e5c82130ccc5ba810905820ae436986d705ca02b401b81330835042608481b68a1b3b4c15f889916720f5a27bcdbf0982156436b811902360a9437484f281971b9403f86ed01ce176c07480e506d6144c1c3800b06c6130420a80cb1269105644c87391d05032e28988f1165e2e6c15180cb01010f56466895f11fa069472e4387921224ca051c8cb034a23ea03fc0a301ca14ec2a280e9083e0dac20a83d51a42124c37486ed070e01fa20ac0a301ca14ec074841f0bf2348424984388147039424f80e9083e028c1ea8d210981028e072853b0a8a144c1b583d50dd21bb405183811d1a21ec3638883111228f44e386f51c9a192c31c8ed114d90f561c48ac4844b17e4302839a80bb2a841d4805c8213094470340e98a1a03967488ac5001600341b2836301d21ba43728e350a221bb407284150212089427b8e5307aa321a27bc83b1dba28bc3078d55111e0f565878e2c844b0d8c1b2800b0bb60e0c27982251dba28bc3ca8e31190e2b24719891b121e245c6a4891082131bb4288810913b636fc1ea841908e639e401b80390bb6180411281b716ea0b0415c82e5018d105607283650dda002c084836306d60e241c08493070a2a642708df10b5503961b2800d0dda144400585f90c0a181c27b883b073639e4072802b033a186473a84150885186638d8e5089ef0d94005810906c6124c27b84388b0713a46a144f789c21862279c6011cc5109e6108e8e87af3a4c497438787022a62129c58312e905c64668b6f11f903a65628e9106d638d437486e501d205c412983830702394c43b42538c1a05c4372800d0dd21bb41b1836b07122bc42648e9d07c105c6005836502123c1430683650dd21bb40058389070e1b9408484f90b1605c4257871d1b9a109c4998c810d8e22244e38c870e1a24bc0978ae9041715d4121875c82e3184c38e89330b5a3b7c27986c705c2222449782b9138e31f2074cac51c6a1b943748e9106d603a40b885fb041505c637481710dca0dac105c93304161b1a119c2db053d082e441883f125a2f9c497417186ca1b9400686e90dda14441b1800b0bb60e242fe820b044a00d476e81b7145e0b041298170844b0894608420b86c600341b58cf3123e3b3c27b8eb91d7903a6562800b06ca38d4084861907ae38d4562800b06ca082c37486ed06c63a440748edd145e3b7428880d50dca0dac11946198d5616aa074c51101aa1b94376836b1c9e03a441d8d27004e380406382338c2224cc43d8d550d8e220c444883f147a1e244e389f51c99082e56283651c6a1ba4376851100160d8c74885db0bfa082c26484c11dba135c1128e4f01560a8c17a82b9033e24bc57489c71112281c499420b9d222b14005800d06ca38d437486ed0bb60e0c1c483870bfa1b9428880d50212301c01a80e51dba082c0db802d05823b4c0b8823306261b1c4418889147a1e244e386f71a76225c1848b95172e186448242338466360c3574c07844a393c1518933140e222472189c7124624bc7448aa1180e244a357c6af0b5d38d63748bc69c0f092c1194dd591ee370616688c6887b10f422586b69ac725744bf8a5712e52ed65da895e9a1f09a435b4bd983f605ca5dac98514ae25d2595c883111228f43aa886f177e2d5431981050d3e189431382190b861d1a4bcc97912a52b463aa8624958b1bb403f4a03928222e44698d631769263e4968639125d032e15180cb053921ee4c789651312251c36385bd1405160e29489508b0335dc4dd43979ce200ea19ac9c716dd01fe372807e818f3b74056407f818e028c19a80e71d220e5c30286071daa2b44014841f0b0601fc267843880ff129c43d8dd50b02156c1dc84c51d4a01fc05088a090f71ba46798f08904b00e443d45838c0a3b5420f802915a239d42c184a10dae0a7a2c1c849094e01d421c8dd50b0616041dc84c501560b7c5ec44398dd220aa1cbc0c701460cd4073836b072e2b441ca841f104a10e254cce311c7238d471d44398e422a6426784389533183c25386dd05c60bb454c8438904b0e5430782e91cea1c8414f84a10db90e5e051860b018e039c73480c701460f5c3908a790dd232046d988a10ab6394a063c0a3066a138468f80e71c7e0e5c76a871b005210642d986dd018e1a2a1cbc0a3066a13840738e3f06d60e5c56883950832209421cc6e9125a24d41df8e38872f028c30583970a1d0e6673d8ce6872f028c19a84e11a3e039c71f8d4307aa1ba4640843914de2caa19ac3350146039c1cb860b0c0a143a19ac0a301ce0e5c30283d7066a0dac1cc498b9206110619d8e4087331c8453c86e918423b4c4928dc11d550cd605180e7072e182c30283d71ce639e47488399088200ac13686e90d2a2a6c56283350b55110601582df09fe35b473a829c81cf1b9405185f901ce11046878e07131538f65a68b5498e703cc4778c7311b5262e29d85f90a2617fc374898a9c0f14ec3908a7919212b266408b9495332f3454c8510904b15dc595474591822cf446d44418882028c30085f90a1f02fc486444399e6243221cc9ed0a1e00dc21c87448883039c05185ff0bf2176c748844108861ba456485ff094e350c03e88251baa2a662c18581064a0ee426248258bf217fc1c88df1153220926f8c473006e) (ReplayFast.packedGroup 6 0x271c41f86a317b611e41bb8be90eb12f6e5ed89108a7314e424c4bfb98422f9c38648c99192250449b890f11f211e46a28b6e97d3240c13b891897cf2e345cb84090d0611e41d488d316ea24125cbc68312812e3634189508a73040c29c4b7584ee32dc57e4b738332179259fc92511be2cfc4554b4d832e317259dc9311af224b233bc6771a790436116810d00591e7e3cf80e08fff10343ff4b2f82a616aa286c9790a1a305c5c18abc910f16f44434b2b9cde2b32587c135027e0342578c92d0dea190c4984ac99cb63bfc4834565890a15944d14ac585a620b255ec25313112aee4f088de89e7009c2794aa18136003a065c6e501950f1e39483c6953308b411581e49503375c6f348279c5a1c2a29cc025104e14e2108c55b19fd032e065892d04223bc2089c11102260a7a536c961077e2592517c4e71a85281e6378e190e4927fe19c871293eb09c43a042b58f7a0ad24edc83f14e231d43ec42118dca08424cdc28b1009215e49c85631279084610886e918791dae2898de7041a0ea42da8a930e161c3c5ab8a8d0d1e215c3a6881110661dac3e385950126052c60d4857907e28f4581835a8f070ea45ee453796061af41b943e3851612621adc53f1b3d08461088932847b159c2b48ccb1b3e1e0a108c0cb06b618240df84f90dd230841088c1f127e25f44c186c7110622243aa89c715d2283c614824308660f8c1d1812f0eae1e6c3f9878f15da05940d6833b055208f4320821310ad084637480cb18420d6c30481bf09f214dc4c48947177a1b1c4418889107e1d544e38ae9141e30a4121843307c60e8c09787570f361fcc3c78aed02ca06b419d823d0c7a08442e845378dd214dc3634945864e3be229bc537125d247e3578e4292131634573435b86b624ca47ac19f057121ee1cf864d10f5223e325847110f7266c580487799e62462427c31d183521362998cc49077068c3478c948fff10442e7439b873623da3f2ca3d107e192c59d8c3086b71ba41ad47d5881e1bd23e7c3211ad11e8e2968d4e86b70d6c497475d933e1cac30bc53315021be2238c3790c96173a1adc0cb0c221a0c238835b0e161b9446c86c70a6f220c444883f147a271c6a8887f15ae2bdc5078d770a6e30a21adcb15157a30841de86c71112271c574835b141d156655e835d907e28f46b8435b98521a0c09784330eaa06940d180330eae1f543f2834506ba0d6c3ec435d886612c41ae83ae86b709fc1808c5b06b6273a238c0cb1259114e341841591322ce430b8e5c8197032c49940f1805637f2065c0cb01e10be66fa8e751e2103c637686e50dd224c44868935125e18cc2de86c71902220c2ac87550c4a0bec75040cb81961bb437484550bfa17ec07884150bca198c33784f305f110560cc81910dda1ba417c8de709e612ac016829919ce36c473d83f508e230f217cc6e91d120be2204c68312350be637481e1118e24bc49289230b7a1b1c4418889138e1a1c5e98a0f0e1a30f41d183e31932355c39441e18dda2432065c6e50dda1ba406585fd0c06102422981e10c5e105446f8d8b1269078630185fd08aa17940f081d71d460ae2065c6e50dda1ba417c85fb019624d236bc07509551abe44b890c8d572aec42c464f8a6614c45734207947a1d541038bbe8c3f065c32785e48133026400745db8bb2187a2bcc5bf0bdd115e6af843310da2ce450742ad87520ab45d04453990213e4490890f123a246c46e8d091226114c16a88a9191e245c36389ff1719114e31986c90e161d44386845b08ae114c0978b2b047e346a204c4f908121b1c6408883147a3b4c6f689a7128a2412204cc811242243c48e891b11ba23d4684863305921d44385870d08b6114c1a183411a350be664086130e3e3a642bd85790c660a9c20480f319e6230467a82f909a615dc64784c10bb60e7470f870d05f6215a17ccebb1d323a5c735847911061c3443a8a3d05f22efa204c57b0e3e18cc64088c511ba16f416986c90ea21c2c44188890e1a28f44e3812f177e2d5434384090f9d13ce03e84f287971cd43ff83ca8c530c6413883048c33170442645db85a60b5c45243cb87920f2c2038460840f0c6c18e82fb0c52306a078c6c7110622244e38d3b01e2081c5b78683141e2ba461488f915420e9c1d1833f11fa316c13f887508fe011402480a301722fd445344558bae01fa078c8d316e6230a065c4f90af20a9c07888dd11da33cc2c586c71112271c06540f18d8e15e415384f91106222451e8a710f12271c0788cf316a2362c2c5841108aa032c46944558632025c61182d30e1a1c3c508852b08a903c644489c71106243c462891b01e21a0c6148a0f0e162a841ce84330746156c097891318b609d426488750106028402280b9115115e65f48889138e34ec2bc88ed11b62dbc4604579840e1a0c61489a7012e230a2acc883147a1bdc49a453d8eaa188a286c94709ef24dc294893c89e7379c255439b991e22aa1c3c51315c90cce1d389a2857f11e457c42618a7a3b22112c31f17f5042625284ab00f613d2074c1991d4d039e3a987a304c10396341884e819715e4614407f8dca01fc072841f0196039c1128ef281cf0dac065807f01ca144c20f80e90736394c1c340cb8dca032c30080e5083e01fc11286ed01ce0e0c1b1800d0016176c0748e9109ee1ba408485411736)) (q (ReplayFast.packedGroup 6 0x1c6c02680cd05be0b8c17281e31232395c46e88c511521434663890e83c724b4086871b009a1b6418280cd021a13ac16f82e5124a0b0c27988de819b2434496810d060a19b449385b5124a1c6c026847903c60bac5c287d9109603341dd8922819b1c6c2378aab0b52033440583dd06c638fa0f1c2c30e3601340f1853909ed078e38d846f0b6216a408a826102aa00dc01a81e30d761ae432b86988cdb04341828925009a249c38d84eb09de13dc1618539912e14e45c2827705d223e435188c28a7311e42da87d90f6a212c4e083bb11f114361688a1c80bb0ea402e44f7914e09dc2da88ad116211e465b83ba89e709c475a892711561e144914305821a013418244bb858e22aa182c71b0db508f6773897a821b24ac49a810d047a24942948304847b0b0c16f82e9124a243444b8529125a23dc46385b510f606944478be30f6a1eec51e8839199608f2086c92b009a10e436f84d90dd224d449689250a52248c567892e8103020414f82a11cea04321e2c22d00590eee23c85b50eb2270c1bb8a85078a173c33a83ba81030144085808088ff271414f430589f2243449282c319e60b8c49685b50609109e4918c7f11550c1649a8897170a23c475a889911261eac3ad87c108fe30a4546870d060a0c1c46f8abb0d1e02ec620879e809b1b9402643f58a3a12521bac7170fa5013602680cb0f5218041ba850e87ab03cc486419f8c0203ca063c9c9137d013602683751921013602680cb05be067c22a860109e603c46f3802d1a5a1b5c25284e9066e0a740c88ce7001e0fd4063419f819601341ba819e856b06dc27f419f8dd219b403f83b7033e0ad471843b78a761384252419f833e0ad62678eb2833f067c6b14067875211e402ec1a50569013649a86e906ea0f84065804d0f5218042ff837505be32fc2138da10332339c053805d197e0b7c26a83b71c062e2c14f405d86ea1ba464080cb0f520b7c2ff805d00ce250427b820788a62d52033c37501961ba416f8c8100ba24bc4958d491249017648e898512a610544bb404d926a1ba406587a90c0217fc22a837509f2013402e8067127225042de88c880cf243464080670b16081c25d87e9125d081e319892e80cf24744c285bd0ec501764118c81176a16f431985391d960f543f48d4912910136640876b009a243c49c89410b7a1c346598339040e13fc4258c7c809b01743b58c8105be01342c58067122612ee4af870b0e1a343422b833f1a35019e16f83a900ce246c72b850c80cf0ea4033808309761fa62de8b83109628f43aa8bbf193a189225dc95108f2294c25d8811102a286451e87ed1516330c37b884f0e19019e033892e809b320431786490c66191c2f2891b11a625444af81911d2a0ea45298ce7010612ec40a8819138e2f4c54f870d0d7e16fc0268c7a8ed7320416f8961130a396c717850d8b7a2db43b5405d9902208c5da8067010614e4640805d1d95019e657879480bb18cc640805d16aa019c44c845b10262ce45d0895a80bb16f46408c170a1a017442585710fd1208e4b08e5b1c6622da213c2df084d1ea649a87a912591fa6103870c8fa713ac53c47a986ea3bba3b5c795010623d2033c0670de91d8e46a890715921d8a388c17515f5067e16f83bf033e26121bac6e906e91a9e03d82eb09d2208a15acaef011a0b2c15a88188d4b13bc60546a386ee22ac12e88f688c30ddc12e43ff86ee0a7c14e805702ea2a421eac8d112b6253448083a908f22dd211ec23d18a90dd649a83750d4a01fc065871b0da217e41ff84a50a2620ac249839d1dae226459c8a0f125d0dd623083d5019617e430386050d4624844c48947130623644bd8bbd0d4e38dc4b2871107523034674805d117e1e9c3f4808300221c4c1e487a9067231ec1ba879519da23ca353c4cf13b2124c36e8083073a0b0c50788530f7a30cc4858a7919e51a8e06586050bf2181c1ea84610d4e215c35187d31236257c4ba856315261dac679858312be158c1d488d31172280c4b5837511260d6c52c47d381960f542fc860708c21a9c42b87d2833f0d744258ae91852067c19c84fe90af124c1ce892f0c721a0c5078b8110960dac51e8c631a591a9e4be8919131633cc53c84cf1c5a2c52230c3d507fe24d2213ccbf1ab50ffe06585f90c0a249461086070d36109c496892307fe24ba20ac415160218fc5808641047a2c5212ec01106760b2c12e43ff86ee18e4341887f1b7a20f442289c3073a0e9c1d189df10aa1fbc44d84c115d227443128b0109ba0594468891707fe22d2213c461084e1a8e5cb853990ae1c2a213cc21084e257460f8e2d1a95109e1bb842712be25d455e85631379109e31c8683084e36d444c8c170de911864a68949171a2c321eac0cb07aa14ec27085a9094a1a9c03f43d5819617e4303860509f20f5429c84d51b7e29e41ce8925126a3084351892d08c2248a351c83d13be3a242f745398b16308449286a312ca26244a3898308f20ea45de8377170217bc31d863d1096286429c8b228d47248c4968925125e249c1bb8dba87ab032c2fc86070c0a0f546df839d124a24d4491892d125e0ddc31c8db887ab1a8c1ea446186ee392a1eac93912ca257c4a4895d184e0ddc1ea8aa710fd0ffe61a8a0707fe1fec2304a29801602aa47ac8f510411a8e6108bfb17ce23245148a9f1096) (ReplayFast.packedGroup 6 0x286423d8c190dea12541108101081e2b9c39980250ece1f84432836d000601a414485c516521f62001c003008617221b6ca1908f6125420787c306ee0db432885c500d2010c02087d90c361e7a2e2ca19092a103c65585c50e492fa600180410f3e05a421783ec97cf2cc425483910aad0ede22a83b6978b13a41e9899717ea350c3d6c41f0aad1c9e39387ac977b009c2ab4ba38abe25c2027c81d009e29a24d2c94d134a125228ec5b70a390a1e5d1828712912ebe23689bc97470a1c5d14b97926a2e2e28f892496c7225c5f141e38e36078a3bac57f16c502f63ba80bc942f181c50b4a35829e2a5401b83248daf1b5c48647b78dea1be420280f71bd11bf6450855b13b2020c3db88f10a262cc402b86fc920324042af88fe8dfb1bf451a8b8a8f6f1edc44c4b8b970a237c148831912192c1e26284c102822e5a4c4cba706491ede3db86fc84f709ec26786df05c62e2c3f5c6e30dce0f8237ec98911ed09ee13d8b8b0c02182c38b86fd0aa234b41b586e312623204491892b160e116c43687eb190e156c65084928dfb133c37e8baf09812c1e4968b070c6224ba5dac5131a591bf60158d210dfa34b25d7c55b185d053e267814e84f7133c13d848b0dba2aac30082e905c62e0c5d7814f829e27625d7c4cf172e2e9e01b814117432a542494b97864a02ac253800b0aa60e525c5c6070e2a122a5c1c4a91c1a013c0058b8193b22c2c2624a8189d22a025bac4e115212db60cc802c8da3177c3688706874f0e8c1d389a08297146c0a54b29943e170c32845c5885a09cc32885c50fb12126424807b0e0a1fe41c584ac8e231c4424c4b238282161a3cbc02d148a1e5a58ec60315750a1e23d847912b106be0068189019a06bc01d8287076a36aa143c00f015e06240d881e8830720fc6a8817b030628f42db8ad715ee1ffc14383210fb21d2c622853487a701f417584e91bca034a127c41d0bbe00e412783d30d6110762ef843f0d760f4e1e9841c961b12340334afb89022ca2431c0170c06218a3b8c8f7125a22ac13b8770958f06642f042d7918e0b5c45549c18c8e2b1a3b8c927125e27042db8770901703840af830a8c9f330c327880a95eb03841854acf8b7a27d247cc19705ce0a7231bc17511f1097e31b825f0d3d26964a689a512e52b264918d0b125910a6189858e823f275c0ca802c816714a4441888111161ce450c8aa910722dc458e8cef1892164c2ca8429023e02cc0a649f5921a27d446f4abd9292254c5c1893694032804618426585c2005c13248ef802e3502124c8ed11de2efc479416f849205ba35ac26703da08bc35a4abb85ce3782540c06f0951265e2748d4300f60bac54084e905d6265c03f86de955b139452f4aab89d2278a13dc4e504f527be2ff89ee954f0ea40d282cb011a361457e4a918e2e1b62534ca69103929b65368924951713bc4e443cf879e16aa040c71b0c0e0202536c92711ee30744554a3784561aea50ec4ef13c6183c36c4a0384de364a4e4c2ed17712716032829484cb09940d981ea80cf1bb403349c38c0e25aa4dec6bb0d62093c1344475815200ea213c42712590f6e1ee83db083211d24c5c2eb15592626619890c92d70bb4556495d8c020ba443146b98d722432490c9e714f61e5248ec2e3174d21a6171886884f7182c36c4279900e1d6c24a827b04f22f1248bc6610f2d243e013819913ad242e69a8d37053e066403b802c91f3179403f85e08af30eac2bc48f58bf2334a0a5c14b0b29236627888c98c16361a45bca6d12b922763008a16912b0ba43008de0911f3bbc496487f8dd239f2033ce3500cd21ee3018de090c7065c06681bd83da07a412581bc90bf231c1ac88f690b718145d746578c0e195a42bcaf511ed13ce38a860709e5213e276846f1129208e3748e109017330c69847e98012368a3e9c58b007d1ea61738e148f3f11ec6fc478585a228da3b5c0f51c411d8e0d28dde803f0a0400f41a78b82069a370c48d1d291a1e2de86868daf09c442f46a385ee218a33ec2711db519c62658ef68b470a04733436586ca33ea0d3c67d034e17c229cc04103ed019e3728066882b30843ec4067809a019c20a84d50db21b7c38d853905be324229cc067009a105426a86df0db21c6c29c82e30a1d14e6033841509aa013436c871b1921105629c841505be1ba448f4415926a24ac48686e9124a168c49786830829168e711892e8a7313e449286e9126a24ac29488f11136224c44e885b1072322461e892f0ad216f434188df121a1c344fa833d08fa267c3f98c9903e62bb221cc1971e2103360c88d32810313bc32b40678872033402686a300ce14e416f810d0eb21b7c04084eb0b46144474f86e901e219c42ef4539921a033421c86a30d72019e026871b0a721b5c486810d0dc2225c492892711ee22ac4918067118d1b860cb82e91a651b5e27782eb0dc11a8e486804d08721b5c49386a31262249446f847904e203cc17186df09d6248c1d48dad19bd1d662778d668daf243435186b991ee320c4d346a38872013429c86e9124e2434492892311be24bc23c82710b7a19b63418a328caf0bb437045398e36331a27bc1971b1913ce17686da87770bac07a430582ea322a130c2ed01e9033649a80cd1259043616f86da819b3bbc086871b009a03340f1c4d50db103360868305124a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5436c819b083a17e432f85e10e2a1b6c0ee824e833710742fc865f0bc208a42ef871509c22fec36d81dd033626f40068e24883b197c2fc87150dc61aec3598b5d006a096412b86e50bbe17841b581750dce2fec36d86d9058610740f184e109de16841438e250e0e002c18980ad05822e1446f828f0f4e1ebc3a08a23174a126403288aa96bb197c38a85f9087e2d74359424f883a093c2f049178bf6245a611c009036d30761238b7c944b28944574c1789fe34644f34aff8a962bfa608c6df0db613543904c0b80ee32f21edc3db0981301e4df88ce963f180458f424f849e08a41344bfb8666197c38a85f90db2243c2a7841d049e09a25fbc07717ed153e38c854f137a1c1c23687f897ef0b7414f4ac780e2003a335c66b158d2fc6033894b163225325b6cb6d05392ea63298c2c8f2f17fc3cb4b3589c22792349c4e501ad0d9636f86dd0c0a1c820b7c6b10d6611ac1b2816f0c591a46348869300752c0638b86a495af13ac3904abb949e2582439c27710e525ee03c811b094d24fe27482eb00f6033a315c943128e0efc49f44539752006a145c841100e1d6c4ee828b0935105e2708a01094e3344039c073001d0fee3758c8686d3177c31782df019a065c15a8ce7152e0434056800f09aa133c25f806706d21bec315841707f600e40db82b9067225ec16f845295132a246a644539c923b0c5808453125d25ee4a6896712f625d42298d4c856b0b7c6738035027e0ad255ac47b182a12541b9806300b630aa525c68f067a1c32519c5bf18bd28066e88e04935315fc26181330b5526762f085df0332292a4c9c07d0a9a129a44bcb0f14f5205e4b18cf912dd15664aa851f12dd0db65f288a08557244c13b88fc82ef0b7462540d9894a129c1c5808980fa00b2024c2ab009224c406c89230112243437586e70dda24bc49a89290c6615645aa8bb106da144c5cb892b125a137c0bb8af28ab30aac4ce436d926a18cc5aa8bb10a262e5c495821989be3362044c2ab01121b2206cc04912620aac47b86c9110622240448a3d10de243437586e70dda24bc6408c87126a24a431986350d3e15b42b78cb50dea1bdc10c8dee8113225c02489311a0224bc37186e9126a19fc4944049956a205c47b8089125e1bac48682770d5e012415589b3118e03645fb892c81b3022449786eb0d5e24343298abb15462fc446f4089855602244ce80d881131bc44c989270556144c5cb85191256132c252836b0112248c66c892d0c72280206ccad70df21bd4496863f0c5e185437884f9009223dc37782f70112248c54785fb124a177c1b58abb1106286424d81011bd637a2044c6f105560362024c2ab0092243437386ed1252264c375892f011203644914089924e28cc341836c80931b044c98927055623dc44b8abb110226bc5ca8b57142230cc158855b0106012464684c3016226a44918559011126a651989a912512aee15586c89327264c55acb35125126a63748e42932715ac4c989958dd630f24c9c56b11411e7e27680170f3d17ae1dc8a9500163832089c11302a90cce32f8aa2855723dc6e089931be60aac03d8d8f0326380419989350dce1b943d4890d17ca2d5a199c9931be60aac03d88f71b82363c0c98e0112560b0c4178313166a24a428c8ae485572cd449285eb126a24a4155847b172e248c3638ab511060ddc51e833290c701ec2718d0285570aac40bc9350bd71b9c35785598dc6390a155c99311ee37046f98863125a24a42ac892f0dd61abc1554559858615621d9c5fd15750cce60c892d06262652155c90d05fa1c34518870f149e1a3c495855b0ade249c3ab84d70986020c15589a881370ecc04d42ab84ee26bc15b85eb035231143a040d9811223dc3648881135e03647218a310e1e293c375892b0ab6249c48684d71866020c26140d98d9222244e388f70d5e1bac4978c3d15d2157c15583331255022649a88f7115637cc7368b35110622244408929147a1e244e389af102e24b43f28d7701b21abc375892f01120aac57440d985fa23dc7218c290e1e1bac2b7890d0ea6267c13b8b630a7e2b9c3cd81a9063a03640fb4b358dd21bb448f481791ee205c49786eb0dc62434357893504ee2824364893113662fc432988c71546237a40bc8f70d061b245af88891256271c574870d05560cce36488830d0616f440b892710ea0db423d84cb124902262de86cd1106222444087d918c2271c4d7848915d2283c04483329467120423d8927099a2492431c2e710c5055e00b8c6501422cd409b8156848f1c2c123870e902f120451940e58ad603922d2c5ff102e0e3c4f78d2f07be16946704b7989aa2a42501ca0311ed2926140892d124a060423c8a49167d2ca652788e4884310842524a2586ee22b2219c2df053d0f6e5ef83da855f14c431f86f4855b00441e5408f95261a3421985f4802b22044d781a5059a22244e385f10d7e0acc157812b0b7e17d45e98aa90e760ab4046808f10021c9400a8c0490cb142420286f4829b32240a685948f3f11bc30483dc8c372de42fa45c98dba1b7c3038720835f12a420f8b30813f29ac03e8c028137136c00b82e7013e026c0d7800e8b8b018c24b40d3899e0bac1e9807b019e2894069436d8d921c2c444855b138e359208ac5a90b6204540aa42898a96300c68b870680870b8c5dc4003947a) (q (ReplayFast.packedGroup 6 0x204c4948743124d1d1616f86b88e2b2aec4b646c390ce35f400746bb8a26221230cc47913d5131e26984c6891f157c64344378d7a1bd424785ce8167091c05942cd8d9a02461668889110200544e389af15521d8c57e80910d7a1afc30c843717961d5a353c0831af50f161d480e58902034e2de80e4815f01ec175801d07a602bc06986a7072220bc1e282a081a7034c5a140af927e0bac2748b4b02662a045fa80ae8cdb01ec75b45a189d21b7a26ec6e912d9073613785b5058a31a2047c1a50f221ed442581cd056220ec04780e6837305b40dc430f861e0a72069c2eb09ba350c06985a71695164613d84f28a3b01ec4e5436589ca0d92286c4cf142d12ee58a84bb141d13ce390848a8977156c1ce8492849f093c47b44619a0224ba198c117045a0a6c198445391be09bc229445984aa06ea229c8c7158224ba20ac60113a9100645588df05a2231a1e0c6d9173a1b721b6c92515c222aa1a7c9251156237c20089288513382c2d6425d8c022de4495827b00ce036c494424f8976237a0cdc60112d625741748452824b2fc44a840db99c6028e05181250e2a097406d8a79099e249206dc6e70e2a028c12e8459024a093c3028607033624942678b83029e029c05486e30b42124c06d855b16b10976372892903360a2412e892707521b8c61080e5125d097612786051245028e12e824f0c0e066c302801d06da028a155c56b119d0976092892481471b9c37186af0b22093c30289230dce093c0cd86e305121b9430286070146308412e81a5184219b416582ab0752244c19d88728557308457e884b10a210543bf8aef0555097646788cd118a0ea42b58b7e8147093c0cd871501461b8c61086e70c0a181c26786dd083a1abc161839d08c213cc0d28be31219028e37381250512093c303819b129e232c47d88af1222028c2da82cb17b621ca0e0c9ff057505a615d82b9184621e2092c24f0c0a248c3728929091a05a40e083770dce0a24127860703361c5409283c104ba0b7c53c8d5b0fd213540ba8a6902da279c27f80a9069e1b8c61083ff1086174c3808515108a382445a88d10fde113c61a425d824a1c540e083770dce093c30388c711ee243412e88aa878304940b481c10dce0f042468289049e181c0cd82df1ab61b8c61083ff065a35b45b48c16824b05a40e086e70e2a2d0c09283c087eb13bc55943c191ee249c48682770b6a15ac68341258e2a05a45a180b103820a2437282a70d4a2f941e08515024a249a1e0c95b0b6a0ea40728c6a8383066c496417f938e39320b4c19b125a093c14486070e2a05fc0b4845906ee16d40e088c11146019424c88030e821b9c36141c18512123438a817f02d2116435d416982fe0a24372824f0c0e066c38a816912d2256446788e706ee14340c088b313f21a9441e8be515b505a637381c0824b0ddc24a88030f0e05a455483a50e8633540928c1c8383093c14486070336249c2b5892d15b220544e387ed102220fc1d483770b6a26e454183c913ba0704361417f849e181c0cd86f1125a231c47b88df06ee069416283c116c605fa144c6e50ee20fd449240db8a96300c1448dcb01b50fd61fa851d099e1c540cd824f0c0e18146068a7917061684260855b18a516862f58d210072112421d802b0cca343a28ec6e5124e120449443f5849e1814303801d03360fd41b6c51d0d4e0db228ec71516860db21fac715049e18140cd86070dce1b941fa89270dc61abc26786dd058610741ce851d0b2330a4482451d8d5e1b0435e8461137e13ce61488d288c31ee44e38afd118d107626084c5160e050419284a887eb1b0435e84811276233c4598aa711fd0db60cd892d049e181c1b688df118e23dc0d282c516c61b9c486436d8b6a093c30387b9138e0fd41b6874487eb093c303860512460f063dc89c70e761ed441f85b5118e23dc0d28afd03020b140e783c113f10db63718db6849f1c5436c824f09c2133c37183158dca30fa127c7150db21b6c373824f09de0bac2798442849f1c5436c86db05861b8c37386e503360db42d084d5062a0b7c5c4892507ea23dc486847b18421abc43982771bba145412743f592d224ec46788b3122a252c23088fe862b1c5436c85a109aa0db437186e70dca066c1fa83150d821d7c20e896912ce24ec46788b30b22252a20ec47b12490c56496841d124a14744b3893b119e239c45983150b21147628e88d1127a22d428688e88a3b231c491851506ee210c0c088de87eb34fc5c2892d0a3a22bc45988b9116a289423d85b70a2a0fd228ec8f70a3a1ebe492877188f624a23afc8e708f6238a28ec92d0a3a239c4748c9711b914765c2892b125e2494494851d0f89168637282870e2a1b6c16186e30dce066c3af8d3f0b411d7e1b68923033624b4463875f0dca0a1c35d475f8dca0a1c38a86db05861b8c373819b05be168635785a08cdb22a445888b9115a09dc336436d8e2a1b6436d86e709b233dc1b682df0d4724ac48686a3124d0db638a8cf70db2136436d86e30dce1b940cd875f19ee1b6426c8d3f06d91d7e1618877083a237c4638927121a09c4524441d883a16dc01f891a8d87231413888c08d7722ac46f850d124916863b8890c883b328c475431584e2244428688a8849f3084357875f0d86288c3de89a51142157c603890083bb0c544b4419b8bf2) (ReplayFast.packedGroup 6 0x249c6928a6c8413038c77941dd916e07742b583bf12e106e65b388fc81c7082428780e304b608240dc8b4105de320403388df126a0a9c498892f1252249428f8b5511322ce446386870fd1096e12d8c8100ce249c1308cf912d909864948a21125d096e287820980ce096c2ff80e3041209b413089350ec625b2136c9350b3e254a130c9350a3e13ec498425b8bfe038c4288209821a2b5c54b41b98776038c287826081c71b9c071890d118a33ca071c6e50bfe1b9c371866b0f2e0cbc0718b090bc21abc37d86d909b206e2071c5ff01c60e0c2ef85ff0dce1b8c640890d0df604345ca40e38dce17fc33586e3032208243cb832f07762b1c219826d19920d2c35780e30373118438a40e3803217fc26c83db076a06e434a825b00760294071485f8bf219bc4ce476b80f60dba060c0c1029d0fee2678493098a05041fd471188da1c42391c6eb12191c462a4868a89e31bac27d426189e212343888723126213c42468da504c21d8e033859e8e47019c4b844f1924a13c42ff80d68e2324d428f8da5126213c446484fa8dab1c844f7408b8116021c4d046d199de366c40845a785ca168229cc0651621147641f8a190e22174a21dc9290a3224d21e9c2eb09d20f4c28e43c9920e2d2448243c796c22d521b7c2a103320dbc14f423780d6000429c415b8752248a01ec03d01731544196843a807b00f4522807d065e34a201ec03d00ae01ec455815b094a17942ef8175032e0a6414d88c70da21c1c49980490172248c56a85fb0e4502e605c8cad13e1056e01e807b115601f402b86e7121a0dac1c8838f071212843fc802d1246003c3728707033219ac14e815b12520b0c369893300921b3c16d8889118e1fb40088c3501720f245398083073a131449383a1149e021c667403d894e12ac1b58391071e0e243fc8923053e1b8c38382a305861b540ba8197032224cc463803d00921b344c6888911561cec3f68c3513e22f5c11b8c3d1c86327c0d083c6887715440cc843b054515561c485e4887715440cc8555148a128c2f2432588760acc26a85a71b7e13142bf876308a60c9449f476389aa3ac424545b19ae6365c76c45a789aa1b7424585b11d5e169a2d8c4d51a45169e1598a3509aa169c1598b828b4f135421d848b1d5a1b72229c4d51b7e13142bf83fb864a28a41ca84a8856713541598ab305d6262c1fd8d4317ea01ec2d3859d0a921dac690849287f70acc26a893108a6272400e83fb0ec60bac05087951b32396444b43fb89aa2724559871705d624c42d880a107f516c603386eb126a167e45184fb925e38f442f445385661354559843b8e2e3bca159c0c305661c5c50e42b3926a223c061c93109aa2724061875916f2285c37689350dd624a4497885f11ee30f4229884b09f6351a061c4d51392007406186d307f6020c05088df1906231c47b81a5058a09bc1598cff0f72156c4e38ca71b7d0fee2cf84c2818713544e480c30986156c35283fb142d030e26a86dd018633fc2ad841b0b6210ec6df4a1798e624324ffc5250e9527e62d881330985279651483b893b72af44a849d58a3e2ad2413cc1f104d272e4de89c3909612ea4dec83f147a173c37a836b176926e6173851c934b15f470746978afe1a5a122c5f3048a17ba4c6c2dd105d25ae014846d083e1a2a4b3c4cf05ca0b7c5c141cd84de06040e6808e819f01bc067495d8c822c546148463141d252e2928bce8d6729343dc443f8d6610fc34c493f8a922cc2001c51f0005034e1d480d2927b24f409c88ac927b014c09c800a92372a4c3468bee922b1b1c51f87ce9227135c4cc42b1859209bc15849018d1a27ea47fc12b0e1d04fe09f80ac91bb1c6c67b48258bf227922aec5190ab9203e0a784a88abb15744078cba82d320945c7816891a30b8c2e446fd899e270c50b824f0df9233e2af88a0918b17fc66446c582f61b1421648bf9b3233f40d98d108a6714cc45ac06315a51f563658883147a14c43ea8a268b031f942c048af8ad2048c2ca44db8ad23562001ca19000630520abc2e109b6055a362c6bd0d82276a32ec65d1339038e071805488e7138c2538cd100dd1056239843b0afa1302077c88709fa1bd205ec0bd092d03ae362809680eb003420a400f80ea003a071c0e3001d029e053800e80db01b4007406f80de003a028c051001d00f601e800e8017002c0754009801203ba456c00901d502ae00480aa815b002405648a9915e22cc60c88be91472e5c49442898a9a21840888288912b01e42a68ab88ee31ba43298771102921e633d8877925233e44934867974630e23b8c6530dd21dc4433487396be23a2433c93119d624aa3b8c6530ee2135402188518dd61ae2038c7710c0201c432e86530fde21444b584cf1706010c0a785910a9a218451a83250afe124a428c6e90ca62052421c96d14ae256240ac9271a4a33fa3f7c6010d250c16182849a8fd30bf4079870d0e161dfe0978aa48ee3194c038850f8dd6143a3b1c67b04451d7e02b8083019d1d162ff86928cb73c1c25c8ad9011a22b232cc54d082d177645588c7059623da1b4c19102e5017649388ab118e23dc02e892280e31bac32c86e90cba196c329862f0e8a176c66e85dd0e8a3044038898d12ca2d9c4b84071912a1d1436d87210dbe13bc60880cd0d720da4673807101060a7c18986f71132))) (q (q (ReplayFast.packedGroup 6 0x65432c802c805f0bb403d882f1a86265c254897b0f59008e1d4808d058e26bc5548d7b15de0dfc3c185610ac9007e33786631455000651e801f037e008c3e78000803f01ac51e83190df229c414087d317d600fc00f8040804701ac51e831901021be46c5862f00461e245388271037e000429780f90a561494183867d05860b542d189290672057c45589251256138c6258927008a03544964001947a362c18c86f90822008c10f878904e21ccc26e877d0fb2012c19f8097005e0004405404b947a0c6437c80230f1218a472f815f0a0200be0118a3d1b16087c18c86f908221d3c3d0874b0f161ccc3be878904e2061c57b81f7009603840178127017503562518d1e808b087c3c48a3d15ee172c0fb87d90f4212142418730808314ac1388023147a0c6437c8d8b082213743ec821f0b1629c41488491012e14d200fc023147a362c10f83190df2104400f878914e209c456280eb05a6397c148852b1a3a01042488044812f008c51e8d8b043e0c6437c841109f627fa022c5010a69008e1388045003e28f418c86f91b1610445388295046e171c08180230b31010651e8d8b01021e2413887d9012e1874314402394e209c418c8295147a1be40818d8b16f602043c48215194a0c2c09380410046147c4e280e10ef61efc06a833b05b10356538827106320a5451e86f902061e246c582150616010465281270046147c0708779138a12343208b7b0de20a041648beb01aa0e6c45c86e911510e6e24686f1085a228c1cd8c7b1966249a216c48d067231ec6f18cb31e01035616488f6804729c41388319052a1e2451e8d8b042a0c2c06a82370c5e008c02b8b7b050201ac16482d517d623dc49285fd0bc2177c0c5838900aa026445542d9812e0b62035c08112650116538827106320a5451e86f90206362c5bd80810f121244022842d0c820854652830b024e1404070877b0eca01ac16a8b6b130d10b6022849102061044399876700d60b54499423794e209c418c8295147a1be408185131b16104402b8b7b01021e244c7823709220114216806b05aa26044aa858d0ab20c1c60d868d0c6e13e45f08861102d18de52185348ab314045b5442d947a0c6437c8d8b08221e2413887610ece1ddc3998215194a0c2c19f850101c108de538827106320a5451e86f90206362c2088b7b01021f6411b82d500b2260450f8908846f09c43ec8a3d1b16263c30a8a7106320a5437c81030822007c3c482371a3a0854652830b008217042df872f0e621df43b387a10df630640354237947a0c6437c81031b1610443c482710b1a10b4399874f0efa1d9c3d0823703ee147c31b40239262007e040878914e228f418c82711b161be45df8b1308221564246864309f2149400f8b7b052a015c39587330e9e1d9c3d0823705aa2f8434a896314a631ec527401f8c861e2451e83190d362efc58986f91b161044292874f0f421c54280878d04e21f6400f80228c8715642468a3d06321be46c58411162629c414087630c8606fc1698cf30a56162c29a46438ec61e5c51e8d8b0c860c6437c8b13177e1e243ce476385ee0a043788a3d01021a6c411896e8ab328f404088430d36255432787990eee1f3c2ac83190df2362c3c48a7104e2007c3f487630529210e2ac8a3d0d36362c3218b1306322efc37c87890f2e007c3cec7e901f219f438a815f17e61e723f4ca3d1b16190c18c86f908222c4c5df878904e21ccc3a784dd0efa1e343d087d9030e1c54025815f1e1918de51e87cf06321be46c5878904e2124402f87d901c2049c31b4797947a0c6437c8d8b08222c4c5df878914e209c45bd829505aa040c399874f0efa1d9c3d082370ec7124402f87d90c6e1bee19e833f04822bd231bc6291cbe18dc1204559947a0c64040869b0df2362c2088b13177e1e24538827109f2306429285590e661d3c3a587670f42007c27d8b7b052a0b5411b44fb947a0c6437c85251b1610443c4827109f61bea05dc0bb0c511c5618c8271060e19f411f80ba8df713743ec46958a2621842ac459990ea347227dc501188a057c33e44dd843e166401142d18c0e2cd2040c08109f613742708a71147a24c46c586430c5e24b416882c3177203ca168c28113c205d42f080bf8c0202fa040c4fb09ba0204279892c8103137427d871b09c229c418c82710b6a1f6404088c7105a0b441628c0f11ed020638d84e10502181c0408d3f0916093c49382910902015c68f892889e7138441244dd9256137451e8d8b0c5e13cc2fc8c4f09ba13cc18c84fb14e22dec34a85f9058628ec59089268d2b0c6451e89fd039113ce51e831913fa24a451e8d8b0dd2263a26eca3d063213cc2e38efd1cfa25dc4fe84dc8c6f00bc07044f3947a0c6437886f91b16104431784fb091a29c4138863712e625dc589803f0c0213cc2f0895b02ea0a540818b670a6918de31b84fb0de20c6417b8a3d13fa0a0434a896d0e3e18042798e330dd2345234ac319147a27f427d8bbf0de200fc30084f310861ba452b895e8c6f28f418c89fd10fe25a227dc067125213ec492450f82ea2ea227dca3d0632306226cc6df094e0b0c5d944a380ae18dc14a40238b96008a24fc525148111866cc8c7918950f6e2898b4e877f128c24f836e877702e46c043838e0e34ac03e8a44869716ec136c27d0e81098631f895c84b7) (ReplayFast.packedGroup 6 0x7be38586eb1b6d048e24680bf125614a423d855f02460bdc0f787870e1e1c2c1238a8d0a06141421880dd0606267c3a083610b821ca20f7c1ef125614a440188930df223c4189836c824724ac2af847b03de0a9c29485271006224c37c83130246237c1b6c2df08fd048e495852911261bd424686f9044220c4401855f08f610140f787c506da2f44172885b12460dcc2ca812317fd149e3c3870f0a4e1c2a093c55f0f0e1c3c1238a430a0a049c5524527848e140c282812708622a92101c52704051016495848d07ab019c67243758442141407b8503080a1c3c3858247024e10c44dd41f380ca000a0f8c995114107be495848d00ce24a40cfc55f1142157c4ca408f8b6a0c7c47b88c704de0b140c087d9011d05f651e80d38dd63b5a063ca070ff502fe033892880b71b9c49a403d926a1b9c49a83750dca0f54491890d0e2e028c49480bf0dc624bc02d892d163e00f43d780d30bba031a069ca7909aa034c49340fb8c4618941f383e907ca07c40f981ef02fa1d0440180fb0e5614842e240fb98f603ea0bec27f06021ca407dc7130ade267a02dc6e3125e028c640892907aa22ac49889230b8e18c42db80fb0f5e24945648b11107a016c03188550cee274c1f483e503e607bc4da40fb8e2e1b8c49785b70b8e028c1ea88ab064a13844938a79090215ac42b40bf92520f5445580a31262248c48688df04e21b8c49780fb017e171c31885b70a722494192854b09c2249c252848106d61a2205fc92f014624344948931125a05f43d780bf16f2249c2b58c36817f02fc496417d8e2e2dd42a584e10e0e175c25240fb921a237c1ea88ab01460c4c5c8817d125a03ec492819f16e903ee496890d11be09c438b847b01f62b3c3d345cb8e5231ec38940fb940603ec43488c682fb237c1ea88ab014624c449185c70c6216dc0be853988f614e20bec3d5124a05f427084a7022e35cc40d43d58e2e13bc58080a313c60fd43738a1686eb24d42e5837511be13ac548860b01461b9c1ea45cb8e2e13ac36e82c31522182c05186e70dc62434063c6af125e24c447b88c704ee031a2e4c33914a1168e660845c8b0f111c15e8143828629ea292ca4f125107fe2b7871280ff0dac2eb807f03fe24a2232c4cf13260b7c5008525071203c20dbc66f151d05b60b681b68703375436440ef8c66216444c80ee80bf017c4db42298d9227342ea4139802e0b9c60589b8826304c409c80d0819f005c1708465005a369c1c0822903620264067422983d208a40f54465871611941ef413797be2c8c2c3813701a1158616f871b0a560fd46ad41bd830209bc162828f142629c4326808e81931584696407580ea065c44e81bd003603246c6424b8e361d1407141bd832e180417481e903da092c1358b09037906b63ab878f035912d625a843485970b2c4df4203840631dc316409f813e2bfa2ccc66715fd04d66e5813502660aea2b2c55b0a222f922b0cb311312053a2acc447086907fe61a87ed106e3674433407380760d1c5e6855900e6045c0ff83108ab30ee42d8453185be066469b452b89c21c6c53c4525814e339a15ac00f056a373a28dcba7029d0fee20f8d2107f50d6627482eb0ed5031e06383588a1718c44964501955a13940518849156113ee2c28ba0894701ec2a88705094513de0158bbc89bb062462e44a385ce384a248c00f094d121614d84aa890701ec27b4433872210ca1b7c07b05ba13441b744578bfa0b6c6f0433183622a62155c07d16e600b2154c7531a2508fe19885e4845f17ec446419d845e00340ce421389ce12b20e1c1c30cf6115c38541c3962e1aac11f8a09025e1d5c3c7899f0cf6221c6ae82131132226c59c873910de2ba4364869f055205940e181ac84271bdc37a81050426100c395423f8b7a19ec6808239047e0aac406445f8cf6222443782390d3d10ce33085e68827041429a437f8c8218fc57342ab95a221aa148c50b0a0e311428d874a850f146446f826f09022c5457d828719f220442da867b147a1f0c148414d906a0532143c481149e1f643ad8343102220cc57d814c810b239424088e680d706940df828700d60aac4ac893911ca22c428f856f04de0194008876d092e02142098802855715ac155893b06fe22ca10bc21701cd0b1e0d280110596201c3c98b39039e07445d6821713a902f6165886d1132333437c89a7058e03f403180bc885b207c44c85050a062d5c3db421f86ee27742e7821f03090efe498867b050e249c49488c7124615ac0d283a90c350e6e5b3892686ff0ea40d2808d05962bbc41088190d7e2b0a0eec8b70ad607744b643559256158c49343199b6e1c32044cdd10112374a16cc2d909490c1e6e884df01b10b361d48dc105990bb66e8886085b325ac1ca413f93ce13fc352813e85a724b46a8892e858f1be44e087cc829b091c5b8814c852b06641df85e482df1c6c3b888f517521bac0b742918a322ec437c85030a0a088420280f71a3909461aa87dd0fe60df431c83ec846f228c6d786f4842b019c43b418b8a622fe20b5c27b099e1722075c0b909560e443fc82a281c30b6c43d40d580f6363c0c98e00817731940b5891280172c2421984ff0f2a05b40db82b51cf6094418886ed0216002a04bc381094901ae2b8856d12b1012e22f8594808b00b46e88a628083177c2f083910316)) (q (ReplayFast.packedGroup 6 0x249402c892b1de61c8436a892308b6295c49384cf0916180401f88c7121a01d447b826f00e2129428984f080e31bc4779845500e101d651c848b099e303c03f896680b31bc402e807500b23bcc056808f124502b62708043049627ba047c05900ba138403a86f11de6010c079890d0dda1bac4978931125201841de84bb07ad018659c80ef190d016603a805d09c213cc38d8d3f11ba24b460788c712460604008805900c224bc1698683107a277c3898a85141e156c50d892680c3138438d86dd058606042da86e90dd624a4486808104e220b43c8884b0f4e073c480883b0f821d040d08c471cbd0166270871b0dba0b0c69f88c709e624b40c0828100c201643418727125e1bac46b40618e3634fc46e8923118e138460780110dba0b0c279892d030216d434d898f0c9a1bac4868081067a0cfc3c8884b03a6240407340598e3634fc46e8923118e138460780110dba0b0c279892d030216d41538b45107a211442389df10aa1dcc39f87b1150a24045e985ef1076074c4168061124e0e741d18aa5121a19c409581210dd624a405a892f00b227446ae872507ca083c573407580ba138447b8075118e0b14047869b09e624b40de831f0399023e47b807504de017427080f3121a1bb4038c9290dd601c203ac8f704de017427082810de2335c4988ef31b220104127892f0c6601c44948d1f0dda015c36b4071925e320c4988c870ad6249c032c5bd0ab615bc2b680ef09822ce43ad839d0bee121c24489a280831804038804080bb2494027c48d017e01740328899100e24b4071804f08f6147c3788b250c55019628f804f15e20176047806501c6123402780750246019c494805d12620acc1df81b8811f038c246804f0246023c49882b300ce21e2047c04f1262123403389290a3e019416f80e3009e01d46ad81991b42048c641839b09aa1b7c2ec870d0e16081c19c855b125e13fc26086eb0405017624680671252147c23d806501c6013c03a8281118e22ac49188f7190624c400882c70179013e246812300ce24a402788250bf2135410a867502de30f42b58c26809f02b409180650e360fd45c4848d00ba1354047856105be05b44f3813f009d023e091806509aa023a068c02b175d017605680e300ca048c38d8a7900ba11ac01d811d03ba21040f180d10dd630844968adf12450346091848d00ca019c494871b14f20174056846b0076047406881dd1082078c6a68a3d1126201c36e82c307ea2e24071890d0d5e248c3fa847b1206229c461834b073e27520f1c98f0dd61abc50882230d1e07743ab848d00ce24a428f847b125a23dc2da827883bb123403389290a3e22646a68c191dae0884375890d0d5e24b4111831d1422192c34789ba80bb02b403281230e3629e424680671252147c23d83f51712038c02e81510afe27e20a8c03b0afa0452056c03500720194091871b07ea038c05684d514f207c42ad8dbf13ca130a056c0350072048c032871b07ea2e2424680d105be2484056804e81a3048c032808f81c61c6c24680671252147c1fa892d12460ddc70e88031552096a02ec08f0dd61abc02e408f931e248c565892c80d7054404e80d080cb01ac58689290a3e023c03280e303c624a428f81dd1dad01ae58689290a3e11ec104806b02461c6c69f869b011e0194071858b11d6238445288c106ee004424a8809100e1fb444c8c351dae353460c840b0c9a0f343fe872b063a1c8a0eecb510e45023e035806501c61bc424681230d4a1c6c0ee406b891a048c104871b00d6048c104871b0d36237c03280e3091a13bc32b8067125a24a42da847b0a3e023c37c892311320ddc145420991be019407186f1091a048c10481dd85660772104c48d1262019c07186f1091a24a411b851f03c72264403842680d70f0426a8361017d01960918b0d1252147c03584d5104a24c40328c3d0ab624bc6df839d078d019603280e300d6048c26a88250566078c1278601161a24a428f87710dd6178448688f1170a1abc0ba876f147a28b446d41e380d6048c26a882500ca2c34494851f142e1bac643856f0ada078c44c8c190dea3b04750822106423b341a0875304120dfc4c24209938226ea0f1c12301c601ac26a86f1091a2c344948065104a0acc50b86eb1902321c2ad8dbf073a2ce41e4859f1176250c16388d480d7019458689290a3e11ec071812304122094277806b0ad6196c4088a3d0f8630641ba86f480d708242fc81230e361b6c161882509de12340718065161a24a40f188e511fa24e446688b104de069403587850a1e304a0f1c12315160d82032c1e300ca17e4104cb0d102901960f186010bf22c3449480e30246123437882b30802237c032834e83c72c34494820911be048c0f184d500861d64079890d00cb1bac4558065126224bc3198a888413048c3ac82a7161a24a410488690e360e6c4984209961a100446f89290a3e11ec10488ab124e15ac57185271005082624686f105ee0d3a071c48d017e1bc409184eb0606209424682091262147c07188f116aa0c16375892e81c7048c378848d060617fc275882501c6082428f88d911be11ec3eb82c31132201c3d5836d04de22ac59f806506090db609184eb0606209424680e3123a23da1b0c8df1156147c4938b2711ed077603381dd19fd0c0e09186f111ba3bca104ca5f0411) (ReplayFast.packedGroup 6 0x16c03085dc80b7002c48682a700b601860578cf280b70a9c064851311561a6c005890d067609dc4958923118e069416580110e1a1ee43dd868f0d1a1cec41c81cf03a2136c10b4053899e28e42458a1505d2014430083fb1705014626784a71a5a0304064400b8016249c37586ed125215ac61e40278dd61b9c737400b801624b402886eb0016009c0518935131e30844e5892e80a3009c01ac0a30411009e02d888f0017009c03389290dd6002c47b8051006a00f426a804f104a25445d288cb12a62e340308b3c80a3009c12e8208806b1b9c49a8027009e1bac0924027804e1b9c1ac803f1269009e2678027071212a443886eb001635cc42f8c81006a29bc21a4035804e0e242678871095235cc3a280e70dda1b9c668800d0dd600d41a6805113b21dd409e805280a300d401b86ed0e8a21c442f86e709521bac00583ef0266050402880538aae13dc0d782050bca0a6c18840519ba2106c36980f0804f002c0298745004e066c0578051015600dc0a083b9092501462678b80804f014c3a284cf0016009c5c1814f0a3602aa013c053004e063c5ec81fb0dda1d1402884cf001636440dd8459007200d418883b9046213042f085850bf2030a013c0270dda24a437389350016133c37588f7005a28041c881af0bbe17e46408931011e09bc5af870b00ca25d201fc03f11bd009e02986ed12521b9c49a800b0e8a133c0138871029e146c055807905da1bac01f808f9b6e21ca029c051099e1bac00580531cf602940f884a9094e023c01385470236153427d8039040a0d44188408f80a639ec047802d01d2014c73d86ed099e1b9c49a8be7010b016446f4053899e276426284470e8a0ee2028c4cf010a014402981f1101d021604286ed127a22b409e89d883df249428a892a835f108c210410b89021f6c25c40238046237a047c4cf035d002e376800b00b50216085810f1661002e0f7800b1252083c17b86eb010a023c610898f12e6272c4ba408592520d544c782a7010a224c3858215193507be375800b03de08de494848f125507be005820f046e07bc49542378bf21a4a0f7c9290abe07bc22b823683df083c12384cf0bf22a5c494855f007e07ba123c20f0bf2169c12382df019a339c15a829f0652217a123c9290abe08de01181ee842b146449384810a4d02165d8892a8017016400588df041e138416f80851ba2105c6ff807d140102160158530801724b410784e10016335c777400b8b8e1bac1078929184201644c7800b0a5623744768db711c2272c472808516b5002e10786eb00b2171c27086f11b8e085454b88b70c1e1a5c18389a5064e00ec1a3800a842b320467c420f8dce082602e8934840f0fa41f289b484070b743fc8bf716d907c6266889e83c71af42e6880483c301ec73f41dd84862a9207ec34114fd012e11087c90ff621741918021020203f4328849d06ee012a0e9c52d0c7e22120e6c6cf066a22220dec6cd05862abc72e41b99112271c33d8a5307522a7c2fa85c10359004e3a98013079506ae27182dd0ed501be037800f05e9025e04b8490834309bc530419f825e082a0cac6870b7a246c5b78c290efe2c520c0c6250c4e170c201842f0e8d05be5238490829b34343a9864e82931b1c4418889147a271c665853f027f2a3409cc5b512361602095c4e7027228ba093c6c71112271c529867b14aa1c3454f85f50ae6170412181ac81af180c06b41238b821cb2090c6cb110227ac3ea89ba823b00a4265828881df1ce4038814c81d703ac25085e4816b148c05a40e79476133c5c184a90532178a071c83511322dc42c986f50df231542058de8817f0e441dd40b5903e226443240198bf60e3c26f846f00ee0f7c0ca801880ef137c6e88cd880eb01dc4eb4071911620e4457403f80b201c4011803f124e01d446c80be80eb013c492802309ca00fc4938059016a01d447b40bf8502013c49280b50de20d9449582ef0dfa02f6375892f163201fa05ac04f124a1bc4272892b05022344679890d0dd624bc04680b5147a270a05ac7451dad0236376843a807f013c49286f100b2008c1b284e51256158c01f808d05ca22ac153890d0ac62a4c123870f154a1bb4494843b0902136c0938830811b016402789250046139449586f106ca0b0c47b8075009e249446c88ab11ee158c54982470e162f243a987ef125a023451e8bd10f462422046c08d0f6a20446bd85ed17b900fe378828105ee33cc46888a08047013c49280590502248c01184cf06aa249c1d4803f121a33cc0408811097a228438780830b9100fe01f807f8dda24a201fc059009e249401184cf124e0d5427488ab124624ac1408cbb0aba0a1c52c8cb31022052404082471549008e0118059007e243403f89290dd60164056c92b011f157c61e407f8046016401f81e080eb016401f890d0dd6231c0d282c500b224bc61e8b6f0ab60d5442984c30f7a1a9a011c92300e2013c492805912560a0437886071b122344455824f11ee09bc03a85130a5a14bc0648355124e0ea40118bbb16661e9c0d5834309b20c7c54989ba80eb016403a89290de22344027892511ee09bc02c892b124601c43038d8911560a04127807f06aa249c45083a900462eec3758b33112620c40d5892f06861be4112845080ff1bb437e407580b21bc4468819f125501c649886f1009e)))) (q (q (ReplayFast.packedGroup 6 0x12040a5838f17863bca0abc46707be180c0a7c92d126226ac5434007810a023446f82d5115613b45f58931073a244c493800702d2055c1af814e82d312c452a4157800e0e3c496836b0b6a237c6a982831849001e0428beb011a237c16a88ab073a244c49383ab09da005c49889250d8e11e44418889143221bc00385b50bd21704496860306be0f741b5844f092a201434e821b0822017a003c931010a023446f82d51156001c1ce89130295001e042808d11be0b54455839d12261b1c4418a19107e249c492847907560ef413a827305060a140038497100a1f84206837d14b635e4506414f94163bca0a5c927124a11e461240b38ac602ca048c3a90121051e31981c282570354095414589f216220a1c4f90aad050627c86ee801313e4004413d89f20ff209bc4f907ed03b627c80ec8267150c49441318a8e24a2092c5451251047e2bb892882371504494410d8a7624a2084c3f3125103d63788b2a81e30b240d040e78a3e2fa2067c4e7019d036e01487108197105423b404589be0112064c5fd023d030e207825081830b7423040b989ce2252057c60904c902ae2a98316809301240304081810a2fac46f82d51156023405189270366005c16182b9067209340f580810a4901be6f1814300dd02360558c590156237c49586c711060b543788001121a023407740ab91be1b1c44489c71106286416a88ab010a0b0c2ad835518ce028449284c9073a0294055893515ca0a3424b82bd0d7a2dda055c55b11be0d5404282d511560284264839d0d8e22244e38a0f18a10296492892b03de14a45fe8928813b144449440938d8e0ea44408aa919d2024c346868f180101363048265002e02944958157124e04dc1aa86c71102222c5548839009a113c23485970076051c04e8b0f02620512026c0170c1201341ee8037073a2d4c67840a58c12099400b806b08de213c38c803b0892111c3588c4d0d6a16a432a8672814733f468881b300dd023e2248da90d320964160406f81420b8415e403d954200f2005c00b00dd02160058e668103002c065406d80160422033c00b05e101960058ca880c7002c38e4061801624ca02ec00b09e9016e005861280a7002c306405180161842027c4ab145e0e52017c02f1c2d013630488ee8087002c6f9893280830dac6ba403d80da015201ac495092e018c45e402f97ea107c0f08d8f0f5234d46ed402381720e0a00ec14b1835002e01188f7001624345ab804d008200740118035007a00bc13d872100a5007600e803d001624346798041006a00f43058590808300d40604023804601842468067125229f401a8930804700bc171802300a22492011c023007a019c01a8be519fd008e0178023178600d4047403f9812019201ac0a3126a007401f4023803a24d46fb8022805f00f4020801d806a0bac01780a310b624d400e805c805f00d4175802f01ea030428080aa805f030400ec035007a0f4c274801d014a00ba01ac04305d200d402780510181013e01a8043014614341044035806a013a026c03d06a9010e01a805b009a010c027c03d105501360408935009e00d401e800b19022494390804d099e29e4111404d807a0204390800b006a021416f8237021a05a40264081806a028c64086e50101016e03080af1252016c02780db126902be01a803d0016019c372836505be247a02dc05b124a139454b8605011d016e27c805a806b02bc01a80af01830f5403040af818202bc01e82df0dc60d92060c6e900b502be37180c1015e002c2678a3914f20ba402186b8815f00f439080af0182014402140c1926a00f41aa828100c21ba44948519124e248c65d881301c502be005803d05d20b7c02186a2815701ec27482eb0b4200f41e9800b07b220bc1508ddb0959029655584a30b05023e6718060810b002c01e86a2810301845af892880cb0a4428b850680b7002c03088cf1251014601e816a8087028c49a805d008617e4005890d147600f40288cf28087028c49a804f124a028c00e803d00862f14140893500b620cc4e1892f0dd224a4496892b05fa002c48685190abe231c49188ab0e1e1f1c0a580e3183621041cf405b8016243449a803d107e28f402d892d124616d44958b0314860d6a02dc93500b61ba44948a3100c300f4495405b931e30844de8e4080a30b7c02d88f6808700f4020c00b088500f601e804f124a002c48684e100821c6c36c86dd0586010c29588f700a222442ad804d0c8901662b589268087021401e404180c20194047803d00162434270805900862e1435788f71b22093c4938a2d0102235c51e86f10082092202cc06100ca0164047c4e1007a1bc4556889d064a22da032c03d0de213840308065113a3bca032c05900c2138400580430d5e14943748ea080c324c4032806112510196498808f09c2002c48683b701e6237c4c98a970cba23dc5cc892e80c30194047800b09f22d9c49386b9007a008c15984e1007a1bc40058993140200ac20a80610ddd0196032808f911e00f202cc03d0de201646e3406589c200f42d2808480c313544c98a0103321a5c16f8a970bb6044c232829503fa05cc2d581b51a21014638d8a3905a213cc533800b121a00f426a82a704ee0cec5168051147a144c2a488f1015e114c1ce800b121a09dc49688ab118e16d40d286b30595016e153800b121a) (q (ReplayFast.packedGroup 6 0xc4c02b86af0dc62e14042858f063102263f586e70d5e008c0048bc309c6152c59484a70dce00245c2808500ae01e4535842915fd008e2a5802309be1fac38c805388de1a2c2d98111094d008e3f586e700461c642a580091806132c029865f0e0e045c34585b108d617aa029c4cb0a96129438c82d906c61072011c6af01122f0a004c0090ff2154c03080231c2e0154058832b121a249c491805312560d545468ab70125014e431802280531b8c056402397861b8c0568009065e0cb402280090ff2154c029832b00c200a401187191786036c26586cb11022aa4044892d124622ac4868927067a12044f5808a80db09fc18089cf07d20f9c4d0402380c200a401186cf1112271c036408b8e862f041a583a1011501b637183d6804700243fc855300460cbc26586e3094a1a5c20c815500d90226527892680471b8c004832b123d002637180090046341403340238046019e0568bc2804701f40048023015600b4266854b012e063437380670d2e269401d81b51de9019e04f83e080470c542a5800909be03642cc801d81122f0a004c009024a152c00e898d0dce233c495401d805200242a580610aa21b3c10681250a261b9c495888b107228c42af8c89124622ac4868c57003900263718bc3015a0024033898d0046300c265807d0d2e12940aa803f00db3bac2d5403f8832032a004cbc30dce019c0308029014e263402e84a700fa01b41b5803f19a20e44007813d0012159461e403f925e24b449186cb110620fc43e863d0c76249c4958355007e2432053c0671786008c044c92f124e2884498406780ce1b9c3578bc30446293c61340679c2e022460184cb013e129403386e7083a0d8c1ca841913522a6c21a406789961294601807d013e33445008a45133a0e440cc8067053a032c0ed89a9025a12d2044c6e717861abc5188c9b0445015603d80ce80a71fe41958669072208fc25540238e322bfc011866714d6199403e8089054608cc0ce402980c202fc16b81450aa6014c0c782c30dce03ac5e18029014e0ce402a40a785760564054803b1afa05bc00784a1097e0fc202aca31125500a601484dd09560e1405386c300aa04ec07640eb8586063c030805303420ce415d808317860d540758926817f05142a9807b00c2063c3368175017e12ac1b5892d1c523142075c9ad17d9033e1c5821280a7218c067806105ae014c0ba819716763142029c145005200ac161818f00c20b5c0228193019e014c33480eb1401014e00d8053033607a40d9826a8327033c030818f0586263414e86e302ea24bc16b819716750516030818f05861fe44c6829f053a01f4016819305ad033e2a582c30e32033c3fc829f0e0e01f453540cf8a9631b43718bc30e32063c1618029005611b433280db008a1c1c26580cf034a00e40a241a58e3200e40d2869904ae37120d2c6b10d6e077c028419b8036014c0f6418f8086063c3d488630586066c35141a186aa1c3a0cdc32b105d063e6ea8060806f00dc2ac417383ca079c304801a812b268c3ab82b70ed202520adc0310ae9055e2e785d50b7608740c24141940201e417640ef8abe14640774135821a0862096c00f13260da40fc8a00818b33f400c84cb10c21a5c66884c11b960ee423585aa80e7047c2be8d110afe00642658861094a334454a812d1db206d40a08397032201ca01cc46b00721c6438386e70ff20cb472c80c501a209a4028843d02b61ada062c46b00720b6c15c82bb026a10fc21e81d7018904d616d846b03b207540ab80c598ba16bc2d480c50269058e0d987190ff20b6c2368e090571043e38c87070996300c2528117021e2a54022846f07a228da087cc03022e132c38c84c51226043c0b14145854204d42d78dc3028905ae16e890a82d309b4503415b8d5a1114212415788d6112c358414386ce0fe2087c0db0ff1002e0058398807b2fd41c484d117ea350c20f81431736043c0c8803c825b0bcc5858c66819b0b7406680c081c7157c07140cf872212145ea40b987560d5a051c9310a1624ba01fc5b709021b1c4418881184a1f0c554834b04fe31c44fb8207007d02061d787e30fce1ca40d3873480ef16f434289fa8033006405c81b68033006403b8663045d01ae05089990b0e3192026c69f08161a8200bc4d31a22372401d40139b3209540bb400791be02340428beb05aa22ac040808d010a2fac46f82d51156001c03582c3095e004c4918609002e1e7c276846f07be350422483b1170e013435a836b126a028c0968157019e37445974157924a2e5c368412d825a24944d68cee8237054c08d85aa825b13b4067810d165d028e2b586c711060196000807f1219004e046808517d6237c16a88ab000e01ac032869b0b161b1c44488810fda271c55480a30d7a246c1228013024f15cc47f8b9281472b6457c83a5025a310c009406b873a244c3cf815b124d001e46f82d5115602140468007124601ac1ce83a91226249a035c8df05aa22ac5f58085011a01ac040c0a3124d01ae46f808d010a264403282d5000e248c040823512621b1c4448881138e2aa40358add15f204b40dc4081926222ac0a78127124d01ae35e8b64800f237c16a88ab17d6021404682c3000e02040358927029f344467e406b89da005c035803b02ae0dac0b4814f071e2494575875f100905a625786bd0d82) (ReplayFast.packedGroup 6 0x41a004c4cb094a0e446688861018a15f40048a95026e194c348862d04023b62026c04d125d03664408c3d110628f43e789af1112271c47b892f1c8609bc07882af044a21d423180d915cd01362de891b0099017e02f806081bf018403f805e81b72ba44af405f8d92237c02f806c81b331bc0d48a6481a3019c03040bd8dd620aa033c8df00da019c05e892a809b30a458a804d15d101ce032806080130024039403d801200f2067c0091bb5031e0048b96817f002476340bb8012376205cc0091dd902be004823c815b002417c40ab801238da053c00912f1028e0048e7480c70024031409f8012251a04ac00912c9022e004833680cb002404580651306025460f8c2112fa263c364870b110a220c27e853c812b0024032898311d61b2444180010dd62462045c00900ca260c36488eb1106000403f891880cb019446f8009126a022c3648883147a2f44495408b92561b244418a3d0b6a20fc0448889138e04e40008569162a1c8c497406580da005c36488830116019446f408b8d92220c2c5848d0106237c48681830609022632686f7043a1742041c6c91112271c4418081063a127a040ca3d0a7e16d448d87e50b02306c14b40798c8e148c44240678d96017e44180011219012e37980de806b04142e887ff043a14d2018c47b0069005e00b802980123bca011c031047200a200bc06100ce0234492800900ce012c00b89831c5625cc64986cb123205f4441401780ce1b2c4418a71147a2864025806d0b1a005c011805e802f1b2c44186bf0d82005a011c6bd0b7616e40c580228097002447988e91b2a1b2c00488f30a52222c41c8c89110628f437c8889138e2864475864d0c7201c434d8d770b021d4c665804a80cf019c0304017907e286451e86c50fb216343e7801680cf019c4a788e30012255c2c586c7110600040c18b9f122101de1908a751481019e49688df000e019c036405f8d9a220c362805e80db002449a40678d8e220c36285b500bf1b1c4418a3d0b1a20fc48a847115ce31bc6128275117a266c6a940038d8e000c4414059823e130a028c01302da366201cc2770b6a292c6128c3b08fa025201aca3302461f62011c05f03c60a4a004c6e300ce01843718008802f09d445e83e30ba5002600b80350dce2f0c004892508f6012449785bd00722f0c004892508f61b9c48683330046231c2fd8923078a249c02886cd05ae014e26b805280a31a0c441888910ea271c13e827f0d0e283c1d3833f03fd008e199865f004500d60248017001230845e186e7124a243423d80350073001c4fa89f2806b0a0449786830012249423d892d18421c6403b8927006a1b34161803908de134c34b80530226054402c82d6807324b436682c3125e00244928c210e32248c1bb83ff0a3a1c0438187f9109600e402881bd02c611d201ac68308f6220c444888100da20fc50c87550fb2271c1a5855b0f6609fc5078cfd073a22ac26080fb09a618f4491803513ba0e8c2908179030901de341856b01ca0eb41d5806d0d9a0b0c0e08083021609f413f85ca80db220c44087550fb20d2c389833d067e01b2035c0af029d01662d981590dfe3822029c17705ba01aa028c05101a1008e335854e802f0184371802300a6016437384d3002e1c7c5f58c810af61b2438580771111005e02c80530fd6008c26980171262020416b8c8100f1020610180c10cd20e346b540798d921c2c444892f00ef156c4e38b4680b31fac02980170046002407086e3000e0ef44988c81095e162c50486c90e1624bc09788890ab616f44e38cfd0be2246c1058007095e32044988925125e237c455847b0b7a1b245048f030396222438581c7025e281413a89c706a60202029c023002e1fac37380530dc60184003800901c2249c6408931124a24bc48688c70d8e11e42de8cb314aa22246128a050ae6271c13f80b880a7018437180090dce2494640892f1262249c48684790d96220c44488810eaa271c30c8a211a0231ec3f985bd039615e41808aec809b04bc0ee403f823e1302014c04d0051005e371800900461b9c0298061002e24b41de858b124a320449789310146001c46f890d0b6e2c6c3a886c90e162bcc0bd842b1102101c1b880c708b9005e4968925190224bc49880a3121a0ef42c582231a02343419c833f02ee00fc16182d705760564054801680a71b9c0308009190230844938ea102962434502833f04fa09fc19e8800807f1d445798a7306f20aa2011c6e3004500a62d186a0804724bc01186e71262018449184af0cf2162c0048925121a1b1c441888910de271c31a8d010e16088c5cc8d0d067204bc01480f3118e237c12f817705ae22ac01f80771a3500fe23d856d1836148445a4029825e12bc0df85bd1202397468d81ad08f609f443a402380c21b1c44489c707ad00265e1800900510076083895a8013002400e803f00a6300c2a58023134a043c03c8a6a80a700fc00480530996152c05d84a480a7152c01f84cb003a002434b8c030e321b8c6e58bc70b5900fe3718bc300b230f2011c7190a96137c029401d8012007401180a1099600fa011c01d1806002426586971b96152c252802304220f3c260403f8422130a011c009003a300c26586971b96152c252803f042216aa00ec6e30039002603087eb0046152c044862100f229ac57f86e70012))) (q (q (ReplayFast.packedGroup 6 0x3040098177001a39645c78cb880ef01b40008457001100be017800080e71b1c4408aa900062524083893680df000403d8d6108e5018e08288830eaa018a033c51f00e501962ad86a880c719e458b8d0105f6060202fc001117e016c066404b800201ec273889e8093000c4a9402b80020b74336898d00f606440678ce709560e2404c40239c36000200cc00100f619b44c6822d1c01005e3668883147a02aa008c06d002200ac48689310cfe1b22008c00100221abc011890d11ee09dc4d988c7153a390a008c02b002e004400c4031898e29ea00cc90d125e031c07240118002008c22b80170d3600ac497868316be004400c892a802f1a6c01580230b8e185400b890d124a031c23d8a41110a1b2418d831d11061ce468e80b505fa01e452580dd05fe00c43ab40178002008c54e86530d362a3c008c00100561b2417e8889138e1fb439d87390046243402f88c7124601e4525836f006622ac3d28011002e03b4642892b073a17b42658baa805700ac3c08037925e051c498402b8f021b2444489c711061d5451e8a19006e162c0158049125e30f465986830b7a2ba46148573124a15e41218735055e185c3fb826107d6188a024c6c91112271c61e892f0b7a2ba4614891b033d00fe5518000806f1e04015890d125624bc492852901c900ae000802b021a31b40118135006e1a6c01f8457153a1abc1118c29184e1024482804b117100fe36588890fda162c4868a4b124e231c4558923196602541d482ac805700ac6d98683039100ae3c080230d9200ac4418889147a1d544e38c3d125e1a0c2de8a0f15d230a448d892b124604bc12181d307461cd401987530fee1e8457683eb02ca188c320837f199607d200bc007002d00de265811f007e043466884a7098200dc1dc402b80020e3c4f481f100560f6c155402380da24b401185b50d92220c444883f147a271c0448049121a249c04a8139109a2492024c0010d9222042da8889138e246c6bb8883107e28f4044888b0ee61f943c48023121a020c05480490c72249c04a899f02721e6c18e8a410a26040c07c80ff125631b445580b7010e018c36084b303ee0c2c0b28a8280c72aa43c485b50fb20d2c0b38801061217bc38484b680971b3c4d88226804701b449680230b161b2444187e5121a020c04880498d92220c41f85b5147a022444088850dee30c418e841306e22b9c21b8168804701b401186c9125a220c51e8e270c9a22244e3890d015224aa01fc4cb021a129c01f84a4804701b44868023010624b2011c0230996043425384a5121a00fc3648883107e132c08684a506d61e044c78c21089a173c220403f823e1a5c01f8e4f013a1e044f68109028500ae09983168047002403640178a32038a005c00100a219b2004c92d121a05244954007850200060308001010a01b446f8009126223dc0a3892f00ee1e02000c06d000e002c15388df00461b2446f80d100ce162c5048883000228f450c80170b8e249c492804b0c2e0312011c6c901a2002c03382a70b1619ec385855b19fa28244418a3d162622244e3886f0002249445587cf01920124011400b80da237c004806301e6002c00380650b8e019c2c589310056012c09a40638016001c0328067013e1b24441800100571b2444489c7054e017c3c0804c8017001c03280670012018c265869700de035c005811d140200ac065808c80df019c2658697000e01940048063013e0474500802b019601bc046c2110229019e030808d00cd036665a88f6801727a40f881191ae6365c00540d798ce156c0048cfe81a30024498406f98ce0bcc223806e80f30cfc14b407784de1b2403b8883110228f44d78b13196a0ac403c40ab97621bd428f894c80f3071c03c89ba80971b244418a3d129601e45898889138e1cec43787c314e2051c33d8a09038e1c2c097872b15ce1d3c3a587d1133e1ddc3f8878d196a117c0d38243015631142f881870d7e16fc147829307da012a062c67b0e1604bc4418a3d162622244e3886f0046032439589490c8e32cc22f8aa4804719ec385812f0fa203141a282431e16008a024c47b0091032658989c10f9e1caa062c12f0fa220a40ad8344815719ec504870b0ade0d1434081a3004630141e185f4813f137c06b40958ae60cfc38740938156025404f812701250026030800700110206040831d196102a651e8ccb027d02463c0898e80e714644a6406b92be24144a088d301221b32024c51f166d002603080df0012012402fc927018a248a024c0df01a201cc46f806d0d360064064400991be002406f806d0d360322004c0d10012132c34b8048807702a41a482ba8013237c035803b00be037c068807300da002417b86eb003f22ac463801f165a0a9c44489c70099002634d80b10012023e001892480130024375801f918e23dc0e6892e8013135c0a0801f05e6319c05080090dd6023c688859b0b3a098a035c03b01be0344036869b00d60326365888301d62492035c073009200242a4854d019100ee46f80d100e6037c01d806d00d6147c23d8b37115501ae00c8924807701cc068803b00be1b2417b8889138e231c0ca8304807700642fd846f00d61e7c1da803b01e201b436580d9124903c63298dfa81db0ab400881a3047617d2075ca1903e63052072c6c9110a2904444831d138e292c13040c58e7a) (ReplayFast.packedGroup 6 0x5c0218885002a1464265892a802f00b40064015910a1b24289888300821292009cdd10089002e008898e800301b40008013001d000600580150002002401d84e3002e01c46ea88850a2601bc25683910099005e00084e30076002c00a80190042375428986c9095a220c1b58a3d0dee0c4c03b8175045224b2005c00b0052005600e802500560e046ea80270c92231c00b8883143228f400d8cff002a249c30b857308f20364090401591f625245db8014804f006c49840138026005c1cd401d804a007400b8001001201c40258dd5004e18cc375806a804f005c00d88d5120e25841668942804b0074317801700360024034803100e6014c2f2805706d61b1c44188890dd628644e389db0dc2126200ec01b004e002200cc0190001005e004801b000200740128017006600bc6ea888500732e2c03f402f802e0074014cd7f00e9005e05880090036000400e802500fe00cc02486470c6600a46ea86c911061f0c0638a410442249423d80168053002400d8001003a01fc01980b100ea0c4c02486330dd61cdc4a840258052017a00ec025001e00740638acc804b0074007801b016236bc02440219baa221200bc0b115a60404012874b0fee1d9407380388017006c4474001801202f400580211baa0004007806700120bdc3658017124a2904441847b0442286424b84950202103c02c4021803600240108c4b06721bac750400b800200bc00d800900ea0c4c53b8ae5014e18cc3758252800300bc00d80690076012c000800b0c42375402d81310a2622143178064805f007400d8009017202bc29486eb01e9007600d8009005e002c013801c800f001c0ab4001807a000203bcb05000101d647c800080e72c74000407183560002034c483000101964ce800080c7001c0c24059800e1f3202ac9450001014e6c6800080a33a9c000404f800e37a2026cd350001011e03e8000807701ec0004039800e01a2018c197000100b616d800080430b74000401d800201ec01786211baa1aea00dc06d001e0074004801b00421a6c01680311baa1b2444489c7002600cc375806b187a15ac0b840338002135c03d8bf502820e440744031800200b4007801d0012006c010869b01620b740d5807300a20c3c625402d8002003c004801b0d36004c01e80bc80571b1c44489c700120a9c375800905ee0132010c3b300010076000801b163a002400e8dd5001e012c1de89250d92001c4418a3d1a9a3064110847b0a3e28643e1873900120bdc47b802d085a03f417e80210ade267c3e58322803b000448b816a803701b400d869b0026003a00dc001003600c46ea86c9110628f400e8009005631b2018c01d0d36003c00c8012805b001c110800905ee249447b87cd08f603f417e842d020203dc2b7849b0a12030c4cf402980020b746cc8c4b014200ec018401d8d3602c4007808f0052003c36388811552220c51e80091246034c00085130a32385c00e40298036003c0148dd501621b24077892a8057144c06940298d36004c0008009131a0c4c69a838700a9006e0368029001e000406a801a8053003c00d800105ce20bc1898ae50a3224aa00dc69b002702c404740118dd60022007c07f001100360008a771ade2afa004c00d124a00ac498806d0012249c3638a55110615cc2b88a3d029a2432004c0110012004c6ea400d802200240068dd48013000400882c30012010c0078029032e2d3421c80a3022e022c69c822b005a006c1c981e50d8e187c771402d80020044004804301c200a2007c0010022002402182c30052065c5a680e1087202b42aa807d0036003c198808a8013002401586b88013000401580090052065c5a680ad00ae17941b58033117e1b1c492880508f6395c72d8479017e00b466d40338d8e220c50c8925014a1272014c02b0051002600082a7016200bc24180d502560024049402d910628f46618633177e018c5aa402b80220b0c0158dd50d5e00b435180330046243449688f70b6a09dc0a540338002010c06a8dd4805b000400880431baa0b0c01684d7006617f40cb8749121e01d415289d70176054c032870e80670004008802d1baa010c036803309ae06fc167869b124a000c03b879f0c12026c02c403381aa0002016c4af00da00b401980111baa0b0c0114033924a0044167890d125a24ac47b86c70a521c3c441888100e2159c4d78038805b0044021802f1ba900ae008802b009e0b5c0298927003201b400886c7110232cc5548889138e1fb44418789147a286416b80790162162c153869b121a24944638a4b012a000c23c861700661d344cf87a10efa00b449183a9057e0dcc1e58b7d008e1cac0e2827f063617cc37b8241061500b600085fb08de13b448b8781121e30f4016855b023501e63638883196628f450c890d125a249429f8a4b012a1f943ae405380a60002027c04f00d901de49180070d8e22244e388830f1228f450c883f121a24b449285b513ba14dc29f884d120204e410f8c1b000a057c38781290619013e0008457009e1b1c4418889147a271c48680811259013e000845700021b1c4418011058624b41ae81c8808b000406a84df012e264c0d88189008a099c0b9402b80da01dc009800d124e1b1c49580b31249003600882d70056000400882d7131a19b406780a300f60b0c40e800d009d004e000801105ae)) (q (ReplayFast.packedGroup 3 0x103c027400580da0044002800105ae24b43668883107e28f4610898f00120bdc4428a7701121ffc0828058800b004400280090d8e220c51e80391dad0016007800b037e00446108005005a004c0068016800b30842468001008639b444288831112220441f8a3d138e1bdc082892d0ffe02242e8806302ba05843a080050b1600d424080da800b00047368883107e28f40218885184224ac296892d110a1bdc082848d0002022400385d1002a1d2c031805d0fbe00141de837a80270044610800f0016002401680550032004c363800d02fe222200ccc21001a209a00bc97f028e25f2007c00b00020044610800f125a) (ReplayFast.packedGroup 2 0x1840368003000e0014161800100460b5a001c003000f004401b4003800e1a6c004800300fd001e008892500120014003800100120bdc00f4007806217f401f84330cde011c02840038d92220c51e8a1900120bdc28f847b1832000c4428a5d0a66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441208 : (runProg 6 (evenMask 217) (s2441208,get4 s2441208 0) p2441208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h63 h64 h96 h115 h122 h125 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2441208 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,(R u6 Z1912 6),Z2688⟩,⟨⟨(R Z469 u66 66),Z3858,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1269,(R u57 Z2076 57),(R u63 Z2815 63)⟩,⟨⟨(R u6 Z650 6),Z4069,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1439,Z2283,(R u125 Z3193 125)⟩,⟨⟨Z860,Z4150,Z860,Z860⟩,Z1721,Z2419,Z3469⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3742,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R u70 Z1950 70),Z2713⟩,⟨⟨Z510,Z3881,Z510,Z510⟩,(R (R Z1319 u89 89) u122 122),Z2158,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4088,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1500,Z2336,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u51 Z902 51),Z1748,Z2472,Z3524⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3778,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R u71 Z1997 71),Z2762⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 Z1552 63),Z2359,Z3341⟩,⟨Z954,Z1803,(R u57 (R u51 Z2503 51) 57),Z3589⟩⟩,⟨⟨⟨Z433,Z3813,Z433,Z433⟩,(R (R Z1187 u8 8) u32 32),(R Z2035 u8 8),Z2791⟩,⟨⟨(R Z602 u5 5),Z4051,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1409,Z2261,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z800 1),Z4128,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1659 1),Z2387,Z3412⟩,⟨Z992,Z1852,(R (R Z2589 u113 113) u122 122),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1055 u69 69),(R u6 Z1920 6),Z2692⟩,⟨⟨Z480,Z3862,Z480,Z480⟩,Z1275,(R u57 Z2083 57),(R u63 Z2820 63)⟩,⟨⟨(R u70 Z661 70),Z4074,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1452 u61 61),(R Z2301 u61 61),(R u63 Z3231 63)⟩,⟨⟨Z873,Z4160,Z873,Z873⟩,Z1727,(R Z2434 u127 127),Z3483⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3752,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,Z1327,(R (R Z2167 u105 105) u122 122),Z2899⟩,⟨⟨(R u7 Z701 7),(R (R Z4093 u32 32) u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,Z2341,Z3319⟩,⟨(R u51 Z913 51),(R u51 Z1754 51),Z2482,Z3564⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3784,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),(R u71 Z2003 71),Z2768⟩,⟨⟨Z568,Z4036,Z568,Z568⟩,Z1379,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z746,Z4113,Z746,Z746⟩,Z1572,Z2366,Z3373⟩,⟨Z963,(R (R Z1823 u44 44) u52 52),Z2547,Z3598⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3826,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1210 u72 72) u96 96),Z2043,Z2796⟩,⟨⟨(R Z627 u69 69),Z4055,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2265,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u1 Z811 1),Z4133,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2392 63),Z3425⟩,⟨Z1001,Z1869,(R u51 Z2606 51),Z3652⟩⟩⟩,⟨⟨⟨⟨Z161,Z3718,Z161,Z161⟩,(R u6 Z1063 6),(R u6 Z1925 6),(R Z2697 u115 115)⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,(R Z1292 u58 58),Z2124,Z2835⟩,⟨⟨(R u70 Z670 70),Z4079,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1475 u89 89),(R Z2324 u105 105),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z880,Z1736,Z2450,Z3509⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3758,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),(R u7 Z1974 7),Z2754⟩,⟨⟨Z527,Z4022,Z527,Z527⟩,(R Z1345 u59 59),Z2181,Z2906⟩,⟨⟨(R u71 Z714 71),(R (R Z4098 u32 32) u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1528 u96 96),Z2346,Z3325⟩,⟨Z926,Z1773,Z2486,Z3570⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3791,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),Z2016,Z2776⟩,⟨⟨Z578,Z4040,Z578,Z578⟩,Z1389,Z2253,Z3095⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,(R (R Z1585 u96 96) u127 127),Z2371,Z3380⟩,⟨(R Z976 u52 52),Z1828,(R (R Z2563 u52 52) u58 58),Z3608⟩⟩,⟨⟨⟨Z453,Z3830,Z453,Z453⟩,(R u57 Z1223 57),(R Z2059 u72 72),Z2803⟩,⟨⟨Z633,Z4060,Z633,Z633⟩,(R Z1423 u96 96),Z2269,Z3158⟩,⟨⟨(R u65 Z830 65),Z4138,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1701,(R u63 Z2399 63),Z3434⟩,⟨Z1019,Z1879,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3724,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),(R u70 Z1944 70),Z2704⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,Z1309,(R (R Z2141 u44 44) u58 58),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u70 Z677 70),Z4083,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2332,Z3304⟩,⟨Z889,(R Z1744 u66 66),(R (R Z2461 u44 44) u64 64),Z3517⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3762,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z2758⟩,⟨⟨(R Z551 u44 44),Z4027,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2193 u44 44) u59 59),Z2910⟩,⟨⟨(R u71 Z723 71),Z4103,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2353,Z3333⟩,⟨(R (R Z948 u67 67) u115 115),(R (R Z1795 u67 67) u115 115),(R u57 Z2496 57),Z3577⟩⟩,⟨⟨⟨Z424,Z3805,Z424,Z424⟩,(R u71 Z1156 71),Z2025,Z2784⟩,⟨⟨Z590,Z4046,Z590,Z590⟩,(R Z1400 u32 32),Z2257,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4123,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u1 Z1650 1),Z2381,Z3386⟩,⟨Z984,Z1841,Z2580,Z3620⟩⟩,⟨⟨⟨Z460,Z3839,Z460,Z460⟩,(R u57 Z1231 57),(R u57 Z2067 57),(R u63 Z2808 63)⟩,⟨⟨(R u6 Z642 6),Z4065,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1429,Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z849,Z4144,Z849,Z849⟩,Z1710,Z2410,Z3443⟩,⟨Z1031,(R Z1901 u69 69),Z2684,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),(R u6 Z1914 6),Z2689⟩,⟨⟨Z474,Z3859,Z474,Z474⟩,Z1271,(R u57 Z2078 57),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R u6 Z651 6),Z4070,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1440,(R Z2297 u61 61),(R u125 Z3194 125)⟩,⟨⟨Z863,Z4151,Z863,Z863⟩,Z1722,Z2421,Z3470⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3743,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R u70 Z1951 70),(R Z2721 u61 61)⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R (R Z1320 u89 89) u122 122),Z2161,Z2890⟩,⟨⟨(R u7 Z695 7),(R (R Z4090 u32 32) u96 96),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1502 u32 32),Z2337,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u51 Z905 51),(R u51 Z1749 51),Z2473,Z3545⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3780,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R u71 Z1999 71),Z2764⟩,⟨⟨Z559,Z4033,Z559,Z559⟩,Z1375,(R (R Z2219 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4109,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 Z1553 63),Z2360,Z3351⟩,⟨Z956,Z1806,(R u57 Z2505 57),Z3591⟩⟩,⟨⟨⟨Z434,Z3816,Z434,Z434⟩,Z1193,(R Z2036 u8 8),Z2792⟩,⟨⟨Z607,Z4052,Z607,Z607⟩,Z1410,Z2262,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u1 Z802 1),Z4129,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1670 65),(R u63 Z2388 63),Z3413⟩,⟨Z994,Z1858,(R (R Z2591 u113 113) u122 122),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1056 u69 69),(R u6 Z1921 6),Z2693⟩,⟨⟨Z481,Z3863,Z481,Z481⟩,Z1277,Z2086,(R u63 Z2821 63)⟩,⟨⟨(R u70 Z664 70),Z4075,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R Z2302 u61 61),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z875,Z4162,Z875,Z875⟩,Z1730,Z2435,Z3491⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3754,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u7 Z1967 7),(R u125 Z2734 125)⟩,⟨⟨(R Z521 u67 67),(R (R Z4019 u32 32) u96 96),(R Z521 u67 67),(R Z521 u67 67)⟩,Z1333,(R (R Z2168 u105 105) u122 122),Z2902⟩,⟨⟨(R u7 Z703 7),(R (R Z4094 u32 32) u96 96),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,Z2342,Z3320⟩,⟨(R u51 Z916 51),(R u51 Z1760 51),Z2483,Z3566⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3786,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u71 Z2004 71),Z2770⟩,⟨⟨Z569,Z4037,Z569,Z569⟩,Z1383,Z2250,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z752,Z4114,Z752,Z752⟩,(R (R Z1582 u96 96) u127 127),Z2367,Z3375⟩,⟨Z972,(R (R Z1824 u44 44) u52 52),Z2548,Z3599⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3827,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1213 u72 72) u96 96),Z2045,Z2797⟩,⟨⟨(R Z628 u69 69),Z4056,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2266,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z814,Z4135,Z814,Z814⟩,Z1693,(R u63 Z2394 63),Z3427⟩,⟨Z1002,(R Z1874 u5 5),(R u51 Z2607 51),Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3719,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1065 6),Z1926,(R Z2698 u115 115)⟩,⟨⟨(R Z495 u3 3),Z3873,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1293 u58 58),Z2126,Z2836⟩,⟨⟨(R u70 Z673 70),Z4080,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2329,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z882,(R Z1741 u66 66),(R (R Z2456 u44 44) u64 64),Z3510⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3759,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1105,(R u7 Z1976 7),Z2755⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,(R Z1346 u59 59),Z2185,Z2907⟩,⟨⟨(R u71 Z717 71),(R (R Z4099 u32 32) u96 96),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1529 u96 96),Z2348,Z3327⟩,⟨Z929,Z1774,Z2487,Z3572⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3792,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),Z2017,Z2780⟩,⟨⟨Z579,Z4043,Z579,Z579⟩,Z1390,Z2254,Z3096⟩,⟨⟨Z778,Z4119,Z778,Z778⟩,(R u1 Z1644 1),Z2372,Z3382⟩,⟨(R Z977 u52 52),Z1836,(R (R Z2565 u52 52) u58 58),Z3610⟩⟩,⟨⟨⟨Z454,Z3833,Z454,Z454⟩,(R u57 Z1225 57),(R Z2060 u72 72),Z2804⟩,⟨⟨(R u6 Z635 6),Z4061,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1426 u96 96),Z2273,Z3178⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4140,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1704,(R u63 Z2401 63),Z3437⟩,⟨Z1022,Z1880,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3733,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),(R u70 Z1946 70),Z2706⟩,⟨⟨Z504,Z3877,Z504,Z504⟩,Z1312,(R Z2142 u58 58),Z2859⟩,⟨⟨(R u70 Z679 70),Z4085,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2333,Z3307⟩,⟨(R Z892 u66 66),(R Z1745 u66 66),Z2463,Z3519⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3763,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1120 7),(R u71 Z1991 71),Z2759⟩,⟨⟨(R Z552 u44 44),Z4028,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2194 u44 44) u59 59),Z2911⟩,⟨⟨(R u71 Z726 71),Z4104,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 Z1547 63),Z2356,Z3335⟩,⟨(R (R Z949 u67 67) u115 115),(R (R Z1798 u67 67) u115 115),(R u57 Z2497 57),Z3578⟩⟩,⟨⟨⟨Z425,Z3806,Z425,Z425⟩,Z1158,Z2028,Z2785⟩,⟨⟨Z596,Z4048,Z596,Z596⟩,Z1403,Z2258,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,(R u1 Z1653 1),Z2382,Z3388⟩,⟨Z986,Z1849,Z2583,Z3632⟩⟩,⟨⟨⟨Z463,Z3840,Z463,Z463⟩,(R u57 Z1232 57),(R u57 Z2070 57),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u6 Z644 6),Z4066,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1430,Z2277,(R u125 Z3186 125)⟩,⟨⟨Z854,Z4145,Z854,Z854⟩,(R Z1715 u2 2),Z2412,Z3445⟩,⟨Z1035,(R Z1902 u69 69),Z2685,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1053 u69 69),(R u6 Z1915 6),Z2690⟩,⟨⟨Z477,Z3860,Z477,Z477⟩,Z1272,(R u57 Z2080 57),(R u51 Z2818 51)⟩,⟨⟨(R u6 Z653 6),Z4072,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),(R Z2299 u61 61),Z3200⟩,⟨⟨(R Z866 u2 2),Z4158,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1724,(R Z2432 u127 127),Z3472⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3746,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1089 70),Z1952,(R Z2722 u61 61)⟩,⟨⟨Z513,Z4016,Z513,Z513⟩,(R Z1321 u122 122),(R (R Z2164 u105 105) u122 122),Z2896⟩,⟨⟨(R u7 Z697 7),(R (R Z4091 u32 32) u96 96),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1505 u32 32),Z2339,Z3317⟩,⟨(R u51 Z907 51),Z1751,Z2475,Z3550⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3782,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),(R u71 Z2000 71),Z2765⟩,⟨⟨Z560,Z4034,Z560,Z560⟩,Z1377,(R (R Z2220 u105 105) u123 123),Z3052⟩,⟨⟨Z735,Z4110,Z735,Z735⟩,(R Z1555 u32 32),Z2361,Z3353⟩,⟨Z959,(R (R Z1820 u44 44) u52 52),(R u57 Z2506 57),Z3593⟩⟩,⟨⟨⟨Z437,Z3817,Z437,Z437⟩,Z1196,Z2038,Z2793⟩,⟨⟨Z610,Z4053,Z610,Z610⟩,Z1411,Z2263,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z804 1),Z4130,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1673 65),Z2389,Z3415⟩,⟨Z998,Z1860,(R (R Z2592 u113 113) u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R u6 Z1923 6),(R Z2694 u115 115)⟩,⟨⟨Z484,Z3864,Z484,Z484⟩,Z1281,Z2117,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨(R u70 Z667 70),(R (R Z4077 u32 32) u96 96),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),(R u125 Z2305 125),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z876,Z4163,Z876,Z876⟩,Z1731,Z2437,Z3495⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3756,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1100 70),(R u7 Z1968 7),(R Z2749 u113 113)⟩,⟨⟨(R Z522 u67 67),Z4020,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1339,(R Z2169 u122 122),Z2903⟩,⟨⟨(R u7 Z704 7),(R (R Z4095 u32 32) u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1525,Z2343,Z3321⟩,⟨(R Z919 u3 3),(R u51 Z1763 51),Z2484,Z3568⟩⟩,⟨⟨⟨Z391,Z3787,Z391,Z391⟩,(R u71 Z1144 71),Z2005,Z2771⟩,⟨⟨Z570,Z4038,Z570,Z570⟩,Z1384,Z2251,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4115,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R (R Z1583 u96 96) u127 127),Z2368,Z3376⟩,⟨(R Z973 u52 52),(R (R Z1825 u44 44) u52 52),Z2551,Z3602⟩⟩,⟨⟨⟨Z448,Z3828,Z448,Z448⟩,(R (R Z1215 u72 72) u96 96),Z2051,Z2800⟩,⟨⟨(R Z630 u69 69),Z4058,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1421,Z2267,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u65 Z821 65),Z4136,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1695,(R u63 Z2396 63),Z3432⟩,⟨Z1003,(R Z1875 u5 5),(R u51 Z2613 51),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3721,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),(R u70 Z1938 70),Z2700⟩,⟨⟨(R Z496 u3 3),Z3874,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1294 u58 58),(R (R Z2138 u44 44) u58 58),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u70 Z674 70),Z4081,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2330,Z3301⟩,⟨Z884,(R Z1742 u66 66),(R (R Z2458 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3760,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u7 Z1977 7),Z2756⟩,⟨⟨Z548,Z4024,Z548,Z548⟩,(R Z1347 u59 59),Z2188,Z2908⟩,⟨⟨(R u71 Z720 71),(R (R Z4100 u32 32) u96 96),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1530 u96 96),Z2351,Z3328⟩,⟨Z935,Z1777,(R u57 (R u51 Z2490 51) 57),Z3574⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3801,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1153 71),Z2022,Z2781⟩,⟨⟨Z580,Z4044,Z580,Z580⟩,Z1391,Z2255,Z3097⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4120,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u1 Z1647 1),Z2374,Z3384⟩,⟨Z978,Z1837,(R (R Z2567 u52 52) u58 58),Z3611⟩⟩,⟨⟨⟨Z457,Z3835,Z457,Z457⟩,(R u57 Z1226 57),(R Z2061 u72 72),Z2806⟩,⟨⟨(R u6 Z638 6),Z4063,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1427 u96 96),Z2274,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4142,Z845,Z845⟩,Z1705,Z2404,Z3439⟩,⟨(R Z1025 u5 5),Z1883,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3735,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),(R u70 Z1947 70),Z2707⟩,⟨⟨Z506,Z3878,Z506,Z506⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2143 u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,Z1491,Z2334,(R (R Z3312 u96 96) u127 127)⟩,⟨(R Z894 u66 66),Z1746,Z2464,Z3521⟩⟩,⟨⟨⟨Z368,Z3775,Z368,Z368⟩,(R u7 Z1122 7),(R u71 Z1993 71),Z2760⟩,⟨⟨(R Z553 u44 44),Z4029,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z727 71),Z4105,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 Z1549 63),Z2357,Z3337⟩,⟨(R (R Z950 u67 67) u115 115),Z1799,(R u57 (R u51 Z2499 51) 57),Z3579⟩⟩,⟨⟨⟨Z428,Z3810,Z428,Z428⟩,Z1163,(R Z2033 u8 8),Z2786⟩,⟨⟨Z599,Z4049,Z599,Z599⟩,Z1404,Z2259,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4125,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1655 1),Z2383,Z3390⟩,⟨Z988,Z1850,Z2586,Z3633⟩⟩,⟨⟨⟨Z466,Z3841,Z466,Z466⟩,(R u57 Z1234 57),(R u57 Z2072 57),(R u51 Z2813 51)⟩,⟨⟨(R u6 Z647 6),Z4067,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1431,Z2278,(R u125 Z3187 125)⟩,⟨⟨Z856,Z4148,Z856,Z856⟩,(R Z1716 u2 2),Z2413,Z3446⟩,⟨Z1037,(R Z1903 u69 69),Z2686,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3710,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1054 u69 69),(R u6 Z1918 6),Z2691⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,Z1274,(R u57 Z2081 57),(R u51 Z2819 51)⟩,⟨⟨Z656,Z4073,Z656,Z656⟩,(R Z1451 u61 61),(R Z2300 u61 61),(R Z3210 u122 122)⟩,⟨⟨(R Z868 u2 2),Z4159,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1725,(R Z2433 u127 127),Z3477⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3749,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z1958,(R Z2724 u61 61)⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,Z1322,(R (R Z2166 u105 105) u122 122),Z2897⟩,⟨⟨(R u7 Z700 7),(R (R Z4092 u32 32) u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,Z2340,Z3318⟩,⟨(R u51 Z911 51),(R u51 Z1752 51),Z2477,Z3563⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3783,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),(R u71 Z2002 71),Z2767⟩,⟨⟨Z565,(R (R Z4035 u32 32) u96 96),Z565,Z565⟩,Z1378,(R Z2221 u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z739,Z4111,Z739,Z739⟩,Z1571,Z2362,Z3372⟩,⟨Z962,(R Z1821 u44 44),Z2541,Z3595⟩⟩,⟨⟨⟨Z440,Z3823,Z440,Z440⟩,Z1202,Z2042,Z2794⟩,⟨⟨Z619,Z4054,Z619,Z619⟩,Z1415,Z2264,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z809 1),Z4132,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1679 65),(R u63 Z2390 63),Z3417⟩,⟨Z999,Z1866,(R Z2593 u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3716,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1060 6),(R u6 Z1924 6),(R Z2696 u115 115)⟩,⟨⟨Z490,Z3866,Z490,Z490⟩,(R Z1291 u58 58),Z2122,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u70 Z668 70),Z4078,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u125 Z1458 125),(R u125 Z2316 125),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z878,Z4165,Z878,Z878⟩,Z1733,Z2439,Z3501⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3757,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),(R u7 Z1973 7),Z2753⟩,⟨⟨(R Z526 u67 67),Z4021,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1344 u59 59),Z2170,Z2904⟩,⟨⟨(R u7 Z706 7),(R (R Z4097 u32 32) u96 96),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,Z2345,Z3323⟩,⟨Z925,(R Z1768 u3 3),Z2485,Z3569⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3789,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),Z2011,Z2775⟩,⟨⟨Z577,Z4039,Z577,Z577⟩,Z1385,Z2252,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4116,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R (R Z1584 u96 96) u127 127),Z2369,Z3378⟩,⟨(R Z975 u52 52),Z1826,(R (R Z2562 u52 52) u58 58),Z3606⟩⟩,⟨⟨⟨Z451,Z3829,Z451,Z451⟩,(R u57 Z1220 57),Z2054,Z2801⟩,⟨⟨(R Z631 u69 69),Z4059,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1422 u96 96),Z2268,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u65 Z824 65),Z4137,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1698,(R u63 Z2398 63),Z3433⟩,⟨Z1013,(R Z1878 u5 5),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3658⟩⟩⟩,⟨⟨⟨⟨Z187,Z3722,Z187,Z187⟩,(R u6 Z1069 6),(R u70 Z1941 70),Z2701⟩,⟨⟨(R Z500 u3 3),Z3875,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1295 u58 58),(R (R Z2140 u44 44) u58 58),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u70 Z676 70),Z4082,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2331,Z3302⟩,⟨Z886,(R Z1743 u66 66),(R (R Z2460 u44 44) u64 64),Z3515⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3761,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u7 Z1978 7),Z2757⟩,⟨⟨(R Z550 u44 44),Z4025,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1348 u59 59),(R (R Z2191 u44 44) u59 59),Z2909⟩,⟨⟨(R u71 Z721 71),Z4102,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1531 u96 96),Z2352,Z3331⟩,⟨(R (R Z947 u67 67) u115 115),Z1783,(R u57 Z2493 57),Z3575⟩⟩,⟨⟨⟨Z421,Z3803,Z421,Z421⟩,(R u71 Z1155 71),Z2023,Z2783⟩,⟨⟨Z586,Z4045,Z586,Z586⟩,Z1395,Z2256,Z3098⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4121,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u1 Z1649 1),Z2379,Z3385⟩,⟨Z981,Z1839,Z2579,Z3613⟩⟩,⟨⟨⟨Z459,Z3837,Z459,Z459⟩,(R u57 Z1229 57),(R Z2063 u72 72),(R u51 Z2807 51)⟩,⟨⟨(R u6 Z641 6),(R (R Z4064 u32 32) u96 96),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,Z2275,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z847,Z4143,Z847,Z847⟩,Z1707,Z2409,Z3441⟩,⟨(R Z1027 u5 5),(R Z1900 u69 69),(R (R u51 Z2620 51) u59 59),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3737,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R u70 Z1949 70),Z2712⟩,⟨⟨Z507,Z3879,Z507,Z507⟩,(R (R Z1318 u89 89) u122 122),Z2154,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4087,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1499,Z2335,(R (R Z3313 u96 96) u127 127)⟩,⟨Z898,Z1747,Z2471,Z3522⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3776,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),(R u71 Z1994 71),Z2761⟩,⟨⟨Z554,Z4030,Z554,Z554⟩,(R Z1373 u123 123),Z2205,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z729 71),Z4106,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u63 Z1550 63),Z2358,Z3339⟩,⟨Z951,Z1800,(R u57 (R u51 Z2502 51) 57),Z3583⟩⟩,⟨⟨⟨Z431,Z3811,Z431,Z431⟩,Z1176,(R Z2034 u8 8),Z2790⟩,⟨⟨(R Z601 u5 5),(R (R Z4050 u32 32) u96 96),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,Z2260,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4127,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1656 1),(R u63 Z2385 63),Z3410⟩,⟨Z990,Z1851,(R (R Z2588 u113 113) u122 122),Z3635⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3854,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1235 57),(R u57 Z2074 57),(R u63 Z2814 63)⟩,⟨⟨(R u6 Z648 6),Z4068,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1434,Z2280,(R u125 Z3192 125)⟩,⟨⟨Z858,Z4149,Z858,Z858⟩,(R Z1717 u2 2),Z2415,Z3456⟩,⟨Z1041,(R u6 Z1909 6),Z2687,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441208 ok2441208)
