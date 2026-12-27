import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2472484 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129722662957) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 16644087928) (lf 15235063971) (lf 15235063971)) (lf 34638576050203) (lf 1744981)) (node (node (lf 385055) (lf 1859763) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 119856968712216) (lf 128104984289447) (lf 128104984289447)) (lf 4362592303) (lf 121510733373595)) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 15435956326) (lf 12819243183) (lf 12819243183)) (lf 55531042086981) (lf 17248755921)) (node (node (lf 6241394717) (lf 3195205) (lf 6241394717) (lf 6241394717)) (lf 103916265447573) (lf 5167996997) (lf 131407143526599))) (node (node (node (lf 1597603) (lf 1135037413930598572) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044227608580) (lf 12886007872) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 9224227824150620029082) (lf 990910679573217476)) (node (node (lf 270353) (lf 1121531562716496056) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 136350717116456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356228145) (lf 51133398294557)) (node (node (lf 18143619751945) (lf 3244303) (lf 18143619751945) (lf 18143619751945)) (lf 62126769446953) (lf 6912860231) (lf 7181459491)) (node (node (lf 2214846487) (lf 3227993) (lf 2214846487) (lf 2214846487)) (lf 16577454247) (lf 14832738501) (lf 62129454227497))) (node (node (node (lf 1122439) (lf 61030076833839) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 1777753)) (node (node (lf 10134659219) (lf 141304224768237) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 126456320278586) (lf 4094009387) (lf 4094009387)) (lf 141300197728433) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3326241) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 15637979273) (lf 59930430971941)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 35737953443865) (lf 14027448519) (lf 61030211084331))) (node (node (node (lf 630813) (lf 4169459615997977296944) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 15302008932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100906021021) (lf 1794139)) (node (node (lf 46732801187861) (lf 901182) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 6644359235) (lf 778319)) (node (node (lf 102814874558611) (lf 3211569) (lf 102814874558611) (lf 102814874558611)) (lf 31339638579221) (lf 113813212455107) (lf 1062975421309026468)) (node (node (lf 12953329817) (lf 12483338298) (lf 12953329817) (lf 12953329817)) (lf 136902151184565) (lf 1728595) (lf 8781713157805590528170)))) (node (node (node (node (lf 286739) (lf 68726792429613) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1187847) (lf 15235113123) (lf 15235113123)) (lf 279256166205571098) (lf 51133264076821)) (node (node (lf 1302673) (lf 2040055) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 10201464856) (lf 128105521160357) (lf 128105521160357)) (lf 11732417495893935505438) (lf 122610245001371)) (node (node (lf 2080579607) (lf 3178761) (lf 2080579607) (lf 2080579607)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (lf 14295802051) (lf 1153043565163184288)) (node (node (lf 10805813403) (lf 3211591) (lf 10805813403) (lf 10805813403)) (lf 846777897163571364) (lf 6241787981) (lf 8781695141208057757862))) (node (node (node (lf 172037) (lf 1135037413527748780) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 14630838362) (lf 99517413499043) (lf 99517413499043)) (lf 1548349) (lf 990909030104334484)) (node (node (lf 1319057) (lf 16980599003) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 292768064666533920) (lf 68725718556701)) (node (node (lf 3246879176145877778440) (lf 3195157) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 91882494649641645356941328) (lf 15503843527) (lf 15369789635)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (lf 1107989974287270054) (lf 1695823) (lf 15638257893))) (node (node (node (lf 1122313) (lf 7449927727) (lf 1122313) (lf 1122313)) (node (lf 10847144904496058220550) (lf 11275477032) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 68723570810909) (lf 66526426865689)) (node (node (lf 10403111059) (lf 141304224653533) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 7121298999747529801888) (lf 14832803997)) (node (node (lf 7969822190145161576584) (lf 3309861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482931) (lf 1044949476048404616) (lf 468429893160960036)) (node (node (lf 1318945) (lf 1106053) (lf 1318945) (lf 1318945)) (lf 12953526453) (lf 14966972619) (lf 495455339820105802))) (node (node (node (lf 1417361) (lf 811091) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 15704662122) (lf 26940786663433) (lf 26940786663433)) (lf 139101174472877) (lf 52232909905995)) (node (node (lf 99516071190675) (lf 7382745150) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (lf 14161584323) (lf 122610177917086)) (node (node (lf 120407194820755) (lf 3309875) (lf 120407194820755) (lf 120407194820755)) (lf 33538930286613) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 2885984291) (lf 14228168788) (lf 2885984291) (lf 2885984291)) (lf 106115288604825) (lf 5704933395) (lf 1941613)))) (node (node (node (node (lf 1204357) (lf 139104127639781) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 10201653272) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559963) (lf 396363501956268052)) (node (node (lf 1433735) (lf 141303956300009) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953575599) (lf 8191345281055680184474)) (node (node (lf 10671562903) (lf 3178765) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377182403) (lf 6913040483)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (lf 846777897163456660) (lf 7315628109) (lf 1908841))) (node (node (node (lf 1220741) (lf 62129856929839) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311931) (lf 6376022039)) (node (node (lf 1543675923) (lf 16846119099) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421857) (lf 12839492372788570325020)) (node (node (lf 101715094462613) (lf 3277079) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 14564253893) (lf 15504007331)) (node (node (lf 6375858207) (lf 3195245) (lf 6375858207) (lf 6375858207)) (lf 1107989973884518550) (lf 5302214727) (lf 15638257833))) (node (node (node (lf 6198790635083801870468) (lf 131407344877774) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 12483436602) (lf 127004935774371) (lf 127004935774371)) (lf 106115557187765) (lf 14564368537)) (node (node (lf 1220629) (lf 1153060609606910172) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 126456722931776) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 139103053717661)) (node (node (lf 50031738724379) (lf 3309863) (lf 50031738724379) (lf 50031738724379)) (lf 1532083) (lf 1663051) (lf 130307497681093)) (node (node (lf 10625612834976808796176) (lf 1187973) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12953526441) (lf 16040845519) (lf 495454789460115498))) (node (node (node (lf 1679493) (lf 2056439) (lf 1679493) (lf 1679493)) (node (lf 57727649128485) (lf 16644186232) (lf 57727649128485) (lf 57727649128485)) (lf 7084401006900703232156) (lf 423388398255423514)) (node (node (lf 117110136283283) (lf 17249018049) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (lf 15235342531) (lf 17248805081)) (node (node (lf 981871590655615122) (lf 3309885) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524986900) (lf 129207314800843) (lf 495453140528185382)) (node (node (lf 3422871587) (lf 15301910628) (lf 3422871587) (lf 3422871587)) (lf 9150449853405299277976) (lf 6107586627) (lf 62129722712109)))) (node (node (node (node (lf 1335431) (lf 139104127639725) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 12080701492) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 121510330785941)) (node (node (lf 1695919) (lf 141303956054201) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 864796144299262110) (lf 9224371956382669815962)) (node (node (lf 13745439023113) (lf 3293453) (lf 13745439023113) (lf 13745439023113)) (lf 62126769446959) (lf 125908377247941) (lf 7181492323)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (lf 12416508055) (lf 15906480331) (lf 66528037642343))) (node (node (node (lf 73735) (lf 7584211023) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 1106032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860077) (lf 51682952757270)) (node (node (lf 1812127763) (lf 8389492796) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 105565599039546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744801) (lf 14832853149)) (node (node (lf 119309428007063) (lf 3277083) (lf 119309428007063) (lf 119309428007063)) (lf 864788446778294416) (lf 14564253833) (lf 1876069)) (node (node (lf 14966595743) (lf 3309935) (lf 14966595743) (lf 14966595743)) (lf 66524816023605) (lf 7449731143) (lf 16712016041))) (node (node (node (lf 237573) (lf 62129856946257) (lf 237573) (lf 237573)) (node (lf 11745419427) (lf 14228267092) (lf 11745419427) (lf 11745419427)) (lf 103916399665325) (lf 2040025)) (node (node (lf 46732801122323) (lf 1139548160517701820) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 778331)) (node (node (lf 10404369013426501156891) (lf 3244331) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12550824083) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 12953329823) (lf 11275378728) (lf 12953329823) (lf 12953329823)) (lf 16711622825) (lf 14027448525) (lf 131407411962059))) (node (node (node (lf 918828892453732484) (lf 2056419) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174991453258285064) (lf 98966247473176) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9298010295745849426076) (lf 122610379350171)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 15301738596) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 14832836769)) (node (node (lf 4093878299) (lf 3277119) (lf 4093878299) (lf 4093878299)) (lf 103916265447603) (lf 1053962173398221003) (lf 131407277777095)) (node (node (lf 3615787041520735256611) (lf 15704563818) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 34638710399003) (lf 14295916691) (lf 68726792478797))))) (node (node (node (node (node (lf 286725) (lf 68727060930637) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 16912449541) (lf 11476983971) (lf 11476983971)) (lf 32439015923739) (lf 51132995625029)) (node (node (lf 647199) (lf 1728691) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 4362592287) (lf 122610245066955)) (node (node (lf 7822230220957885309060) (lf 3293443) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 11953868503918561476612) (lf 1153043565163249872)) (node (node (lf 4093878293) (lf 3227973) (lf 4093878293) (lf 4093878293)) (lf 101716973625493) (lf 6241755211) (lf 135805726941383))) (node (node (node (lf 873787397950718084) (lf 1067481769849749676) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 14227767303) (lf 95119098552483) (lf 95119098552483)) (lf 9224227824150619963546) (lf 8117540287063797563540)) (node (node (lf 401425) (lf 9445854497302006923448) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 138549740404776) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 68725718605901)) (node (node (lf 48930482233365) (lf 3260687) (lf 48930482233365) (lf 48930482233365)) (lf 91880723694654925561987088) (lf 12027736546106338197510) (lf 106993846205060452603936802)) (node (node (lf 4228128799) (lf 3178845) (lf 4228128799) (lf 4228128799)) (lf 16577454231) (lf 15906480325) (lf 66527500738601))) (node (node (node (lf 1237127) (lf 7449960527) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 10200743953) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311917) (lf 8120901717)) (node (node (lf 10403094675) (lf 141304224768221) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 128655343566906) (lf 7315234859) (lf 7315234859)) (lf 141300197728417) (lf 139103053766813)) (node (node (lf 7969714099905612644488) (lf 3178789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 15638143185) (lf 59930162274341)) (node (node (lf 14966579351) (lf 57349) (lf 14966579351) (lf 14966579351)) (lf 66524816023593) (lf 14966989007) (lf 59930565173291))) (node (node (node (lf 630829) (lf 508967238280806448) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 15435874321) (lf 1384489) (lf 1384489)) (lf 106115557138605) (lf 52233044189259)) (node (node (lf 83417800140907063963435012) (lf 770110) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 14227996756) (lf 15906349229) (lf 15906349229)) (lf 3615931174303144902723) (lf 778271)) (node (node (lf 120407060603027) (lf 3244337) (lf 120407060603027) (lf 120407060603027)) (lf 33538661834789) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 7084274890716363292816) (lf 12885426181) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 101716973658265) (lf 696403) (lf 9224444023324234301610)))) (node (node (node (node (lf 548883) (lf 110016382146554406048989228) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 1105937) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 270248416591036442) (lf 51132995510293)) (node (node (lf 1433745) (lf 2023655) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 136349643374616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953575611) (lf 138003676356763)) (node (node (lf 10256524826167014998022) (lf 3211529) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 15369543875) (lf 1153043564894748832)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (lf 846777897163571348) (lf 7315529805) (lf 9076843046387410583718))) (node (node (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026805) (lf 990910679573102740)) (node (node (lf 1450129) (lf 16980598971) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 119858847760436) (lf 129205167038635) (lf 129205167038635)) (lf 292768064398032928) (lf 12839352759550854397980)) (node (node (lf 3246879176145877762056) (lf 3227925) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 97318524526761) (lf 127007486173379) (lf 15369789603)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (lf 1107989974287270038) (lf 5436465223) (lf 128108608659625))) (node (node (node (lf 9739988966106397196292) (lf 110620845065368920025317422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 12080021521) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 95507501207548606221221916) (lf 1549304248486494232)) (node (node (lf 14161207443) (lf 141304224653501) (lf 14161207443) (lf 14161207443)) (node (lf 4094009381) (lf 116561118134336) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545776) (lf 16980353229)) (node (node (lf 7969822190145161560200) (lf 3162407) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550840499) (lf 1044953874094915720) (lf 486445941139210276)) (node (node (lf 35736342749209) (lf 139269) (lf 35736342749209) (lf 35736342749209)) (lf 12416622761) (lf 16040714443) (lf 495455339820105770))) (node (node (node (lf 1679505) (lf 811059) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 917521) (lf 57727649128487) (lf 57727649128487)) (lf 139101174472861) (lf 423388948615282762)) (node (node (lf 117108257235091) (lf 17249050873) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 15235326147) (lf 14967087321)) (node (node (lf 120409073901723) (lf 3178813) (lf 120409073901723) (lf 120409073901723)) (lf 33538661720085) (lf 129207314784459) (lf 495453140528414790)) (node (node (lf 3422855203) (lf 14630469637) (lf 3422855203) (lf 3422855203)) (lf 136902151184553) (lf 745555) (lf 62129722712165)))) (node (node (node (node (lf 1335429) (lf 130307900350669) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 11274616839) (lf 55528894275619) (lf 55528894275619)) (lf 103916399648939) (lf 414377900465750036)) (node (node (lf 1695879) (lf 141303956299961) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 105564391079976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953575583) (lf 9224371956933029675162)) (node (node (lf 10671546515) (lf 3195149) (lf 10671546515) (lf 10671546515)) (lf 1450033) (lf 14295867589) (lf 7181475939)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (lf 12819308711) (lf 14027432139) (lf 62129454243941))) (node (node (node (lf 1351813) (lf 7584211047) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 15704342535) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 5570617367)) (node (node (lf 1812111379) (lf 2072701) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 12080513076) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744829) (lf 14832853205)) (node (node (lf 119307280507029) (lf 3162395) (lf 119307280507029) (lf 119307280507029)) (lf 797232803100295312) (lf 15637995717) (lf 15772442819)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 1515577) (lf 6375989323) (lf 16712016101))) (node (node (node (lf 237585) (lf 131407344877742) (lf 237585) (lf 237585)) (node (lf 11745435815) (lf 12885426193) (lf 11745435815) (lf 11745435815)) (lf 106115557187757) (lf 16711885013)) (node (node (lf 29138736029715) (lf 1153060609606910140) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 128655746220096) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 9298154428528259072156)) (node (node (lf 50031738707987) (lf 3326247) (lf 50031738707987) (lf 50031738707987)) (lf 1466531) (lf 58829979623499) (lf 130307766132933)) (node (node (lf 10805829789) (lf 10200743941) (lf 10805829789) (lf 10805829789)) (lf 12953526425) (lf 8781650092566125297862) (lf 131407546245323))) (node (node (node (lf 1417373) (lf 2023651) (lf 1417373) (lf 1417373)) (node (lf 2066251531580122365960) (lf 16912449553) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9298023808194401697964) (lf 122610379350227)) (node (node (lf 99516339658901) (lf 141304157634752) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 14161633475) (lf 17248805073)) (node (node (lf 981886983818403986) (lf 3162431) (lf 981886983818403986) (lf 981886983818403986)) (lf 252230719546621972) (lf 129207314768067) (lf 495452590436827174)) (node (node (lf 6644097059) (lf 15435874309) (lf 6644097059) (lf 6644097059)) (lf 1531963) (lf 6107586579) (lf 68726792478821)))) (node (node (node (node (lf 1597575) (lf 139104127590605) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 12482723847) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 117112149942421)) (node (node (lf 927837191354318982) (lf 1153058410315186392) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 126455112319016) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 1810525)) (node (node (lf 31338296188951) (lf 3326221) (lf 31338296188951) (lf 31338296188951)) (lf 35737416605737) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (lf 16577405079) (lf 14027432133) (lf 62129454243881))) (node (node (node (lf 188423) (lf 7584210991) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 16643981319) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860061) (lf 48384015122454)) (node (node (lf 3422740499) (lf 8389361724) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (lf 106115557171361) (lf 121510733455565)) (node (node (lf 88520954912905) (lf 3178785) (lf 88520954912905) (lf 88520954912905)) (lf 1466419) (lf 15638077637) (lf 59930162520133)) (node (node (lf 10671579287) (lf 3342703) (lf 10671579287) (lf 10671579287)) (lf 31339638497305) (lf 7449862223) (lf 1117020816129425576))) (node (node (node (lf 368645) (lf 62129856946225) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 14630469649) (lf 127005338427555) (lf 127005338427555)) (lf 103916399665309) (lf 1777817)) (node (node (lf 29139004497941) (lf 1153060608667254972) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 119860995244116) (lf 12685025453) (lf 12685025453)) (lf 5570601027) (lf 6376087583)) (node (node (lf 87421711769747) (lf 3260715) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 12175256455500821782594) (lf 1062977070778040516)) (node (node (lf 106113677893785) (lf 12080021509) (lf 106113677893785) (lf 106113677893785)) (lf 16711622809) (lf 14027448525) (lf 129207851638955))) (node (node (node (lf 253969) (lf 2056403) (lf 253969) (lf 253969)) (node (lf 3837174995301750325256) (lf 102264782405656) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9298023808193998979228) (lf 121510733439179)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 46734412128323) (lf 17248788689)) (node (node (lf 6241361947) (lf 3309887) (lf 6241361947) (lf 6241361947)) (lf 101716973740197) (lf 1053962173398212802) (lf 131407277777063)) (node (node (lf 11208532131) (lf 917509) (lf 11208532131) (lf 11208532131)) (lf 33539064422427) (lf 14698569923) (lf 68726792478765))))) (node (node (node (node (node (lf 548869) (lf 68727060930605) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 16912523388) (lf 12013854883) (lf 12013854883)) (lf 279256166205636650) (lf 51132995624981)) (node (node (lf 647215) (lf 1126035161941164210) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 126454038577176) (lf 128104984289445) (lf 128104984289445)) (lf 4228341807) (lf 122610245066907)) (node (node (lf 1237015) (lf 3326211) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 11953940561512599404548) (lf 999920078052524192)) (node (node (lf 6241361941) (lf 3260741) (lf 6241361941) (lf 6241361941)) (lf 103915996881045) (lf 7315497035) (lf 9076870068535266394310))) (node (node (node (lf 1089541) (lf 1135037413930401964) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 14228185172) (lf 99517145063587) (lf 99517145063587)) (lf 9224218816401005428890) (lf 990910679573217428)) (node (node (lf 663569) (lf 1153058409375531192) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 35738221944865) (lf 68725718605853)) (node (node (lf 3246879176145877778452) (lf 3293455) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 91882494582086001678942224) (lf 13893165251) (lf 15504023779)) (node (node (lf 6375612447) (lf 3195229) (lf 6375612447) (lf 6375612447)) (lf 16577257623) (lf 15906611405) (lf 66528037642281))) (node (node (node (lf 1368199) (lf 7449960495) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 10201735192) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311901) (lf 5973385241)) (node (node (lf 12013707411) (lf 139105067180253) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 12483166266) (lf 3288703013) (lf 3288703013)) (lf 141300197695649) (lf 14832804045)) (node (node (lf 7969822190145161576596) (lf 3195173) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 1044953874766020804) (lf 486445941139456068)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 66524816023577) (lf 16040730831) (lf 61030076801099))) (node (node (node (lf 9887797121271134814212) (lf 508967238012370992) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 15436226662) (lf 26940786663461) (lf 26940786663461)) (lf 106115557138589) (lf 52233044189211)) (node (node (lf 83418980732527781374738436) (lf 7382745150) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356277955) (lf 14967070927)) (node (node (lf 120409073885339) (lf 3309873) (lf 120409073885339) (lf 120409073885339)) (lf 33538661834773) (lf 129206509478091) (lf 1892455)) (node (node (lf 1335331) (lf 12885991488) (lf 1335331) (lf 1335331)) (lf 136901614280873) (lf 6107603027) (lf 9224435015574619766954)))) (node (node (node (node (lf 548899) (lf 110016824881924623630434348) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1187975) (lf 1351717) (lf 1351717)) (lf 279255615845777434) (lf 414379549934633028)) (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 138548666662936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405487) (lf 120410684874907)) (node (node (lf 87421443301523) (lf 3227913) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 16643981424) (lf 16040452263) (lf 16040452263)) (lf 117111747289283) (lf 1153042465383121056)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (lf 828761849185206420) (lf 6241755205) (lf 9076870068535266164902))) (node (node (node (lf 565253) (lf 62129856929895) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 35738222026797) (lf 6376071191)) (node (node (lf 1712273) (lf 16846250203) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 292766964886405152) (lf 12839492372788973043740)) (node (node (lf 88520954929301) (lf 3277077) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783085) (lf 1035941177349128326) (lf 15772475619)) (node (node (lf 4228112407) (lf 3195235) (lf 4228112407) (lf 4228112407)) (lf 1107986675349635222) (lf 6376005711) (lf 16712016103))) (node (node (node (lf 9740061023700435124228) (lf 131407411994831) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218610196643) (lf 12080783412) (lf 96218610196643) (lf 96218610196643)) (lf 95509714830349899919622172) (lf 1777877)) (node (node (lf 14161240211) (lf 141304224522429) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 119859653066816) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545760) (lf 16980353181)) (node (node (lf 1269787) (lf 3211559) (lf 1269787) (lf 1269787)) (lf 12148170915) (lf 1044953874766020744) (lf 130307766132963)) (node (node (lf 35736342732825) (lf 1187845) (lf 35736342732825) (lf 35736342732825)) (lf 12416622745) (lf 14966972615) (lf 495455339819909162))) (node (node (node (lf 1286277) (lf 679987) (lf 1286277) (lf 1286277)) (node (lf 31339370061861) (lf 1187952) (lf 31339370061861) (lf 31339370061861)) (lf 139100905971885) (lf 423388948615282714)) (node (node (lf 99516339626131) (lf 141304224751809) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 17248805085)) (node (node (lf 120409073868947) (lf 3195197) (lf 120409073868947) (lf 120409073868947)) (lf 2213861519564692815892) (lf 120410416439491) (lf 495453140528414758)) (node (node (lf 6644080675) (lf 14630821978) (lf 6644080675) (lf 6644080675)) (lf 136902151184537) (lf 680003) (lf 68727060930667)))) (node (node (node (node (lf 1597573) (lf 130307900350637) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 11275395112) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648923) (lf 414379549934518292)) (node (node (lf 1433759) (lf 141303956185305) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 116559507521576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12819325103) (lf 9224371956933029609626)) (node (node (lf 711652314142883974) (lf 3244301) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737416622121) (lf 15369609413) (lf 6778806339)) (node (node (lf 14832378013) (lf 3293515) (lf 14832378013) (lf 14832378013)) (lf 12819308695) (lf 13758980293) (lf 66527500755045))) (node (node (node (lf 1613957) (lf 62129856897103) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 15704580202) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504349) (lf 6375923735)) (node (node (lf 3422724115) (lf 68726792364093) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389089) (lf 14832853197)) (node (node (lf 101715631349911) (lf 3195163) (lf 101715631349911) (lf 101715631349911)) (lf 864788446912544912) (lf 15638077639) (lf 15772442787)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 35737953542185) (lf 7449731147) (lf 136904835899561))) (node (node (node (lf 368657) (lf 131407344681134) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 12886089792) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187741) (lf 14564368537)) (node (node (lf 46730922074131) (lf 1153060609606779068) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 12885819456) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 1826911)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1466515) (lf 50033081278531) (lf 130307766132901)) (node (node (lf 106113677910169) (lf 10201636888) (lf 106113677910169) (lf 106113677910169)) (lf 16711688377) (lf 1712209) (lf 131407546245291))) (node (node (node (lf 1679517) (lf 2023635) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750325284) (lf 16912621692) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9298023808194401697948) (lf 122610379350219)) (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 15235375299) (lf 17248805025)) (node (node (lf 1286173) (lf 3211583) (lf 1286173) (lf 1286173)) (lf 270245118056103956) (lf 981897982156300482) (lf 128108608643239)) (node (node (lf 3422904355) (lf 15436128358) (lf 3422904355) (lf 3422904355)) (lf 34638710399027) (lf 14698586323) (lf 59930565189709)))) (node (node (node (node (lf 1335443) (lf 139104127590573) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 12483354682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7010609527555859234970) (lf 119311307415701)) (node (node (lf 1187857) (lf 1153058410315186360) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260913) (lf 51133398294605)) (node (node (lf 48930482233367) (lf 3162383) (lf 48930482233367) (lf 48930482233367)) (lf 62125695672361) (lf 1630279) (lf 6913024035)) (node (node (lf 8117414157133615939732) (lf 3244369) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819259543) (lf 14832771277) (lf 66527500754985))) (node (node (node (lf 319495) (lf 7449960551) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 16644104312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738221977645) (lf 51682952658966)) (node (node (lf 5570256915) (lf 68726725247036) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 119859250413626) (lf 3288703019) (lf 3288703019)) (lf 141300197728441) (lf 139103053766869)) (node (node (lf 101715631349909) (lf 3211553) (lf 101715631349909) (lf 101715631349909)) (lf 3959857203) (lf 14027366537) (lf 59930162520101)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 66524279119913) (lf 4058707078566841499718) (lf 1925227))) (node (node (node (lf 630789) (lf 508967238281003088) (lf 630789) (lf 630789)) (node (lf 15503515811) (lf 14630920282) (lf 15503515811) (lf 15503515811)) (lf 139100906021045) (lf 16711884953)) (node (node (lf 46731190542357) (lf 7449862207) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 125358553464916) (lf 15906250925) (lf 15906250925)) (lf 6644342851) (lf 6376087631)) (node (node (lf 102815008792731) (lf 3309867) (lf 102815008792731) (lf 102815008792731)) (lf 33538930286643) (lf 12175328513094859710530) (lf 1062977070778040484)) (node (node (lf 10805813401) (lf 12080685108) (lf 10805813401) (lf 10805813401)) (lf 106115288703145) (lf 1712335) (lf 9224444023324234498250))) (node (node (node (lf 385041) (lf 2056371) (lf 385041) (lf 385041)) (node (lf 3837174995301750308872) (lf 105563317338136) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1564735) (lf 121510733439131)) (node (node (lf 7822122132367603810436) (lf 3227907) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 14832771233)) (node (node (lf 2214830101) (lf 3350935) (lf 2214830101) (lf 2214830101)) (lf 103915996995733) (lf 1679437) (lf 135805324288167)) (node (node (lf 11476967587) (lf 1089648) (lf 11476967587) (lf 11476967587)) (lf 34638576115755) (lf 14698569875) (lf 68727060930661))))) (node (node (node (node (node (lf 286727) (lf 68726792429645) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 139271) (lf 15235080355) (lf 15235080355)) (lf 279256166205636634) (lf 46734814781461)) (node (node (lf 9961593105864873607174) (lf 16712130791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168319113) (lf 128653061865496) (lf 101716168319113) (lf 101716168319113)) (lf 4228341791) (lf 138003676356811)) (node (node (lf 1677910035) (lf 3350935) (lf 1677910035) (lf 1677910035)) (node (lf 12819226795) (lf 15704391786) (lf 12819226795) (lf 12819226795)) (lf 13758931139) (lf 1153043565163249824)) (node (node (lf 6241624093) (lf 3342661) (lf 6241624093) (lf 6241624093)) (lf 6936804533563976614036) (lf 5436448837) (lf 9076870068535266394278))) (node (node (node (lf 73733) (lf 9298226494919463764140) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 14630469639) (lf 125905424130211) (lf 125905424130211)) (lf 9224227823600260169882) (lf 972894631594852500)) (node (node (lf 1187977) (lf 16980599019) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 105565196386356) (lf 102815948431523) (lf 102815948431523)) (lf 292768064666533936) (lf 68725718556749)) (node (node (lf 3246879172297385738248) (lf 3326223) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 91882494649641645491191824) (lf 15503777987) (lf 15772459235)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (lf 855785096216887446) (lf 8707854109071898132676) (lf 136904835916005))) (node (node (node (lf 1630343) (lf 7449927759) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 11274616849) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 68723570810925) (lf 8120901657)) (node (node (lf 14161191059) (lf 139105067180221) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 141300197630113) (lf 16980353237)) (node (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11289668610479358230546) (lf 972891882010476680) (lf 486445941139456036)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279021593) (lf 13893198023) (lf 58830516477995))) (node (node (node (lf 1286289) (lf 508966138500743216) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 15704342545) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472885) (lf 51133398278171)) (node (node (lf 86321931657363) (lf 7382745150) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 14967070879)) (node (node (lf 102815008776339) (lf 3195187) (lf 102815008776339) (lf 102815008776339)) (lf 29140480991253) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 2617548835) (lf 14227767301) (lf 2617548835) (lf 2617548835)) (lf 136901614280857) (lf 5704933443) (lf 9224444022773874507946)))) (node (node (node (node (lf 9518817198302440767492) (lf 110016824868412175078228012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 10200743943) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559979) (lf 414379549934632980)) (node (node (lf 1302663) (lf 66527500640313) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405471) (lf 9224371956933029675210)) (node (node (lf 10268893331) (lf 3326217) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 16912449648) (lf 16040583343) (lf 16040583343)) (lf 125907840311491) (lf 1859683)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (lf 846776247694688404) (lf 7315497029) (lf 9076870067985174806694))) (node (node (node (lf 1122437) (lf 7584211051) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026781) (lf 6376022087)) (node (node (lf 1204243) (lf 16846250171) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421881) (lf 12839492372788972978204)) (node (node (lf 84122774184073) (lf 3211543) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783081) (lf 14027382981) (lf 15504007363)) (node (node (lf 6375596055) (lf 3342691) (lf 6375596055) (lf 6375596055)) (lf 1107989974287171734) (lf 7449747535) (lf 136904835915945))) (node (node (node (lf 11342651529) (lf 131407411994799) (lf 11342651529) (lf 11342651529)) (node (lf 11342766243) (lf 12482723857) (lf 11342766243) (lf 11342766243)) (lf 95509714816837451367415836) (lf 16711885013)) (node (node (lf 7748434236364146507923) (lf 139104127525053) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 139103053717709)) (node (node (lf 32437539397651) (lf 3227943) (lf 32437539397651) (lf 32437539397651)) (lf 12148170899) (lf 1044953874766004360) (lf 128108474425541)) (node (node (lf 10625473221738958618640) (lf 1089553) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16711622837) (lf 16040714439) (lf 486447590205374506))) (node (node (node (lf 1417349) (lf 6577340466) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 16643981329) (lf 26940786647049) (lf 26940786647049)) (lf 139100905971869) (lf 414381199000682522)) (node (node (lf 117108525670547) (lf 17249050817) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 14630649946) (lf 7449485359) (lf 7449485359)) (lf 14161600707) (lf 14967054545)) (node (node (lf 837756402579759250) (lf 3277117) (lf 837756402579759250) (lf 837756402579759250)) (lf 270246767524986916) (lf 129206509461699) (lf 468430992672604198)) (node (node (lf 2886000675) (lf 15301640197) (lf 2886000675) (lf 2886000675)) (lf 136901614182553) (lf 679955) (lf 62129722712141)))) (node (node (node (node (lf 1204359) (lf 139104127639757) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 12080021511) (lf 55528357437477) (lf 55528357437477)) (lf 103916399583387) (lf 119311307530437)) (node (node (lf 1695903) (lf 141303956185273) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 12819325087) (lf 9224362949183415074970)) (node (node (lf 1253401) (lf 3260685) (lf 1253401) (lf 1253401)) (lf 62125695688745) (lf 15369674949) (lf 6778806307)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (lf 16577454265) (lf 14832738507) (lf 57731273498665))) (node (node (node (lf 1105927) (lf 62129856897071) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 917511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860085) (lf 51682952757318)) (node (node (lf 5570207763) (lf 8389492828) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 138550545711156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744825) (lf 16980353243)) (node (node (lf 119307817394327) (lf 3244315) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912512144) (lf 15638143175) (lf 8634112179769926238370)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (lf 35737953542169) (lf 6375989319) (lf 15638241449))) (node (node (node (lf 630801) (lf 131407076245678) (lf 630801) (lf 630801)) (node (lf 15503532199) (lf 14227767313) (lf 15503532199) (lf 15503532199)) (lf 139101174472891) (lf 136903762026649)) (node (node (lf 46731190509587) (lf 9445872513899808129212) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 6376087631)) (node (node (lf 10404368998033204142098) (lf 3195179) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824099) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 10805829785) (lf 11274616837) (lf 10805829785) (lf 10805829785)) (lf 12416524441) (lf 1513254010252525584) (lf 130307900137643))) (node (node (node (lf 1679533) (lf 2023603) (lf 1679533) (lf 1679533)) (node (lf 3837138962656239321096) (lf 92369177608216) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 9298023808194401632412) (lf 138003676373211)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 8338874188302428700867) (lf 17248788697)) (node (node (lf 1946378261) (lf 3244351) (lf 1946378261) (lf 1946378261)) (lf 270246767524872212) (lf 1053955576194228418) (lf 135805726957799)) (node (node (lf 6644129827) (lf 15704342533) (lf 6644129827) (lf 6644129827)) (lf 34638710399019) (lf 14295916739) (lf 59930565189677)))) (node (node (node (node (lf 1597587) (lf 1135037413930598604) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 12885426183) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9224227824150620029098) (lf 121510330671253)) (node (node (lf 139273) (lf 1153058410315055288) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 11275206696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356260897) (lf 68725718605909)) (node (node (lf 48932092846103) (lf 3211535) (lf 48932092846103) (lf 48932092846103)) (lf 62126769446957) (lf 6912794691) (lf 7181459523)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (lf 12819161239) (lf 15906513101) (lf 66528037642341))) (node (node (node (lf 581639) (lf 61030076833871) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 16912449543) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738221977629) (lf 51682550005782)) (node (node (lf 3025491222364862709779) (lf 68726725247036) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 106115557105825) (lf 121510733455517)) (node (node (lf 101715094446217) (lf 3277089) (lf 101715094446217) (lf 101715094446217)) (lf 3557187619) (lf 15638143173) (lf 55531981545509)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 66524279119897) (lf 14027448523) (lf 61030211084363))) (node (node (node (lf 368669) (lf 508967238281003056) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 15301640209) (lf 15503581351) (lf 15503581351)) (lf 139100906021037) (lf 16711884953)) (node (node (lf 46732801155093) (lf 901214) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 126458065109076) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 6376087583)) (node (node (lf 120407194837147) (lf 3178801) (lf 120407194837147) (lf 120407194837147)) (lf 31339638579237) (lf 12175328519692063703115) (lf 1044961022799544484)) (node (node (lf 12953329821) (lf 12482723845) (lf 12953329821) (lf 12953329821)) (lf 106115288703129) (lf 1712333) (lf 9224444023324234498218))) (node (node (node (lf 647185) (lf 1859795) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (lf 4362592315) (lf 138003542139083)) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 17248788641)) (node (node (lf 4093911069) (lf 3178821) (lf 4093911069) (lf 4093911069)) (lf 103916265447589) (lf 5436448843) (lf 128108608413863)) (node (node (lf 12013838499) (lf 16643981317) (lf 12013838499) (lf 12013838499)) (lf 34638576115739) (lf 981901281160872082) (lf 62129722662989))))))
set_option maxRecDepth 524288 in
private def p2472484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5542108933126a117447b88fb1406268c48f88bb010e2e6c3554c0797e6276a602c6d911c5300e015802917e5300641d88e097ff2224015802717fa279c32788a10f221ee413c89d697fb00b40148bf097f723ac5fcc889079e2fde32c889e97eb146403c4bf388820dda5f8c5e30c212fbe4448349079e0eaa5e8c11d034e053402e8059005a00a400088e30c621b6430889eb02ae279c2fa893317a223dc45888a91346277c50186ab17db10c445d426b91aa2344236846f04d52fae286862097d3207403c4be787d622725f2c1fd056d2f8e36a88de97c323c444d4bdf805a00a44ad4bdd87c222725edc8a90d252f663dc8bc097af0d241e483aa97ab1e745e7c02b004e09e25e5c9cb1386238c47085bb17952f1e4f78b9384660e2236bc7950dad20fe36a88e284d7206c03c42498236069c082826b172609223b3c5f5179d129641588e0849304140d3811b023a09ac12489d7178e1d9c1208059139600044e18bc313b60cf44ef8155094a24d42d488fb107d2f1e08281a7023604741358249178e1d9e4458766978f275c1208105005600a45e34bd38ae61a6259ac52716692f363dc889c979300ac0148376849309245c9c9d7048201640018001138611f417b8247129a23ec49a815507fe0fe45c989db06920f2c1d3424993ae090402c80030002270c5e48bcd049227cc4a6888b11f62f0c49a89db067a05525e6cbc9005a00a4436861113ce21ac0a683fb179a21c443a8bd191c61b5436c89eb179f1acc3494bcd80b2272c00089c31786276c19e8155126a23ec470891f179721240434bc9805600a45dd89f311162f1e5e1837313b51d9e3b389f2978b11a403c4bc386920f2c1d64bc187ca22825dfc719107a1daa5dec6c70c412eee4fd8bb9906623825dacbb513dd2ede38886d6976b27140128233071222041a7834d0ebe2e9e285802297431ff44f746d7805a00ac3a4426b8482046c0d3810504d62e844ff8bb50b5209044448059139600044e186d713be05541a88935174e0ec25dac889094a1b5c4ef4baf88fe129a5d0c79104821e743d189f313de222c392878710562e845d78bb385ee23825d8c35506a6008a5d7c9cb0006270c043824b1242253e4de894e97431e744f9888b0f2209043d189ef0e4a1e2c29484a513be01644e5800313860214370824b129623dc49d8ba108fe07425d6c8ed17570f5444e4ba791f611f441fc91f010e0be447046d7972a2e8c4ed44a586a212941d8426b823600ac013827d023a07240d3814d020a27344e280591396000c00089c305d609ac4ef815506a224d447d891f129a021c12585a9173620fc4f589f71162129421382b101361b9c0e344a5939a271424b8495013509ae175826b023a069c4e589c3094a021c48e88f712761b5c19089fa8daf01644e581d0894b069c36b8ba709461294202886b10da0fea5d4c3c907592e9e0d38059139600045cd8157126623dc49d81d08daf0bac02c80030002270c125894d11f624d40ab85eb0dae2e9631b85b911bd2e8e19e8b91805600a41b944038f4e226a200c83911c10db640888a711a509ae0d382f117221004135836d08061d9e3b388e091ff194c44d440382362e7a1fdc5210c6e16ec3b5436d84d6069c1788b9107f6100c20082410236041402c89cb005600a40018001138627cc125888b129a253c47d88ff126a24840ab80870dae2e7c5d089ff172a0db44ed4ba18f221e8c4f787250f0e20ac4744b9f8056009c13e4b999242262e4de898a84d7069c1788b910806100408e805b00b2272c0018001138609ac0ab85eb17322e6c043891f11f6255c1508b9d8e3221ba5cdc5eb0dae148431b4901879224025ccc2f11396000c4e1824b129e23fc49080870dae238a5cbc51d0ed5256e2f286109203119c269426b84d60bc402d89cb0006270c49a893911f6240448f894d12b6021c41f82a0972b0d2444483cf07592e4e015802906d920fe00189c30496148438c883f0ed52e4602d8059000600040aa829f127226dc4ad4b8f867a10dc1b74b8d8b4201e25c5c7110e8d2e26401880500c92e1e231807896df165c5b742e985d20a7a5c2c98f137e25fa5bcc5cf16f12e0e15987e697031c4c3f587ca96ff18443a480d1041a0e3a5bec88711092dee38987f30f912de6187809a89eb13d4398802296ef15cc159802296eb166416b807896e709041054b71855a109a5b7c59911a12db644184150d252dae3958884965b2cb40074b6996ba1a625b3c36f16cb08343b04b6382da1a4a5b0c4ff0e892d7e06c83709683003c10d8b4096bb17f42fd802296b71b0403c4b5988c22ce25abc7df0fce0b8c2cc807896ab270449e4b53923e2d4603288fb12252d3e416876c969b23dc06c8b4b91ea003a5a4c7330ae61f925a3c7330e6a008a5a2c0e11687003c5a0c06511ea26fc4884b3f8f3e1d1a59ec0870bae2cee48e89bf13312ce640c881700f12cde1a5845108412cd6440887716492cce3fe8b31888222e2597c5250ada13da596c08711f2270448f4b2b923e021a594c4eb09ce1f72593c3d702912c9612b878a964703dc3134b218a2e2c7e119875e963b2abc3cc8ab296372b7c3cc8ae29633145c3104b17962e2bec581879316192c5e58b8af50f322be258bc7950f3e2c0258ac16f002201e2589c0310186062c0b7808900f1) (q (ReplayFast.packedGroup 6 0x11fc472498f937e263a23ac4e70b2a146a239c47500e611ca1ccc1fb07320e32630c5f50d25317e1e88c5d84ae0a4a5e2c46b1789316e1e883a898af315c62cc6cb1036234262bcbe918a531560ef86cd0e0d314e46888d30d9a2f12413c5a500f21b344134c518b42146a621cc35103620746214c4f93ea27c4626c7250ebd310e5ad807908d6235261ac8d111a611a45adc6c316b530be1f48c0b83c205225eac65b0e152f3e233838a979b14a43c24bcb8daa2f1e41588de9777142c3af4bb588fa0eaa5aac4c307112c861a4838c92db30441d847738fd21d6a316c04f029113d63218bfc89471b1c28b862a84d70b7c03c411f8e5a1e1202ec8891139016602e89f28003041408f862d13fe00041e383bf078a275c4ed89e300b20d241d98873111627cc6218429176a2f1a02ecbb713dd01665e18bd704ae11f461a40018c5a09ac4ed811f0212000402e888b13e601644e5802b0052009c1b98ba3025621ac0e8893b11ee24744b98bcb09120bdc17d87730c6a237a24fc0870912248c4db897884d7047c316800100ba278c1e4888b13e621dc43989ff17fa279c59089fb020a20cc5dc88df08fa18d41d382410ee1017644589f3005600a4013805d13b60ddc24f812a80bb27fc44589f310e621c44e68029004e00945fe812b13ce2c845db89ef00ba128c50186c704d5128e24f81c911761a6c4fd88331772237c25186d510ca1754384405d93fe222c4f98bb713de21dc27a8a0300ba27ec4eb8bb9079608cc23f838908ba277a27ac49b116623ca24fc49f1775000631689ff0212047c082800109e9259e4e0896c8daf2d544d244f593c600ac0148027004a2ff409589e709ea276c1b98ba30676277c5cd848b07a20ec44eb8241179e2f543c887a313e627bc12e87250a2e1d7c3ad82e1046d13d64f18059139600ac01389c306922f5c1e4847d075a238c47082410dc2074449d88f7123a313404389f305de095c605405d8dae30ba000c11f005600a40138bfd0256279c000837306ee2e8c19d849f0882277c47188e114061b6445589eb13f617d4419882f110a27cc39689f68003047c31689ff17fa279c02e8105138a00944ed8349000227cc4b3847d11c6238436a86d913d617d43598bcd110a1a3c27a80f1187719343124bcd915222c44568a0313be27dc21888b90f8210224b3c34907560ec41e5824113ae2f3c36bc7a513f5000608f862d13fe2ff44f389db069204240828c4d123e23ec4b380010dae11f447188e10c621b6441e886f13d627dc38785f517991b5e1a48c3a8003276c1a48003000221ac1a386d708fe27bc47188e10db220f44f589f70bea22b43938884978f2edc5e34c2f878a00ac0138c2e984716b46114c4d86922f2c23e8c3b87620eac12083cb17aa275a5ffc32f0991249e1a584510711241e0438907124d18b60828bff0c5a30ea61bc889113d30c621b84068c5b30c45f78b950c5a11f41e08c3713ad30c64ed83b70c59300e5d189de97ff041408f8bff1862193c5fe89e697ff23c447589e31406300c4ed8b95079e09045ff4c4b91021f7a624cc1117ad311e0b68698985321b43084bcd915a22125b4c3cf11410fe636a8c2a834f0f643dc88a080bb01740d3814d020a047c5e689ff16d211f461483c7077e0f144eb89db13c60d245eb887110e6222c59b89f313be0fe4621c3b3188627340128bfd13ce2edc4f782330712118c232807908ce14645018761188b1fa445c4c4397fa310a61cc5170eb52da60a68c3913c630a41e383bf13ae276c5b4888b13e601644e58001138623844718849108e1b6408e4b69939a27145eb8bc30922124c1278257013627cc4e2802511c2238c41e86d50db227dc4f588ad0ae22da2621cb2113cd30e60148027078a04aa5e6c05d023e041461c847d17de276c62189e311e22f346144c43876e30a261cc10500ba047c6148c39187730ec5e689e2988320cc61fc7110ed530f6388876e979b0ecc4448117187a276c1dd8bcc987b22241a48b9517de3094248889d0f7230f43d689f2987b2714012876504c200740fd8389071a119432980fc98770ecc44483c1179b2f344eb4c398c5a30a41db83c113b6275c5ca8c3784ae30d65dd89f298671c4441987930ed92e6e2458b9a980f095c3c3462d91e2278a08fc105005600a432086470c5a047c4ff8c3111e223ac47189e3140611f45f78c06986322240158027113e226c1ec83d50f22275c4f18c2f93f60c8413e4c2d909223825dac7910f2a2ed2615c83311bd30a601480270255309e185809a984b0f3c44f4c238b5e237a610c84711bd307e1f0889e96431e443ca879d13de2c844eb4c1d8d8a306e2898620926726fc4994c1991c616ec4704bd18d361a4a08ec08702ae247c08dc9c1126901760d381050236047402e8bd0982f0d4422b8420982b1ff43c98b8a97a301644e5800103a224ec47b891d126605540ab8bd118271b64608c47d11c5303e214837697a317ac4e589c317a21b642428ba5010d303641c88de97a3278c5e8888b179627ca5e8c02b00522f5c4ed833d06e5092637285710d290176124811d0236069c0828bd10946127c02e4c0b84e6275a604c45d08412e6e1a883aa80bb11f40a6805d00b2272c0158029004e00044e1837717fa09cc4ed89d706920f2c1d58871111627cc23f848113be) (ReplayFast.packedGroup 6 0x153c293870b0a3623c452a88a113a2283445b8c630fd229341bd875c8837106c4424d3194d234a453a8d2f94da34b63f68d2b8d3622da694c6b702f10dee1bd822d16bb2d744424d27915a29a2692c6b314b12d1e045806913a228345a34d238fb6109a690c833105e29943968a68968f08245a382b699ff22a44088cfe9a3f0f442694bb193a228345d84d1d8112019c1a88ce386aa05ba66cc72511870d2444246d39a2e29920bccc25015a02a4033806b0d3629740bc8ce30da61c2c46688c311923362671c6c719c531de63b8a6499bb221c66e4cd79056335a68dc7ad1141338e53a8ce31a33298434d8cf914d9345e419876a9a2b1c9c45788849a1f1e9c3c34ce382f2338c03580670da6297436c8d0f11bd344e3d98d0a9a231c9444587849a1f342c3d48a65106629b2673c47d08fe339a671cd0f1192230c4668a5d0d36336636c85eb19b219b4471833b029a11f41ff8ce29a1f05e46128d0d815a02a43854d0b8a2e02b4053854e9a131b6464a4d0791d6226a682c7a90eb52e2639282330f561d7a49ac7eb1225248600e80210bfd05e652e86d902f1247e53487eb11ee244e38987468f8b2484043417994ba17ac3208a09013a273434d866b0cda237c47186370c720bec2dc81ad09be02e4043891f138224d448989910f8a29643638a75116e22ec536817917111f16657860d02ee16040aa855d07fe1f14437490199620f141df8a5512022932681c7b7149134063f688b69917007c0b68c8a99ff220c2b98b4908361a6262fcc5f149133f605480a70c82191c52280f707be052a67dc4371175317e62f8a64984b309404680890d661ba267cc7fd116d33de42b87dc99eb02b405387910f46153c28b8a6099e703dc0a54cf189162942677c82d0e321daa676c351083d33ae10c8b8a99d330442104ce794a233961a8842099c710845284ce18fd21d125cccb99010d337e06f837299bb1eb444d4cdb87a60522633c64918cd3366335886f11be154438787c510561f745344cd7906620bc5328a690e5a1f72668c47f11c5240605580a91201309636a869b011a022466886e90dd61adc33c8c2514ea29544718c63117611f423f8a4d0852294466ac3490841334e00e801f0e6d334604680890cee1ba2661c149148930963768a59184a29c4661869b19a2291432180ab015232bc06f8a4d0792134c2148467117629d2668c6430152029c0a180d1195d333e21488ba984b330c52c869b015a02a4053808d141a019c4e886ed184a333c52281430202007c668889b110e14b42a64cd1815a029c0468a0d00d627443d9851b0f5a14b42a34ccf984a2934666c64518d1332e10c837699930c8413d4cc58a3a151a661c10514b2178c36a8cc3198a29c2661ca590daa1bb466181050bc6332452286450c71332605480a700ce274408783db0202052a663c105198133163218638998704146128a711983190c65f4c259112309265fc5e30c7132f606681709977022450680cb022932e6190885e996f178c3064cb58156029c1ec8c5c996717f40b74cb18cb62912657c5e30c1d32b612e878e995709743c54ca99152329e35b88d4994b20bc651c47f11c132665368c95905e237a649c82311b1322e2bb8698991320bc6354b7f8792134a488c5ed169523ee36a868e91ef193432c8a7111f629243d18219149a084410b820d14d21c4c320806713a229642f18c9b191223dc649838d07120344214860f0cb6291407e83c7015e328c53a84671932295247bca6911f6292410b82110432293432c8a710f46296464d87130bc6322410686411412273404e808d00d6019c4e88ca314ea0f345228c8b0d3632941c78b7f01fa13fc00f80af018e030c007857711ea23dc48880650d42297445486969917326c64a860f09fe322a652ca69041a23ec524821704220864526865914e21e8c3898a590bc6322464d83b3194629d422e8a5110de0d142338a5508520f345228641193232045364c998422085c50489cd013a13fc305800f11ea23dc4888065039a3262651c64114b2326c2f187131412273404e806713a21fcc3a284ff0cb62914645860f0d52019448888f711ea003c05780fd071e10a46474ca188fe12a264fc0d1164132761a6834f0045326e38987f50a021d1264cc4ad04de04aa64bc06713a20e241c8834f01f9325638987450c2a18343fa85e71915324e38985e319121844648c0d10719323e3f988b8991b0f3c1c64c8b9412273404e80d501ba2d0a644c33b10dd321e45488d099031c4c3f5879f0e8923ee47d8a65041a02ac0538257190132160e680db0249320e23e83b091f3270447c4c818f620a3a5a9cb53010d31fe3268a5891f729a43898a6d0fd620b43c9820d0c8202ac05387450eda217c12081e7058a0a2c47d83cb149923ee1318a09139a02ac053809d0eda1dac42e885f0482135c2c3828b076631fc47d88f91226260400780650a060d0406b85e906e2061c3074c7f85d628244a6824698fb1f443e585850ab531ee06d837098f3037c5f84c77907a29a263ac83d0ed931ce1dc833d08560dba638c6d50d2531be488806498db1e7c5364c6b88fa2382634c5e318cf037c3074c6591c211f420f4b4b91ee2d2a631c441117526e606f83708ab3021c4258925135626e214ec299053a19b4335815102a615642a98b4291cb))) (q (q (ReplayFast.packedGroup 6 0xd1a043c925010d245e491808680cb246c0324915922a0192482c91700c9003e482800e9207240c00748fd91fa003a6efc5a500f12e0e39a88af170535fe4578d7e991717f46454c4b915e312a47ac02b11e935663888d589b7b1c9c6de4c85876e32121ccc3530731377645588d49acf011c6b34d6b8f5235aa6b9c3531ae537664458dd89aef222c6bb4d5587a63552604c34b181133664458cd899d71e5c6754c5591de315260bc8ab182d0c9e0518326864b028c192432981460ca20e8c0a103a1073e05081ce81cb00a4072432381460c8a10ec02b043908860158220843f00ac10f410b8076042a123c03d048d092e01e824a8a4700fc2914505805a1412281c02d0a05175e05285d68097009c025404d804e0132071c02901c52db643e8b6c9b1b0b4c6c64d9791da365a6edc3e1124d32d60558dda98a31ebc65a452d806a314219cc0470a5903ee01880fa81ff00c407f40fd806203f2080c03102010cce0558332866f02ac19b42e981560ce20f1c0a903c501460208050857b0af41744b79808e2de208ac0430229040e0188102866b02ac19a423f806608fa130c04504c12d264568b488a3700d428d423d806608f211cc033047108ee019823a846f00cc11b4d8f8062363a6a3c5951a8d11d601a847492871ed445048f58e221c6c38e800f043e23d44df89429bb70b4419a4dd986a235da6ebc07708f5375636c88e89ba720bc4704dd18ae21a3a6e7c5d90a8d329e22b8ca6874b122c1d24d979156365a6e6c5710e5a21343ee4dcb906631aa6e4c04f0295371e5f1868e9b8b1f543ae4dc38db2237a5f3c87117cd370636c8ada9b7f14543b14dbd90261f742ca875a9b7706fc2104db99672234a6dbc2ab083d36d60c288ba923b24740434db38aca1f726d8c2d7056d36be22488ba9b5b036c22483709b5706141b8491980ca26ac48c4da98db217ac31b4da790d21d126d2c8830841368e3f487609b431fb445c4d9f83be133a6cec71115b923e647c800e9897312c20f4d9b89b601942818915130726f44c14d998562107a623c20d188d26064e089809b2f115c4694d958fd62b826c7c0c3031604026c6c1fd0479362634d88d89b0b0814101841e9af3013c2a74d2d85a6107a623c7e90ec52e9e2ef870496ef20f446f4b3b9676021a451c2b3083d0e96451888b11122b9458d83d1074a0e9c12782531146222c56f887110ea36141d38241144a29643b688df0ee21b5436c851d15b62ddc04d81d902d6071a5bbc71915c228944f48d8d0ae2311c0114b5d809e30ba1d2c8a311122b944458b1b15c62ddc1d288a311162b7c438887516ba20cc5128a5913d2237c36a86d915b6310c5d38d2d15cd2dde56e8ae31146222c56f887110ea2d744198351144a27a446f86d50db22b6c5d381bb16ee109c5708bd1852e2e025d3c351144a04545e880c9182e2b9a5aec3a507a227a4087804f03c2196c2668d8f02950e9657188a3074a04141e8888b15be21c443a8351144a27a44198b5d15ba35e446f86d50db22b6c4778ae71b1214745d38bd11a5b06ec5bb86931a5a2b825e8ca2514b2365408a8ae101922f446804ba78cb62e9a5bbc35116ed365608a80c9084e1a64158857101352e9e3db810f009e0a442a58227174d36266c4876a9af32e4c45183a511122b9443883d106a227a4320864714fe1edc08781e1009e0a4c0a584c10202062c2104b5d9146222c56f883307a21c4446f88ef18822b9c31787fd10de1d1c45c820d06c6249c55448a387a22d745728d790f22365432c88a29b2b2d744788ae49af30f445ae8ae511e2364c6bc8ae29b271ed444e4d7986a20f441d4824104ae2b7c6bc8adc9b231ff442f4d8f88a211540804d8d8e1e1c4438c8add15c2142c2b784f69b1717ac56d4d8990d218ea5aec35107a20ea45ae82571b0f2b7c6c2c83315c52d761e883510752095c56f824f16362d725c9c3d106a211445c94b5d86a20ea41208a2513d2237c36c8adb0eda1c3c5ae4b7782d6044c2138b770d31360e28a875a9b0304141d34d7f884e107c0c68b5690431fa4433481f903e01dc4104d7d8e8e1d2c38a85029af722b43ef4d798e2220cc3b64d7784ae0ea26bac7a1197135ce12e83b09ae301d403988229adf17d435e88d518c235b634782e3031a2dbc03c4d6b8e4a0ebe294878a874f0ebc43b83a6980f222c6034d698dc6238a655c731111632aa65ec351110a107c212849719792d764588b5c9acf125c5bc4d658da21b3c03c4d638d961b3403c4d618b5618da6afc4bd09660ea26aec07500ee11c26adc1c5093135663ca876e9aaf0e341c4819701f9355624981110755354e561843115a5354601a875e9a9f089c3ae4c27808a309a6a6c031006a189a6a5c6930d2a13cc2bb4d498e221c4c57f491d937e24726a3c4e70aed351601880350c5134666948d1914e9350e3fe8a6c9a83021c0858923136e24c269fc33d06dd0dee694837a9a7b30ac5364d3b8fe622da69cc7e9116d34de1908866998b02b40538cc49a6b1e4c3a24d3387061d7a1bdca75184a02b4054837b0cb21c2a1bdc37b015a029c506808d0d361bdc5368d3319f22982699c7b30a9e1534285852c9a630d441d84c9d93a2283464e4d138ca6344a1bdc7ad1a621cb40bc88ad110e309405680a9014e2744035869b0d6e1acc53a86590a9a) (ReplayFast.packedGroup 6 0x31ba780c0e106e93bfe08586e10c712e963708ba49dfb16e431b4efb8dc2308277cc3bd067a10dc67d88b91d0634fc75283710b22083c06c860518de245447e886f1266249438f81571def0a8420544fb923a13ec5954e8d91521af446888d50bea3a346b64ef5910e1e3a779c50116a53bc63898ab09ddf2acc4198aae9ddb2ac44178ab29dd703740954ee98e4a1d72773c0dd01aa13ee63784fb11f13b9638b871511f13b8e38b824a9dc332bc76fc58d0c213b762f1886e8bd3179c2f488f89db70c4c2684ed98e4e1d7276bcb0f17722c1276ac2030569389e2438e269da7038406c8c6f122a2d2c4868243009609e2768c90d00953b3e04f80a304f90be617782f904e93b3645489c71412310c5154ecb9152273c04e8c4314bd3b2626e886e9d8f22a45008a7118862bea762c60f0c2a39fc2808c6e9d8705342034ec18bd2036430744fb8bce13ec3064ebf89f21d8275ec42911a93aee2f0886e986b22a461a4eb98ed213845cc4eb7820a32fa75ac72d1af53ace4198ad09d632b4c64a8ad49d5f39f44198ad49d5b2be44178af69d572b4c4178ad49d53090463a4ea78e6a0aa46bd4ea5867a10d4751c0e106e13a8600d801700893a7e3e585850fa139a63af875b03f639a274ec11b12aa0a8420580b302ad3a6e39388150ec13a6628b86289cf708643888ceb109239ea64cc811193229a274bcaf7192a2be274ac2191a7d3a4e10c874a9d1b11ac5e28b6f0b461a5c74686289d232c3c4198b04823b0bd408e4d6d915223544688d6d0d253a3e2e48d469adf22a435e88d511a20b8c2fa8d451ade3a2c0cb807916de1a5c746c0c31c093a2e2fa86bd0ca61892744c7a918993a1e42288e09d0b13e43084e83877a398e19e8e629d030dcc303c8690c0e1d2273fc5e70bd22d2a73ecacf0f4e2b42738ce7110de17ce2f988fc9cf71d24595858f16a139e64f28a5515a6229c46988d50da22ce273bccd1152539d624388e29ce7298c5178b529ce31c7c2f8886e9cdf09141218b2c84e331cc13884a69cdb08343b14e6b8ebe1d6c734c2e1046d399e5508e591619399619084a69cc710cc730c21506dd397e13e827b03ce092a72ecae1192a2b8a72dc29d0809396619083b5094d2eae4448baa9caf1e9c4438baa9cab27d45328ad118a62bfa729c7250f4e221c3c24e51931a148a727c7250eb539363928c389c970c5c4324e49890e12145a94e4791020eaa722ca0114e2314c5844e31911238c2721ccdd15a13906444889f07aa0f6c53e4e3f9112195c7184e3d820a0eaa71dc153168538b632b8e2c9c7324ac48a4e3787aa305a5ccc03f090a237c2dc8b990a45314e4538e2b0da21b3c59c8c529c6b297400d8017003226aa719c505001e261a718c3db113d38be19e886e9c5b0fb444f4e239c460552715c8a711a223542358b389c531c742914e27890a3502712c5010c19264e47e89929c47046c5954e219c420f0c1dc8a8e9c432a4c1de8aa6981310ac6044e1f854a1f8a70ec5c30b9a153270dc2b31afd386607c84650715385e0df81709c2b14643b04e1386120c341054e1184b61e3a707c0990b9238363f38a350569382e2e685c909ed38262e6833898eb1c6463a4e07905a1f22702c1bf02dd380e38987449be337c458387f315f135460198d509c0300cc018838c9bff1cd41a688849bfb17dc39988849bf7070c08a4df98a26151a6fbc5090a8d37d63d087a515f537ce1c58391069a08e26f8c7ed0ffa2bda6f7c7330e6a008a6f6c0350a2237826f5c627033218826f4c34f0bf222126f3c33305ba0b443ef4de599f622dc3fe8aac9bc71e1c29b878e9bc3010c02283a69b1b01d40b74d73806600c41c84cb5808e01143c74c8b8fba28d44144a3183fa28c262bc219171d31061c6838b05be08e260bc6531a35302619e83b504320dba520c57309ed28f63298a398f66228251ac7dd05ae1f9a518c2d3046d28b610b8b8a945323bc62b491f8f3e247a512c8b1191528463c98c40804727f40114a0d93d22842505c9e5141928165028a0a938b28044e249c193f227024dfc9dd137d26f64ea89bc936f27d44db49b193e226c24d7c9d9135d26b64f089ac935727b44d54a21911635ca50ec8ab181128662458c168137274404d49a593a226924d0c9cf134101060178040806f271c01b497d804a25f250ac0331b19272617e8cb480a300bc028404b813e012a026c09f0099012e01c804a809b00e4026409b9392026a00dc01b0135006600c809a802f005c04d40239472008a508ca250045283651080229417290401149c5947a008a4e0ca35004526fe50c8022937b284401149b79462008a4d8ca2d004526be50a8022935b287401149ab9452008a4d2ca0d00452686505802281230244011408f811e008a023c047004501160228022808301040114037806e008a4bec9c50045024e04980228087010c011406592fa0192007c97d001d25064be894092a725f44a9490f92fa243a043c9ab010d240e4d58902932b26ac4ca4917936e245a482c9b7120926164db898491fb26f447e4991937a26824a3c9bd128d24ae4de892a921b26f4486472393821c8a4b9c9c1136125a64e089a492af27044c849559382255a4a2c9c1128924a64e08928929726fc4b94925937e2552491c9bf12951c8e4d68722923726bc391434792d2)) (q (ReplayFast.packedGroup 6 0x3c48d4e5589360cf432686c71caa3ae476882191d2a0dcc2148ee181a2235443d86249da32bdc4f88a6118a53ae628b8b190e4a1ea46268e6b10ea07ec3c34e67961a2c3c73388e29c9b1b1c28b8e4d0c56206c40e80f500f1399e4fe8a6d08fa399c54481e10cb60f4c2668469178a358c2ef870c9ccf121c535833d07e6191c46f8e290c6e3ae44374e2993fa29b42f185eb15c63a3457746ad9dc61ab4479827109470ef41da8ad684e3128c7148ee111c21b6437086e3094638a477086d5067a0fcc415882f106620ec79d87c3067a2e4473382711ee2294c50f8acb03e71f1476881f29e773cec7a64ee188fe2b5c1de87a51d0611fc50f8a5313c61b5419e83f30db2389c7708acc9c53128c71486d511c220ac41788330db23d2a7b8c42b1cc93d2e1dd833d07e63d2c7a687c31ee23e4406f842b06e608645674f719596302456e4f4d959a30245744f4b87760cf41f98f3b0d6e22a43e18f411f2210a42158f4b15a53d065708f6515bd3cee5768f6515d538a61dd847f15ae1e947418c7b08fe287c52989e30daa0cf41f986e10c8e1b647148acd18d23b8656587c38c9a3d32251c33d161a28dc5358ad5077a11fc21584a306e2101c2028c1911c212a40be81ab05ea1f0a251cb0d077a2b542158e9515f20cf41b88f9101a22b8c32684a28d5b23bc5888b0f0f4a0dae7dc8c1911c220bc41d86ad151a196c5858e83077a280c5398a3f0daa0cf437186d90f8a2cac579890d12aa22b402581f315ce1acc7a98c6115fa053410c8f3b081907ce595895502363a0c1de833d0bc63a94321811d10de2d44770833d06d6036413c815703e63d02356c3bd18f61e945018a73147e0cf437186470db2241c59589a91ee23ecc57e8fb70b1a31e43564fbb81be18427dccfb9151a0f4c32d81e111ba11f474187a5077a280c5398a3f0daa1b645798e2715ce1acc7a9870515fa175474a886508520c4c2644e278dc20cf475286431c523b047134fb99d061e941de8a0314e628fc19e8c7b0dc23cdc7148e491f662bf47dbc6470db22bcc6348ae71f6b19347a9c6b30bea2c62771cee311c509c61de87a504e1399e56b842b1ccd09c6586827115a93b8e23f8485090e0cf446f882b1ea62b6456b8e2115aa278c5298a1f0f4a3254419883915a62b4479b87c51eca24344a78acf1d06086474a84351c923ecc3ff804b0e8e3b8c13c4f5391be20ac242848708fa0cf44778a3f14e62c4458783bd0f4a3254419883916162c1479b87c50e5a222c486894f03f22a3402581e10cb60f4c72f8313099210a474a837115fa03443d481450f0e1e14087825d0a4e28120fcc7a5077a280c5398a3f067a3dc47d98afd0f521e1c3c282410a3a0ef419e86470c6e18f44348f53041e07e41fb836e9f6708643ff83730e8e034c7724fb1887622ea7a8c3531ea13ebe4c189149f5b10e47d5c80511713ea63fd88b89f4f1c74121876c9ecb1cb445388110f523d943ef4fa593022d4410b8d7c9f471ea47264fa1921a245275fc20d1d7d3e7e2f2860c9f3b17d435e86249eaf229c7a547c39eae073a0fbc1f70f853e6e2eb88629f331b847244f978cbe28e2794c91912ba10dc19e8f289bdb1c9c2fa88ad0c4a188444280eb06a637b27cac32310cd3e4e3d9875c9f230eec4dc4f87981a3922794cb8f1e523e1a7c7c5ed0c6d3e3618e880510bd3e2e014802b06e93e2644488a09d6b0a5c415883b0542257448c8a671d6a298a7c3c40b041e0a827c2c80916a13e0e2f5886e9f030fb47bfc8871a353df61d38f7b848230ca7bcc5e30c6d3dde3d9875e9eeb0f6c68dc65f1a353dce6688ad89ee30eec63d8e6316a13dbe2158e589c6f221c71b4f6d9c0a1a5a60bc887182d3c6619e84331e313dae3298b189ed3171c2bb4f599eb21a3a7b3c76114621f927b2ca310eb916f62fe8355110915565a88c6f16562d2c41c85550b793d8e584871315f509c621582709ec30d4c7afc73511092dae1a98b6a9ebb13842914f5b8a4618fa7acc1bf0d2d3d5e48b893e9eab04140934f53820e23e42f6886f09c218da7a8c25907513d3e0c580c301f53d362fa88a90d7a3514310862518c21a3c068818b018605bc273859506e2025c04484290aee2ce446c4f49867a3d227a3c7170e2a16445a1411d867a0dc4203840501b206ac08e4e299e6e3d1c2c48b509c4f12142438e2709f61f14006898b0bc618ec714886e9e97204446c4f49886a36aa7a3c8dd1e6e21747a2c59116a13d0e595895505413d06150840c9e7f083c1b94f3d90221d8279dc2a103de09e263dc33d086a31ea79cc43911720b0c2024e4b9076392a79bc487090a2caa79ac65516313cce5268017003600644df4f318b72389a797c4070cca238a796c51718993cae38887970e913ca60d48f04816f02cc05b840b10de0bcc3e14f278236055a792c33d086e33ec45c85911cc63c8c0bd84069e471aac48289a69e43164435589a91cc6019278fc019135d3c7600c89c49c7338e40724f1b907a2c0a78cc21506e930de1ea8c369e2f0f5478ac88914791f0e3e182a09e2700a40138001024d3c4650f8a23141e22247164f0f8a2e1d8a786c5170c4d3c2e05b80b10c713a661b880d11d313c263968786817317bc05c86389e0f14443104f05867a398c1b88905016624e40ab4f03923a33ec35386a91cc6) (ReplayFast.packedGroup 6 0x3d24401885b122a39244a780391cbd054e7148f3102a60ef41dd8a8b03c2238c0a983bd14de28ec4ff864b15ca3c6646f8839132333ec7d687238d521a9c724464b82a60ef41dd8a8b14de28ec4ff83b3086e0cf4300872315e217ac242848711be20e43e289911e3203440a281050c9618e278ccf1919f6216635186a51c911c8e1de8edb01a20dd410c8f5315f5054e0a988e3016f3ee47a585eb016e155652b84e18d3e33ea05bcb8f041e398c62b88df10723cdc4aa8833192a1214243833d086e0dc45c8886f19f622e439184e11e921a8c42c80b70aa93d2e24284871f72237c64a8f4b106624a27dcc03f1476288c74ec6431ef124a65c7820f1cc624a41258e9d12993d2e46f8839192a12142438b8f041e398c79b8e9d867a10dc1b88cfb1e923a720a9c437067a0dc40688edb11c612145c7820f1cc60cf421b83710c02237c64a883310723ee47a585eb02a6253412589291e6e00fc01d863e9253027c0518a6f0f4a09ea0a9c92912aa0a84205815302a203927a5cb8f041e398c19e843706e23d2c7a48cfa9f73237c41c8c95171e083c731833d086e0dc46d68f4b067a36b441c8833086e398c5c88c5719f622e435187e91f7228ac52f8e489f73398c2428487067a2e447d18e729e9712142438a2714b63a7479b4f31961a0ef45358a37086e0cf47a58ae30c86178c1b88f91197e3c2c31b88e31e62237a7a5c3bd086e3a5457c833d06e2034428b862b1c871a6c67d4e2983e6390c5518e290cb21b5447583f31f6e3d2c36c8a969f6f23ac61b4e7783c21c1a714ca9f1c5239da7b9c3b713713dc647586c70c56189438688750a76226a714c8eb13b229244f68e289ecb178c54a4e4383e6390c7228f65161e3dc456c4f658cb23d9447586d507e63d2c7b94fb388fe2ee27b9c6d9159a3dc623f8f6e9ecb0cf456a842b1eca19743278a891f222b8a7b2c8eb0daa0fcc7a58f4d8db22bba7a5c6b711521c1c46888d51e87064c17184709dc32cac79b8c009db717d435986249d9b1e8473c4403910e100a763c83d11c1390e0f98ec71ee619647214ecb8d9a2352721c1f919a223ac46f88331c853b1e72281f29d7b23c461b4e79843224d272ac8df192a20cc57f4e4591e2196461b41f383e62a8c5238a1315422a7c7228a9308fe238c68688e1183220ac4178833153a2a6c72a8f6515313956215833d18e610142038213043606ac7a14e4583e62a8c4778a9f154239547224e679332175a72aca1313b2275c5248a4715460cf41f986e30dc21b6454b89531d1a2a6454a85e30c8621bc6868b2b12d23b9406c8ec10c22140439f8ee30d5d391654f8e2911de276452489ed9c561b344f64e29992a2a72713c039007a28ac6f3c21904f136e605280a310c934362428c0097d3206c5f44c559d9e086452f4c4394ba2bb44fc8952984b06840e84a5d9c8a235e3938811006600d43b0427184e23432356c031006a27a4363862a84e302a40568c250e1907ce35681f3094609c45878ad906d711fc7b84271894609c41b58cd115ad0dae25181f919a21e944f18a53143e3a0c47188df192a20ac419883915a62b447b28acf1d2a10a421a8e791c922e6456541f999a22b520f9c6ad067a0fcc0fc88d703e62c445388a010daa1b6457886b71d1a3b1c572821914ba196c1b54a5d84321c1c0f0836b95160eec66f41f38f4a07cc1b549ed9c561f0c2348d62930b179419e80d902a602fa3e1c8a71b7107ce1de833d17221e9436a86d90f86178c321886f03e608645cc87150e2e3b3c72a891b807e00ec31d41f3877a0cf42f1886f1d4a190c36c891b130a07cc7668a2683e70ef4741833d17221e947138dd303e526167658a5a83e71b6437086e3077a3a0c19e8b910f4a389c470883b03e5246e2f180df18d2184426e858d0a0a1abc4c289a68f870ef419e83f312361f0c56d8add0d6e22a475e8e948f87193436387c30e062ba44f68a5d0bbe08645e28ee106e5246e48d8a5913d22b6c4a9c8a91885246e32686c70f86315458c89ed14ba21ec51448d7961a2c3c1de89fd14da29ac4fd8a37067a0fcc36c8e2915de1adc4548e8d18862b8c57c82190f463a5421488d710de1fa438a87171d26140472a41f98d5a399c48d8a3f14e62c441de87a511c6237c64a847d090e1214415883310722c2c3e28b2b160a24344a7888b0e5a07e4546804b03c20f4c76d8e5e9237246c4a98a8b03c229c450088e311be325423e882b10662c241e984cd1606229c39684d108d62d5c17e8de69e83175c032899e9e7719c4335815302a21a745a14f018baa1c32771c33d086a3c0272ac33d1cc63a941b98b4d969a31ba5ccc5010ffe3a4a4a9c33d077a1e9447188df192a11f44158833107239544a98b989c8b229c1b6846b14512e661de8a7f1e82078456e83d31d2a10a4266495391c6121424385e30c8621bc31b84e10a462e644c6809f0146254c72f491b9236391446f4edf8e263b463f587449c8b0eec19e882b105e20cc7228b0916062b947b280df15f63ae610c837292370eec3d288e311be325441588331072395476883bb18f60cf45c88e630c8e246c75c4ed1877631ec19e8b911cc60864767837301be288c79b8fb31c913ae65158add14be037c63485e31dbe392248dc3bb17221ce47a080df0bc632fc1b9861110de00ec083820f09ba)))) (q (q (q (ReplayFast.packedGroup 6 0x3dde440803500663dda7ffc7e90ffa1d844f84ffd91da197c61b4ffb8b921a5a7fcc031005e075408881409fef11b446a88db10fa0b841c44ddf90ee21c41c5838911a6235407982e11bbd244e10d89129feb205440980789fe703dc1c54ff188520e3a7f7c4ef0b820ce27f6c51f0a422cb27f5c46d08de01e25c6c8d311a211b42378b8c84d7234c468875d033609aa7f4cd6f0d7a2354468845f08c2168c03c4fe788fa10827f2c5e30c8a3eea7f1c4e506713f8616b84249fbf21c443b8421084e0b5423d4fdd88420b542134fdb83661c12178c2f103de0a7a7ecccd5084a0c1c6d84fd784661d727eac3210f4a2192757c70f10fe3abc3a24fd38f42380a7d2c5d71f4a266a7e8c445039a12b27e7c8b9116e111422185891e813f363a38f7190d60dba25dc6c711a223541718f7100f2167c381870d097606e60dc81e29ee3064c0cb8f709f9716042814fc9846620544098389071a065c03c4b4184262d027e3c4471f8b202445c4fc38e2e0cfc4374fbd8e221e4c4198fbd0ed53f061e783a89f7f00fc7df4fbd9066237c2db803f11c23ef40d887930e221ff46dc885d123a26643a285b70b0e175a7dfcb511ea53ef617b8c329f7310dc1b84f8b87be249a7c3c72f0e6227027a9c5b71e9706c45954f3184ae0f641484f2f81a60d041b84bf58c4a189c0cd8bf4970f38645c34f298f6e013c2a54b4f8e322d3a706c87d11023832792c6d50e053c6600c801b00853c460f0814a9e071b746104ef7867a3e4209fc3bd1d2904be28b8b190c5621d4441813f025e0eaa770c031006a18aa75ac64f186d3abe27c86209cc71c4c4374e578dba237a720c2190f46244a714c6d915d137b62f2866c974707841d580c101f52e4636c8af2925303441b845558d8e1acc57941f99c52001c52389d714262a7c0fc8555125126461b584048aab10dc19e8cfb1f5a238c35386a916a21552494ca1313ae291c49488e28aab101c6868c1903562caa1b5c1e9057e0a820fcc47f1526391454f81f906d619342aa8a9486d70dac54f464b8f3e2a621b5c36b0aab284c4eb8a4713210dae54a8a1313ae291c21b8cfb11723eb440187fd0aaa2a64352864a83f32a8454f8a1313ae291c1b581f9077e196c53b436b953e0dac5098a4713ae3c6230bc1ed043d0dae54a8aa1153e0dac1df8a77076610dc67d88b91f5a1ff43f68a99153a185c46f464b9ea62a5a30bc69b08fa284c4eb8a47106620e454d8859111637b454b436b9426275c52381f9886e33ec45c8fad11be200c41c8f491c91001e71480b70c9607e430b8659000e0ed475a8f03000e0ed45c883b307760dac67d8fad0d4e1aa45a886e30dc23b821b5c43711c23c144198e4106d6395a494c437067a33ec45c8fad1dee101c401817b1e450dae4448e2d1d5e2282003c36b1cc62e8c67d86a91f5a1a9c48c895d086e22e43f6833d1252101468680070541398e5d18f1106d7315c52f8bb914c6100c478836b14a5185e32c864b03f2398c30b4f2196a2308c4cd85d69cc711fc7818b911d6a264230bc47f03f2192c73183bb0c2e294c5218f2514ad185e21b86171e0b1ff445c461788fe0eec78283b31c8211fc30b8eb50daa10dc67d88b91f5a1a6c40187ed0aaa1a947908f2911e239da794c47f08fa2b3c56988891bd9398e3258e6303f13c8675e8acc9cc711fc7818b911d6a10dc67d88b91f5a200c7a485549c5b23c47164e4194fa23c472046179d7a2b2a2aacf230dba39220fcc64b13f629ac30b85550cba193c5448ae3077607e22aaca6b13f63c842aa81f9886e33ec45c86a70d52398c48c89b303f2315c40541f9867a07e2790cae31e420ed41dd8ad515123c964788e3e9e4329ac4fd8f118db23c9230bc6590c2d192e32c864a9caf2b745658adf11e2395a325c64b11c53be63fe88668c973be43254f05943e23c47884ef9886e22e43fe8ef919a230ac44483bb0766390445088f11cf93be66688ef91e073af45294ef9886e22e44018cfb1f5a334475a8b911e923e1a75acebd13c52e4675e8a1e8c97185c4714555876a155230bc47f0aab3af456a415385b60cca05bce29016e054c2aa864b0db2185c2aa8b9114de28ec4ff8eb513231b844c84eb58c9a2b92325c6d902a6155437186e115e229bc51d89ff086e33ec45c8fad10061ff457d864b0d523ad277bc6df0dba33ec7d686a30d4a3ad65a88ee09d33034476d4b9194de28ec4ff8f25125310dc19e84071a1a30640d58f028f831ff442e464b9ea62b922aac437067a0ef43d28cfb11723eb47c5836f1a1a3d243f488030fda083c2aa8405080e238479781ab10663c1475a8a5a8aab3d2419e84371f1623746dc8c6f1e5224943328ef682a710dc19e8b0d146e27ec53583bd1d2a3a0c67d88b91e92164448c89b31016054c0fcc4050f8223820a9ccfb086e22e42c883bd1e92121c2428e490dba3be479040b79c5207e40a98b9111c6155405b86178776196c54540b78c9a02da2aac437067a0ef474a8e831f162e3c1068cfb1172238c46f8c951a1a1a6c7a487e91006121c41988390c9639cc5338a5f12521cb42aa87610c2e3a625c8c437161a28dc4fd8a6b077a3a547418cfb1172238c46f8f490b22392448c88431366202a0fcc4a303f2334456b8a5311c6237c325c8391066398c19e8b91090a10dc3d28cfb1172) (ReplayFast.packedGroup 6 0xe3a2f4c7ed0ffa3ffc4e0872713e1048e4e789c7004a1dbc3b685b916562d442808f2b0e8a08442c885e90c1a048c309509d8d3e22ea84dc5350e0942662f2869f0c1d398621e8e60a12f0b1425350958562109a849c947043d42465dc89b6a11f0c143ef508d8882129a751c43f1d45422e45588d89e8f273c4e38025196e1d2c7a38748a1131ebc45050878c9a3b82842c8f91ea5420e22089b8917f1ff445f5081802a004c008907f8f5a35ca1f6c65f07d941f64178b80a0f710a434d88baa0f3210c48e502d806a00cc3c8879d205925fe4bf89090096037c28150779846175a83ac8071d2641ce2c688b6a0e302cc0aa506f860a0ada836c4471f553e562c48f94a0d7191c31d506987d23c42833c7270ec141963b188250e4e1d7a825c9e901be19248255063806a00c435e90618bea18a282fc04d0255417606f8649139e00946338611030e16344b7c44d120a25ba81ac5e52069416e39f886e83e70054009801103e626fa356c011002a004c50686510d5941663d58c4c87db0fb47885057802a004c0088a0d0c9e1ab282ac80720a71a9c45b44af871a12bc1c7505189b2156a827c4b50e0d40e62fa8d44889724144b7844a989f1e4401a80330f3e1e64627502d989a27d2811c04d024d3fe621488b89cb70504018803308ce0e3a6a8ce0113b92d7e228841e86f30c0c19941af8f62301a0a0c015002600441bc89c5069226fc7fc887d06762d7c4f481af205a408c46a8429028226f44e8c3bf13710506008801500263fe41a8834900de01b443e81af205a408c46a847111a21fa45af89e91aa2008c1bc89c5006200bc1e981e1028204141ce8cc109a21b5481c49858c8627120d7cb5f13d2004400a801306f227143218011002a004c8118b5f13d23fe435b89ab0bca1a6c30689d113aa0cec018802f10de413c08281af14160f4c0f08140835f1374008801500260d444f08349137e3fe44c28379138a0cec4e789c700de01b4012849b085631cc23881ed0e7e23e44f8892f06da042c4fc81ad035e396a811cb5f13d20d444f08013002200541a489bf1ff223bc81189e4a09f004400a80131ff21adc4d58b5f13d20de44e2904d8db233024e8cb5f13d200540098011069226fc7fc89d101be412e00a801300221a6c35b89ab2093179430750458c8632ba0bfc4ab02fe129a821c5870b1232da820d03b095206040be8caea077061c0c18caea037104c15a4ff9802200540098a051ff2406a612c127184a04aa81cc70906261754433500f83c2196c3834ff9a08240ec45c498596be27a400a8011002626144de89d1069226fc069900f06a2278443e833b1d820dc434d8429086e10ac5028a0b18e323bc46a4b5f802a00440098349137e0d444f08883006a00c431486c7140a410458ac4371171274600a801300220de44e28883006a00c43208649207126168078015002600441a489bf06a2278419d8883006a00c44c289e508562c5431389d0962b004c0088015069226fc1a889e1130a2794215900f067619444e8cb5f13d1261600a801300220d244df835113c221f444189d100de01b4018802f00e20f4c0f08ff90296050458a86410ca204142f789e901b2261465789ab18e218e2807c011002a004c822864113a201b4037807106a20ecc8078a0b06f227141a489bf077e27547fc8b1513c221f44418031005e0784328814113d20414760898520863302823c25309220e9a822c011002a004c1d9900f14160de44e28349137e0efc4ea8f11806200bc7885043935631c634d8c709aa30054009801100460de44e288810f221e7c6a85041802a004c008802311023ffe01a80331ffd408e2159022a07f086c21e836ea07b11fc80d500f802a004c0088379138a0ee4807503b886e403a81cc627141940de15887dea05740ac45b503590de40ce39f8610a0633a4c10c902f8c160dca816c015002600441bc89c5110600d401886410c4e190c4f4502b90de1cec3064d519aa227c2814c1e109a5409e3d182190e8d40960e281bf0845408e23f8015002600441bc89c507720cec4e789c7004a0dc41b78ea5080a101c47088e31832129c06c81e9058a0bd40d5811d0cca13ea60fc8f1183d408638a87171695406e1a889aca03301bc017803305220a5417f8334a02f0054009801111e227945998022a0270c847bbc83310bd35ce80b802286f33ddc4f8837913f9225638488950e090de60098011002a0d244df901b13d240644de80df1ae60cec1b890130022004c00a8379140a0d244df88770882282c478901f8cb2226a809d013002200540098379203b3ef4502501987b619740098011002a0d244df8379140a21dc450802306a2278480c81f8a037220c6a6c64f1a99404e3d689f49ae70de443b806f00da0ecc80989dd069635cc23b88f10cb2307a809c3b30022004c00a8379140a21dc018802f2026275432e814b114207844f28023076a276480cc7b50f5e27c480bcfbd136d404e0088013002a0edc1dd8a0b13b2404647887b917550de643b88eb17ee21f4475901111aa0de4037806d06a20f5423850118d361b1c4f490132022405632283db13a9404600a801300220f6c80889bca02723ac43b8bf6a02331a4807c34913b940363d68786a0173ef401150098ffa008a803cec10436084c802c0e120071404800c4ff1685)) (q (ReplayFast.packedGroup 6 0x390c50250698bd641a2858c06f002204541cf8095036a0ccc26848a5828200441d483ad0926045209bc011114a13440da8136a0330a4412b8241217226da5fbc9c7004a0d0419f8b4a83e7126c0f9844c8cd3279400a8013002219a44e28bf7004640644d790c121620c842bf89f10f3e00d40178015002600442a485d510ce3f543f5882b1066270408f89f4a16342c44f485e3002a004c0088669138a27945fb8023203226bc2bf89f12182050428e8a110c7627d40828529075642cc85b50c18afe27c401a802f002a004c008888b136e20cc5088fd50a3a17542a450b793c227940098011002a42ec4df842b17ee19a44e2857f13e20fb4017803308fa04fc4ec82950626129a859c497092a026a857c6b711a12fde0a0803100662fdc8574f7b905635ea5fbcbf713f93b4e4e789c7004a184430a886d1cfe16447518c6e92ff15fc4f884ff0a0208644e789c7004a037c4bf8ed3059209f273cc57f13e208644e789c7004a0dcc73080df1da52fde1f680150026004433487910afe27c485889e913ca05045fb89af0f7608641908e791812222c13a89c1135a090439683a9092e125404d884d216d2fde00a801300221e440378035005e00cc5fb89b721663df47bd828b06260cd404c809510660ce408a88650baa196c2a34f7b8afe3dec4f850b3802a00440098bf7136e15fc4f8806f005e00cc8328f7b05152fde0a0806f005e00cc8594669802a004c00888890cd228144758bf68cd3004c0088015217626fc33489e4a02f405c5024bb5820a2ed2858c0150022004c4f290b1140a004c0088015217626fc631869b210d42fe2418b52a16300540098011028200d401890630d8e26ac31485eb10ea40741d5810520d31b6431c501d802200540099063182626aa798cc6314090fb600a801300220ecc1f68a0d1e62271485d89bf203a0ee44f2501d8022005400983ed141a3cc44e283b3217626fc1de89d9077e275432890689e630ecc00a8013002242ec4df90b1137a0eec1db89d914163cc44db80231d6a15fc4f8801500260044476901ca16300c40178e3f0cae052c37f8ee087db004c0088015076642c450090bb137e00c40178033217e0fb44f283b5076e27644ea87b905220e7c32e814687db42fc0098011002a0ecc8588a01217626fc2bf89f100da122c248849313c205bc04d83ed140a10dc67d8c8f0d361a7c4e089ab115a09221f6c013002200541d990bb137e2224476889d0f7226bc1dd83eca17f004c0088015076642c450090bb137e42fc4d783b50776282c1f6c3ed13a942fe8588a0111120ecc0a0857f13e2005400980111aee1ee44db802320323ef450290bd91da227285dc1411c0142e661980229e6300bc01987af1e613df62bf8f7d13e142c61d98141006200540098011006642c45058f11137a0efc85750b1876605040188033216142de4458141075a1e3c082851d216b178c31d50b384ae35dc832828aa1630ee4857c38d13b93c4632d8f10a15b1a3c855c5d10fb942a60d181a511c541961808334991b0f4c08a45e9861609822bfc5e90afe28046468e899112368e32c8d06991b15fc3d98a00826f04dc08a45e98026004400a857f140232344df8889028201bc01a8071006628140118e890bd21e443da87a7135e26dc4198007197226b450583d509160ea4120826101320c34182902d0ec220946d18d150fce109c3468574a05b1c3c3b64c8d828200c40198c8c9d1301bc01a8071006641926d1c06f00e222bc45588248aff15fc4fa8033006a3a22627c06d00221a1470b48d787a60784264457f802a004c008857f135e313c816888d028200d4018802f0066235c4f280230642368c3f487610e1e21cc39389f9105a1fbc432876b0eda17542d5851d048209142a390a908520e3c63583a9076204e41f850a9939e271c25684a703462cf26d1c015002600442bf89af205a235c4f290130045235e46b89fc9aa310a422b8d3f13c1235e00a8013002215fc4d78d51137e126c81689cf138e00d40198833000e2ee446f81b11b46235c244885d12f61fa404387610b6e1c3c3b54da3802a004c008857f135e40b401a803305ee0c5c3b6885f0e1e368a6a8c141006200cc1e4838c989f05041d983bd1aa1235e4e789c711c2308c46f81b1093d15fe00a8013002215fc50583d10046313c3db88d6a14f0764382505986263dda46bc0150022004c82c89b7006a00bc01987630ebe0a543f48727062627e4416885e8b63191c4de457f8026004400a85b1137e0ee42bf4669804617a459845b1828200c401983cb071915fe00a8011002641644db8141006200cc2bf8429071e26fc220843d087e10ac50288d713f21c640118c4f105a1db400a8011002626dc4fc8719139e00943b58bb3214e00340f881ef1d3e1f444378c6f0b62263c011855b0cd23952853c263214e253412350a7939e00944aa8b5105e23a7a2bfc035006615fc3f490a58f6e1d8a63dc2f718f5428e0f881e706dd31ee17584a68aff0054008801320b226dc13189cf005e00940198023189e22e450288d713f220b438c885d10be1f243e5876d06260c6418f81ef0482091c145894f0afe0f5c1e58959122a26f44df8c7b05e1416601a803320b13cf63938f3ca14327740a0803100663fc22f4c015002600442f4509f828200c40198fff88ba) (ReplayFast.packedGroup 6 0x45c1f8838f085215fc4f88015002600444e288750bc227941f684a908fa04646ac863b048209a608283b0823315fc4f88015002600441f68035028200c40198007070e045c1f8838f0852279425481b1095a17844d787970e220fec3b2851d0c6a04a401782690c9a1db474a89e8806b0e1c4f28007002a004c00887bf135604645068d4d006a26fc1f8897f8d5a194417aca051dc2099e34d8c62806b00540098011028200d40188033071e18a4214869b0d8e22ec50241198afe27c42f58015002600444d78797070e2794388800707da273c4e38025048626f408c8219042e08444ee83cf138a0fec4bf82671ab21db428f89d9195e4264350869d140a2d44637909f16562d2c4f082fb05ea390c1a2840493b315fc4f88797139e271c01280d51fda0c5417d827b024212aa133c57f13e2084410b89cf138e009412282671656247473d80dd1dce1a745a841198afe27c400a8013002226bc79584ff0a021e5c3888243137a17ac1c389e507da273c4e3802507f625fc4ec876d1de6046417c8caf16561a845a849d98afe27c44bf85eb002a004c00889af0f2e1c441fd89cf138e0094737810720d125fe084897e8233035406e827904ea0464700897f8db632fa121c57f13e200540098011135e1e5c1c389e50e22001c1f682428f7f15fc4f88015002600444d78797070e2794388800707da35144f4812304870f6c1e689c5137e409c10c8e5b12fe3caa091c57f13e2198400a8013002226bc3cb838713ca1c4400383ed137a39e41e789c50f7e090c3b68123109227641088f1184ea0c844fe41238afe27c41f6838713ca00540098011135e1e5c0038e79079e271433089bd04863bcc388876d0f7e178c1fd8cbf0dc63a540e6884902453bce18d821704e93a562bf89f1002a004c00889af0f2e0e1c4f283ed139e271c01281250252037406a8e01095609d417d82111fd938062bf89f1139e271c012831b062a09bc7798f4684871efc2f1857f13e200540098011135e1e5c38883fb070e27941f682450486276465f8e01039606c4094826909553806122824313b2178c2bf89f10f2e273c4e3802516563fb44b480d5195e184473d81250a02099c0e686af1f0a2e2a4ecc9cf138e00944ec47bf8bc615fc4f88015002600444d787970e220fec4e789c7004a18ec6ac876b0212041c1228e6f165613fc27189570e8a16143df855e805f15fc01a802f1c0139ee2bf89f10bc6184427f87970e22273c4e38025024e04ac0848107039a39bc13c827b042e0c540914e7987da0e1c4f28015002600444d789bf137a037c72d4d458d6635124bfc58f09fe25fc5fb8e789cb715fc4f8821919d63cac1bb8373059e10fc62b4e4388564282700c7bb0a9535ce2228d518d4a22ea62bc57f13e2273c012858f140313fc5fb8c6e8cd31b7c47143878afe27c400a80130022001c1e489bf07a626f44e789c7004a19a447188df05f60e1c4d585eb20d23f0c31b89d98212041c7f643878afe27c400a80130022001c1ea89c509360f244df83d3137a0f444d782190e220fb48138efb0cd23cac2c789cf004a0e1c4ec8109215218f465f81250a3e140c06d8fae8cd300540098011000e0f541e483ed07a20f4c4de849b0dc21b6437189ab070f15fc4f88015002600444e28711137e26bc81382190f2a273c4e3838713b219a43b688e1048a127a334c8330cd127662bf89f1002a004c00882cf1f8e0ddc50280df216d19a64e789c710922cac4b9883d0afe27c410c8f2b0b1e009473d880d0c63112406d8376870f00540098011026f07e44df40078afe27c40a08015002600443348007111638044db89bf0e2204dc23e848b13c20cf4471886f0bc618c47218a0c826f27f409b80150022004c003888b136e15fc4f886691f7a23bc5024137802a00440098007111626dc2bf89f1111227143ca81411c0226fc438866907da00bc0198137140a0e1c4ec8023186620cc7be8241020a0a2c83483131356217c3f490ae870f15fc4f8821919d61fa46a888d2826f00540088013000e222c4db857f13e23ef44fe40078afe27c400380150026004409b8e950f6235ca09bc0070afe27c433483ed028201bc00a8013002226bc0118fbd13ea0e1c50090bb210226fc62b89ad09162e6c1d4825f066623c409b4387802a004c00889af0afe27c401187a1000e1ff41f68141139e00c4012803319f222e42148187070e26fc7e39075204e3a4c032886b0e2a261c8188502914b40e413040b7a1762772003c669002a004c0088a051cb626fc00390bd114a278474a80b7135d3a562bf89f1005e0054009801100664062452c015002600443348007217a27147888b9b143206ec82540078cd2004c00880151cb626fc74a8a010f7223b44d7889f0cbe001c45289ad21622e6a82dd09100453a5633488ef07da3c442bf89f10026004400a8e5b137e0504825849303b20ea426684d10852115c14089e11d2a26ba825c0150022004c4de857f13e219a472d89bf07da412c32689e9022a178c06f8b9b0c22278419e905b06e5412e33480150022004c4de81412186430447780130022005472d89bf0922026c2ee87030d8e412a861c6d51822050400890c1822a0eaa85cc2ff09a13c467888668a16f418c506508f91de32a281cc30d211d390e00a8013002241a44d590632072))) (q (q (ReplayFast.packedGroup 6 0x1b1c77040078afe27c400a801300220fb4003803113aa0f6c1e683d707a627144df89af13ca08643d1802513f21c4c81387f30fee2814356857f13e21d24091860701c2315c437402580220054009857f13e2001c01889d5079a26fc1eb89af04320f4c4f283db138a31cc4d6802f13ea222c3968025072642cc42685290f1d00960088015002615fc4f88007006227541e689bf07ae26bc10c83d313ca0f6c4e283ed18e626b4457802f13ea00d403680250fd23734038806f013501c6457872d109e40da037c03113aa00540088013000e0f4c4f283db138a15fc4f883d7135e0f344df821918e626b4088816b03ae071a012c57f13e21e8c10c89cf138e0054009802500222cc43a3874b140a21ac38b871520c639841b7837313d210fc2808b4c80db004400a80130afe27c4003803113aa0f344df83d7135e08641e989e507b627141f687a318e626b4457802f13ea222c0a0806d00de10840b8811107620904788406f8022005400989ab08521b642bf89f1002a004c0088007006227541ed89c5079a26fc1eb89af07da08641b7886b204e1fa44368377016a26ac1e989e518e626b4457802f13ea1cb44e789c700e2238c46f8483090220ac3ee85510aea19ac33885a9030a388a01ac011002a004c2bf89f1000e00c44ea83cd137e0f5c4d7821907a627941ed89c507da31cc4d688af005e27d4396814100da01c436a80351c2e108446f842910560dbc43590270fd21f742e48574806b1b5400a80130022001c01889d507b627142bf89f1079a26fc1eb89af04320f4c4f283ed0f4631cc4d6802f13ea222c0a0806f00da00d4214847b06ee0dbc831886b13d2409c3a48cc701c2315c1d882411de500d6457872d111605042108c4f110900c6003803513ba0f244f283fb039a072c018909f13c2390c0f983ed002a004c00883cf138a15fc4f883cb135e1e8c01789cf138e009423f8c1911c2129c177890706422cac4dd884b16a2326c003803513ba0f244f28031213e278400a80130022283483189ab0b5f1b6466843fb800e00d44ee83c913ca00c484f89e11c860fb465040338b5e175a018c03513ba050401880331fe200440098015140a0fec45c41f3802a004c0088007006a27742bf89f1079227940f98a0506372024121c443117107ce00a80130022001c01a89dd079626bc1e489e506360fb484f89e11c862eba01ac0150026004401a8a0d03e617fc12189e48bff15fc4f8821b005e27d4445800707da0054009801107aa0f444e289af0f463a0c4d685ff1f8e28122ffc48b028201b40089063143205c40dd83b1048209d418e89fc83e707cc121c011002a004c01a8a0d0486281401789f5111605042ff87bf203a0ec23dfc0110026005408b80350486281424d835b005e27d4003825720ae0fc22ffc011002a004c01a8a0d048628140828011002a004c831906913550e1e0dd811484870fec59841f380220054009857f13e2001c1f68a0b07aa0f444e289af0f4608640f9836f1a7e21ac4d687470fd20bd400980150022282c5028457048507ce1f68015002600440038a0b07aa27142bf89f107a226bc3d18219006a273c012838706e6036c06981f310d21d1c3a4858f1b3507ce00a80130022001c50583d507a20d6c2ff886f0afe27c44e380250e2e1c54481897103e517fe00a80130022001c1ea89c50afe27c41e889af0f4608644e789c7004a0fec3a387170e2a41d45a143fb8afe0bd44f84387885200540098011000e282c1ea89c50afe27c41e889af0f460864435833d0e8e26b43f4824305eb1ff44fe4243802600540088a0b140a22ac47788d2806b15fc4f8800707da0054009801101be00d450583d507a227144d787a304320dcc1bb886b10da0cf43a3860f059e22d482e403581be15fc4f883ed0232037c2f1861101be15fc4f883ed006a086401789f51116126c003835b022e098c1f8850109fe1eb41b989cf002a004c012801110da2fdc3078c6f0d52368c50241238afe27c44e7802506e60ddc436843f0c221404500403587da037c2bf89f104860dcc751821317e2140427f8122805f001c1f6857f13e200540098011070e2794017826307ae0f2c4de89bf006a27a406f811904860dcc00880150026001c01783cb137e0e1c4f283d9138a0f5c4de803513d215fc4f883ed04c6037c08c82431d46420c3ca8711139e271c01282131d8a0bd4769874485eb15fc4f889cf004a140448289a7206a1aba121c0df0afe27c44e7802510da184428084ff17ee2424637804d039a04aa091c9cf138e00946378b511696242c0839022823310f410d8376806b00540098011000e00bc1e589bf070e279484380150026004434d86c71e6100be1c389e5000e00540098011005e0f3c4df8035141a193c82b82f4806b00540088007005e0f6c01a8601024500be01a85e10eca00540098011048626f408c802f0c6d090e00a801300220e1c4f28007079a090c4df897f1419046600a80130022271401a838713ca1d940038141006200cc08b83f1071e10a408c81cb039a0fec017c51d005e19344f48123824617fa1fdc0350bc215fc4f88015002600444d787970e220fec43a838713ca0fb40a089cf138e00946ac863b04820914082810716560ec4737847d094e0c6c1328b5109fa3caa08cc035028200c40198007070e) (ReplayFast.packedGroup 6 0x198436a86430c8e296452285f519fa2d1c5268f7d81ee18925a3ca55011a022405480ad0e0a1ba42fa80ab014e0ee45a38a751f3a188406880eb09f214244d28f47041a086452487b11e9709441474f478e9221ac1b94cfd8c8e29143218a59015602a404e808b011227340468cfd11de3ccc53a8a6d0ffa3f1c47188b9116e11f4214844909923c8c1f4907514913cc62a68fe30a9d2d1e1ad8a55015a02a4044806900ce023445984411662318c647847b0fd21a6c53487050daa1ba446f88e3115a20ac23e847f19ce294468e8689083e05b45a387dc9e333ef45364f11810e25441234ef3986629b25f2c8130a1e1f742e784f6966f122c1e480731dce062c0c88b37083a132445782fd17ca0e22773c3c907153b8623589ce9da70f6444e4ec588ba0d2c20f4eb58fd61f22750c5231312263447c890704220bb413a45e9875a17a41d54e95803e03f2746c8af05661f92730c38d0712065c7304e7b86960e2473cc45908b601e2738c34d0e560e341c4875d0ebe065c2d18e6185c601e272dc4250d121f92726c2ed1801390e3d78bc09c5722dc45d8803087631ba711c87110ee1084213819b05aa01e270dc3e507ce01420f6c2cd06ce0194637886f136a1cf40f6880b0e3e2d2a70bc0510a91380639587608be716940cd80788be317c42f94de18d1e1a4445881b3031205ba6efc34310dd368e338866b035205ec7114d9b914e273c23788d49aff09543c34d6d886e111c244894b18dd35964708c1921520bbc5954d63805a00ac3a54d5791161e1c3c2852704ba011a6a6c065136a202a6a2c73d1ee132d607880f902e132862fa8ffb18c131960658dfa98af291400c801b002e26f2629c88310ea0ea41d681c10229313e2a78fef0a9530d606380fe97ef065c07d4bf5905a2ac25f4c38d018e27b25f3c31f16a52e3626b8f8e800f001c5c64bc5800e3fa25c3c007170d2ebe0038fea9753001c78c4b7f800e2fa25bac0071fe91f0e00387c296b7001c6294b59800e39325abc0071f9109ae003826a969b001c5fa44bb800e12ea5a1c0071ad92d060038c349673001c7504a29800e3a32500c0071c3502460038090811f001c0474043800e010a049c007012501160038044808f001c02349fd800e32d24fcc0071ac927d60038d6293e3001c6bf4953800e254a4f6c0071aad209e003882693d3001c51449e5800e2f124f0c00716b527660038b7480f3001c03c49d5800e2d5a4e7c007167126760038b588c0f066c0c784228967401c65742bd857a194c4e289cf1362181c01142bd800e273c4d886c7096621f44d289d51672267446a88eb057a27124eac8830d8e189443e819711aa273c4d8802311d6181c4e249cf8d8e220c4e3c64d1631181e25982bd000e21dc44180470c0e1b1c25987e9110201140f989bf0c9a188427c87451d261c444d789b70f621e2a4cec2e31106208c6b885130c42273c31444b38d8e21f446888eb000e024443e88d913b2267446884b31416008c4418881012627144e389d50c5213e44ee87e51382320428b89b093bb16542ba49d985aa406a303c00710ee220402280470f221e6430349d5832e273e1be865101f5271e44189c70c492676003887d11a223642598a0b004621dc440808f133a1b541f6903d11cd271e214833b01a20df44df83b906e112ce00384b3097a37824cec87d11061a4c5b68985831a05ba4bfc7fd171517fe47785fe8f7f0b4c15a43ed800e0fb2303c78b136d17fe1e480070c0e119c04889a50bfe1efc43e88d303e60b742d2833300f2208c0cc823307211efe0038047012201044d2838907160b640cc83331aca01e414282330a5a16742a445ff800e181c2338091134a236c71588d51fee21f41998389050a2f9c11985ff1389181e0038467008a010c30388d510fa21c45d44607800e181c2338045008626941e48349075a0e2c6ef86c701f9181e303846716fe119c25a819503222354356c87d0715181e23383c9099517fe15e89b08b63063c0b8457f96ee26da1fdc5ad1e950af601189c1105e1fa401b89a112fa1c4c3cf8c9511c206c442e8c230e8e1d143e48b8110be07a42c384d905e6241c0438b2b0f8a265c4ae88f90ab60af41a28e7083e7001c0118045008e07cc4158833136e09be396888b0f1d07ce13781f314150fb64158833196a26da17ac38b071e0f9411c426f934a00d6003803483e7001c4d28ca3135a0d2c22e88ab03e6204440c8b3904de239c60286d51356059421287d716b61a52137c00708ba0d2c022804308fa28740c583a7071e0f2c11c41f3800e02446d88c6483971b8c24188e68283140427f8b4082470bdc84240b78abe138a04dc1090dc618e2037c8490ed901b60848639034a049201ac8ef13d900c63a38217042200c4433826f0256049c0c08107168500c60188181024a04ac083826f11fa217c4ce80328063019448a899f11fa175c08385ab0c75009610b8211168500561e8848b1bb1004e109833f06e5004632c8cdc800f00540098011000e00944ee8031079e0f342d889c48063009405b402f91e23ad2012c007002a004c0088025130a001c320802f111215fc4f880150026004444f88eb202d00be0129015000d00960038641002a004c0088a0d1dc21a6c0128a05116e15fc4f88011002600540038a0d004a0bd450240258c82)) (q (ReplayFast.packedGroup 6 0x3245ed4b4786f629c44bf904d14b113c62788338901b1d34530888110e620341d98c77075920363a68a6106f629c43ca897f14b2190c0f68a751a5221e4387809d139a33d45a387e911b210a46818a4d08ce29546419041094e0b246978cb70e92164447b891500ca1ef44a389b5101a31b4190876d03ce0872697cb4710f207b453a8d290fd223642338a5508520dec538897f14b2190c22e8a511906129c16490410e1e178c6978d43868a21ba641c88110e6320a697c97f14b21d3453084ff0a0221e40f68a751a521fa446c845d14a2178c3878a09013a273448a8ddf11f9340e43c81ed14ea1d3469487e911b210a4530837b14e21e544bf8a590bc62204439870f141202744e68d030e9234fc1bb850109fe29447e180e101b223f422b83b1122a295423e8d258592129a681c74d14c20dec538897f14b2190c2f187430c22037c6584b478e9a29841bd8a710f2a1d9444088730e1e1d145c583b10e9a298447b87350e662694057820d06f62d1c52687bb0156029c1e5828a968f11f41bd8a7112fe2964321874d14c2282404e89cd09660504305818720820dc45a38a5499eb1d345308c7784823bca636c7e910b6236421484a685070ec414183aa92ff19347c247518c9a18823a6c08d0e521c940f68a7510f202b40538c6d0d361d3453683390a921d444bf88d098db1c943a68a6d0e5202b4053808d067225fc13886410a92193427c8cb714b125fe1bd8a7100d6023439387290aee29a443f88790116022464a82110daa1b6437b8cf48e9b29b40f68a751a52340c43c81ed14ea1d3446c842911a21c3c3c8872514ca0dec538872714d220b43b682410ed61cac39489a5015e22044398a09013a27347d382451abe295419083c3095a129c0d18fec83db25fc0f687271a5e29a24bfc37b14e207b46928c7714b21a6c2f18a6514c21e54636860d116e1d0c4bf4d258e4a346263bc1ed02f31acc0bc4c6d82f2190c69241ed815a02a463b87050112022c046887910fe31dc03581ed0e4e1ca42bb868f1c6a17ac3928a650e56269403482b714d222cc440806718da29645ce85170c52030c0788f33067a29442138425091611ea636c69f0e4e29a46808a6c83db19040458089011a29846368fc90e5a1cd43998a65134a02bc7f183b31a863ccc3268a5920aa3f1c7f580e10bc6282404e89cd03da05044bf41ed81c21c3c504809d139a1d143a487fd03d93fae2f18a09013a27340098caf0c221aa435390009fd31a8c45b4d438c823f24636864d0e661cd44d28a610e5a29947f48fe3110201a452c8feb04720e3c2148d4311713fae7f48c7711662204045808900d2019c04683dd12fe08341c7842908ee3fac84e8e349fd721fc43c8b629fc729843968a650e661cd44d288811fc63fa41c6820d12ff25fc5364fe998ee21fc43c808b0112023406880c301e21a4c52c90991c693f8e530873501160224034808d1e6608f46a18fe29b6b11246da83769fc71cb453287330e6a26940578c7710fe21e43878a090156029c04e808b0112273404688b70e8e1d14675821b042613e42c68a49051609043b784d7169631bc35486a514b238d431480c30d253f266368a610e1e29a447b8f198fe61d1a636ca6106f631b45384c7786f629c43878f8518ee298478c872d14d223dc3f98faf98da1d1a7c7c88110e60f441d54f1998ee298478c8a6498ef1b5446f87250e4e31da7c2c37b1e7f08445384ea18ffa1d12685c69f116d0dee32c837b1a1629b269ec8eb1f7a29d2685cd3d1a153486275851a9a17348446f4cf58d1e38d2678c6d519292ece0b68696968f0cf467842119766299410886430c8e296452282711a16298468c8b470f2233d452480ab014e095c1eb82929a171ea46854cc5867e3cfa661c5f71e0d262627c875a8f1b21cc3c6496d91162212108cbb314ca282405680a7139a33145308d191a7a3e143c887b1149229b44b6863d0c72237c28e88690bde17b441c85470a4613e44c48749042223e24b6cbb314ca33147c287b1149202a4053810512da0ecc1e38cc292db04145328d191a7a29847508a45014e02a40a180d102921ec45248791015a022c044808d12da0f342a38f3309f208647a34ea1820a299453687b114921e4468c8d3d14c202b4053806b0212041c445896d0a8e13e47d78f8f0a3618dc26a8a65192a29a43968a09013a273446f88e3105620e43c782411d4125b6445877f0a4e2ec44b64faf94da325453487b114921e4427c85090a66237c445872d141202744e6882b107620e43c78b2b04ba3b944d287450e921ff410c8a75149a229c6f44f8f941202744e688690bda237c3a4883b107208445964f859766331468c8d3d14c2299450480ad014e02744e6854d0a9e147427284f90c6e18f443485ef0bda041446f88e308fa0bec0d6888b17620ec412b8a490f461d2410888f914da20e45954d3d815a02a436a8704998b2ecc53280ad014e1ea4685854d0a9e296428e84f90bc602b405486370daa1c1434d860c976734f45d98765015a029c04687911e612ece044808b011a1b6471a80a90daa02b438286b314b2178c32186b714ea1a6c37086e3141202744e6860d09f2331430788b71176060c2c782cf16a22cac4248bb30ee133f6454806900d623646308b1308ba3d3a5a3c08d011202a405687050dd2) (ReplayFast.packedGroup 6 0x29d4046808b01123ccc0fc8a51116223c4033806908f629b40f680ad01521fa43fe8a610f4e32ec3f6875d113229a45188e5b0e09247e62f8a7114da23c452a837b14ca00c453a88890112022c04686d30d3e38d430083cf123e32ec7828a6099771e9c658c65911410dee0188a7518be29c44788a5514da2224044808b011a1b4c34f8e350c021d944198fbd10ae298464e8a490f360c841bd83cf1962217a48fc4290862247c4588a5099630d2453a81ed00d2019c3f487ed14d222b43ef891f110a11dc2078cbb07550dee5248a6d03da022c044808d1e6607e465c8a510fd21fb4458835114d222143ef85fd0bf60dea64ec88907b219644a14c9988863eaa62fc03118be22344794c8781be0dda62fc03114ea1b4c35386a90bc629143228a09013a27345368ba518be321c41d809b165624745a88999100a41dc45c8c97858e219a643c03114ea237c3718c83190b201445c82c710bd320e504809d139a01945a8899f165641dc726886498ff0f446bb4c5f8156029c3c887990f4a317a616c5bb1df926962fe816d11621a4a369c6d314d9242e504809d1df62cac480c48118591b4e2f18a450c8a00c453a81ed013a2734307860d117622dc06e84f90b1e0b3c3f487fd00ca29844c3875b0f22298428287a909ba135c369477389f21dca3a6c431117104e607e838e80d716b42dd885c806302a469480ad120223ac538874d0daa1c1463f8901015234a405688eb14e21d3436a87050cb624044778a5511d629c4046808b01121d3436c8e3500d600c44d280a91a5202b436a87050c82298453681391946294422e8f33077210a4504809d139a291479780df101a242c1bb40318bc624040548d29015a23ac538874d0daa1c1432080890116023436c8e3500d6298445488ef14aa232c32d8a45078a00c46428031120223ac53888ef14aa02a469480ad0e9a1b543828a6d0112022c04686d91c6a01ac53087e91196196c52283c50c0219043cf8a09013a27343a28747041a325c641490b92160502642ca450c02022c044808d10d61c44532888b123e3ccc06f8c77a066337a48fc1ed00ce0d241c588850bfa03f2018c90111d629c44778a55015234a4056874d0daa1c1453680890116023436c8e3500d629843f4865b148a0f143cf80310e8e2e2c4358a65123e337c799491f94da29c4530879f03da0f2c4458a4919720c8441582750482378a018c90111d629c44778a55015234a4056874d0daa1c1453680890116023436c8e3500d629843f488cb0cb629141e285e30c821e7c48f88a9141202744e6820d18ee1844307850109fe1cfc0188a490796320e7998edd068205041b1890b9216321263bc0d101be29341c78883193a2c4e2b9868e920309c45a38a71120231dc58980ad015234a438486d5193131de05680a91a521c2404680890dd222a446a86d518ee2934233845d14aa33445284c7794c209c463f85e3015a02a469487090daa09c43208639011a022437488a911aa10a4485c5e30c82282404e89cd0cb6291408380df18d218441bb801309fe050410c88f90302242c82f4b258f562c92614c32109592d1e32c8270962734a46438d29015a02a43848089011a1ba24d2cd2914c2269436a874d11b5269669480ad01521c14536891f114e236247bc8a911b104e669488a911b223740548d29015a1b5438288ef14aa10a432d80a91a5202b43828a610c821e7c4548a09013a273452283c518da129c254831f064235940e6894516a204e452c85010e8a20343a58717043904e60548d29015a1934382406b915202a469480ad0e9a1b5438288ef14aa29b40f6813914b2194463085f5029a1a3c03588111eae15cc21488f7105623743ef8297082e102452848f783da022c044808d19462944208816d082e04544d287df1442215a035c8a90bea1a3c630808b00d2019c046806b14d2351c2bb882f0c52007c01088e101f633f458982b708fa0d2c465841e827322a40548d29015a1d3436a870511de29545368b4714d220bc47b87e9119629a4045808900d22384651847d19ce294468e816d083e0a5c15b87cb1b0a1c64532888b027123de534882f115202a469480ad0e0a07b40458089011a23642148ca311ee29425a3cd291eae204445480a9015a1b543828a55011602240348067168e2944238849908fe23841a481ed01160224034882b10661f7c53282b51daa222c00e813994420ea409c8114968f34a47ab8429102202a405686d50e0a07b40458089011a23de22e8f33077223dc65849b99276073a3a6c8ef14aa29b40f6808d00d61d3453088e308fe29444558351192a29a440888df105620cc66b87df14ca0acc445888509e615d42fe89a491ef192406f880d1d7e0dda3a6ca6d042223bc471865b148a295423f8a5106a2120c240847d0c8222340f68a09013a27343268a590bc6330431b8105020e147446f882b106620e45328b2b120e021c445878f04ae3b944c683ab07e221bc291835b001a0d1a1bdc2b3134907b67c281ed14ca1cb43a68a6111ee0dec538870f1f5e07b4532872d14d21d3453087eb14d925fe1c680c113d920361df89b901be30a20f6c08d0eca13c43a68a6106f629c44bf8a590c86178c0358d2103da29d4694887f015a029c04580890a92151c40681050c721b54536891f0e6a2d1c39989a51c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x660188018802f00c400b401b8062006a4fcc03113f1359e0188d6693eb00c44fa49f1806227c24a9c03112a5209e018882693d300c44f449e5806227924f0c03113c1276601889d880a300c40284b7980622de203cc03100f1275601889d4939f00c44e7499d8062267286cc2cf089516c6212841f037a16c286bc0311672005c00d8019008e1e2286ac7110f2a1d12869c0310d7e1aec03c50d1910617dc2fc838d044a010a09ac87110fa0ea409a83b0970f03dc5c34f198e263c62867c3b71e5d43360188baf11a6432e170838e9e3b00c400d8f1ca19322b43ee50c7806227e441250c58b46169431450c3806208cc7eb875f0b463982860c87310ea37aa73cc0311cf12e1e0188ff3071a2e1c85ec2df033611da85dc2e305c20e426f9c0f307be37ca85bc031139e1f7a78fc03100363c7a7f5c03111160eb43c58feb0f0d36ee0e28dbaa16700c436286c900f142c60188017003607ca857c7e50fba0c2415a50a18062006400b801b1359427e3ee87e30e6a424618382b49b3700c46cd88d09bd700c428b8b190eb61d7c6f585a505c201e2844c8872111421e3ad87630a9e1cac02782368af302641588578a10b171c2768574a10700842b782b6a10300c42b580790d72057c349414f910e1ebc3c340d796a223e406b814f017d41c61138e12a0c70d641ab89bea0bf007c08a50158376405282ec19103c5415e3d48786a0ab0594212504d85561f7a825c443063e129a823c92518dd06ae337866b035641c281ec1c1019d40e6086808ea06f3ef4559503584a20a42818c25f0f0d07d60fa82a0a0471b8c47181ad0c7d40762cb8576a0372afc10c8a90a0331a64347818f02dd405e56287fd157d4056064816ea00f00c400b8ba8a0031c448004d358e2234d25facab317ea2aba800c76b0f2e1e4c54f4ffb84a60ea27fbc19708f53fd61ec8427040609827f8c0310032006c00b8a049fdf152c2a6859b0a353fb63f487dd1be13fae0e08b78852b013c14a4fe3861a2ce60188b389fa7011402183b09adb11046b64fcb86b607e25f2c7eb1fa5244e3998be490a71fdc489478d8062062c03c47898f1a1e22428c8510132214a7d2c0a51f493cee2f28f3a9adb11246b641f984c607e2406c649101900960158024828300ac0a04fc9807e3fb27e2c35b03f139be01e8e6e97cb15845f2412f8caa04ba739c9f31ce53ad63898eb497331e845cc4a2d8f2e28b2707c5d11c1d0fee05283fa9ea700fc7a94e118e623842762c8ab1d893a3639a8e8c9b9b22b46e64faf87a2411a7d5c4d91f9507de16181f69dab0c1476a47bf83fa1efa7c3c72d1f0d3e5e2a585c10a9d3e160188019002e006c4db4f758062006400b801b14152f365e68f3e870f03241c34f3f8062005c00d801913f9309e0188c269673006459c4f0b90aa355a693c8891a4d3bf622b8ddc989332fc0828c489de710a4068838a84d309a431d4ebf803a08b44f64e5b86ae2212033ce4d00cd383600e80fa9b4f007c0b74d3d83f61d7a697cb5107f534a644488849a4f0f6c7cb4d1d8daa304268dc0f71a330f8c1c64d1385960b1c13a4d038f4e221c4504cfd89da383267ac1fd0471339e22e88d8972f2e5c2a34cd785661f7a65dc24f0751320e0648692864b12a425682ed064931a600e81fb13d9317e6d3860c98a31c5c0f38746926b1e7c49a4be7930e140a5d8c97b09112d1e42488e105ee07b253ac4391f8929c61ef83491fe529b61e4839094d3007c07d4a658f5a1e12530c8891ee9296616482cf09592926163832484e30f341c442118906238a0f6c7110ed905e61ed8114815b0d247e040a98fe61c4c64780a78e8e10a41068388811b07ec11c4089900231ba033c83b10c900c60338a59015205e4056864d0e0a0844538808d011200c453a8d1314c229b47de8a650dd217d405387ad0a9e142427c88870ffa07b41388bb1149222147e98d268423019c52c864d042129560c084a884e309c4536806714b2193c62883d914ca250c69e8a6094a31a943518b50949b215c6bd4a45803a05ba138c06714b21934138417980ce05e452c406991c606b431c406780d2196c0334a09888a273635488ba9217110c45c82c90959019e79f888900d21974300806707ce09c4536890b14ca34f451c8a6080cf0f6c05480a700ce052c0a480c10201247e1ed88a092170f9c68d4899915e33523b9c31917cd1b4e402831f10bd0dee07181cf034a3c2a1a3c66b116e15443f487dc81571e9c44e406980d229b204ec47d094901a60188a7500d2178c5228645015a02a404e89cd174a026c1bd8a4d0156295464c83470daa1c2434d86d3116e22ec5328803088a2d444854347813607b4504809d11c6237c31c863708fe12044158833020e14743e2808714ca222c3c2898b0f52148c530800d0e2a0d1c437437b948a19142f1803114ea026c5d28069141202b4054809d139a31a4836869b0d521a9c5a8870916561b5441d88de8157291432285e3006229d41bd8a7101362e9403480ad015202ac36a87090d361b4c45b88bb14ca200c167903b10661e6464140ab815602a4471847d07921342369c1ed0d36346445b860d0f521dca1bdc069168d022e2fd888480d3317c53888f114aa0224045808d006229d4369869f1c6a1a6c444837b14ca314448f8f3303f229441a88b310062) (q (ReplayFast.packedGroup 6 0x2bf28c3c73523a13db619b8f6d1162461c395875723a600640b581c50d22351c15987df0f52215a8e9c3570616472e156820aa30f3db419b84f908ea14cc68e9186a34f2c2c3f58b0ea30f3a341ab88b108fa1a44347816b083221fc43a8019184e0c3c1058e11041a1e448cd4f6d804200748c3887910fe1d3c28d847500ea3db43475187866e14ec29f91a70eae472c6a388ad23a2461c00c51d1861e0c1c3ef51cb88fa472c41f91d083f32a8456381f915694746348815f0032309c183820b110621f434751a78042146c23a91cf00ea00740b791a6a397472c8e7c1c5037a1a46348887b0d29472e00c8c2723960c1c8e6c87d0415472e00e8019184e05bc18386971106082a8e4d1ad0c49471e55f8ac11f7a2b128e2c353236603e41148078a35b062c0b74c31867a30c219bc3370132025c8d685bf0b9214fc24c91c38e0612e43824f6f95362b045688f6f155d47061c4838f079a41728dfc7ed10bd46f60a38149032204028ddc7190ed946e62f18ae2a36f2b8438c8adea35b11f437291aca36b22a44f288d8a36744748d8c3c9071146be2f18abaa35b14cc29d84a50ba546ae5dc8b0ea35311d48d3c47d234e20fc34a51a790f620fc34851a587be3fca8d1cb0b1d8e2c128d0cb091d8e2c0a8cdd19111c21d2488f4f1b9e362c2288fcaf7107a2bd219bc47d107e22c41ab911f233617d4650841102ca1064347856300f21ee419b82011a510cde04c82e509160cda8cfc73116f9466e88f87b3233546765808b77160d466e88f80210a3611d42cd85330f5a34748cc51919a922bdc38c8af48743082c1d08884a23f1b948c8853f0a6614ec3d4911f23333a3442885d2a32322c48c88ca123321a242df853f223f1c0c38284b9223d39065838a9f15f22c347208ab2a33322c48c885f52329464668e80210a3614fc2cd91910e061c1425c88f2a32f2c2c49a8afca32b3474347519387120e3c1f180fc8efb1df444251919162463c2b190eaa31f22c434a841111b146363bf820aa23f158c1ab8021003a22c48c58693083210440b288d911e622443d987b9110a080488f518b916217d428d87b321d623ca8c4c46100f1461e37381b70e090fb61f68833105e3e1c4db5185858e3c8a8c1c5891e4546060b28197084945fe82e8704a2fb402c4d8517b8b4a432282ace7920a945e60e081bb084d1f8e582869f15d51f863f188790fc13b2e3ca81ec962722b42fd8b1296c717f45b149e991de3b2c4f44841848a21043b65177865e12442684fff86963ffa8bac5f51942351c34b4929925218a28b9c5070a92164c27b512380f244748915035844a40d28b8c04f0cb6052a8b7c64d22c145b6440838ca2d708bc1c84e3b8e4a1eac3c3415182a238ea8b4c3c31cc943b639290eca2cf043c1f8516586aa0d4c15e51638fda32e28b0c7250f5237aa8afc045076111ae46a846b16fd45761e983a6a2b710dc6d0515992ca0c928abc253074d04ce31481330c4145563789154966b1ec459a51558dda18828a9c441095145467f1878a964b1c94592514f87a244828a6c48b0841452e4f288daa2933fac63f4eeb839a3baa8a3c493184e0d241e48491200e0eb28a2c84f109a401a8a1c947122945062b990aea27f0d241e58d76a27b064c0f1513b86920f2c89051398f4a2a6a19ac29305220b6419a513780f21464310513593da03f40398238a2671e1c12f8bcca2630b64199512f8ca242cc312512d845a0e32840c6e7210144ae1f481e102890bfe17f8332a253169446288ed2252133c0ca807905ae108c20f81b306b21adc0b851298b4a231416e80790c0e0bf41995079908a41e2893c3d31735449632190b4a24703cc1c5512184ae222c1d6466f8d3e19ba88fc099012e01e40b88571066e207c172511d88ca118c03c511b81ea01e2846d08d0d2544662fa8c61211b1a3c0b2856b00f13d16220908d09522cc463182c91aca06047a2511790f621fc3f38a351da944562fd85fd136d444e1ed83d900a14446457845f1b6d443e3dc865307b22282886c3cb06923982885ca87078a2b4a0dcc70d03721c0a884cc53220f093c022510591a623443678baea2071e9442e5101844e1d7a87fc3cf182d43f6112838894a308b43b048599a1a294442c90fb9072395a42cc4871f5a216448e8e2a94a334347d688e318321b7c48e8b2b14a238aa87cc2af003143de441822908da0e3a87ac24f1f89385687a846d08de385287ac88310f60e3c878861916fe2362879c495003143c644180f9071d43be22a845300f143b63d48bcca1d72364874c46108be01e2873c8d511a211845bf50e58aa62d4a70ac87f00f22dfc70a50e390f621fc5c187df133a0b8c2cc8828a1c3122c1d4455991c230642ac4d25859e349284bc2cb212d437e0b88079037a117c86ec2a7083d436e86d8a990f3a2bd286dc7950f462a6a770cafd0f462a8a018c0311dc117ce01885f29c3700c470d4e238062388a730c0311cc139ee0188e7a9c2f00c470b4e71806239c201ac0310069001e0188006978b00c45e24baf80622eba5d4c03117512dfe0188b7e988700c46214b7580622dd23e1c0310f852d6e0188b5a94bb00c452e4b5980622d625abc03116ad09ae018826a969b00c45a644bb806212ea5a1c031168535be0188d6e968300c45a04a29806228a2500c0311401) (ReplayFast.packedGroup 6 0x48765f68aca897317ec456801f0ae612e290cc6b900f1040e68e8102a417178c5734103999e142c081518fa31e2b82904cab31a022ac28d9c38f07120f3407e518f9d8e2b7a66dc19903360e3a081cccf0a2e040a257c3cb1641040e66787570e9e0cdc29f8f930a8214cc29d87a90f6e1adc2d084af033201e4185837d0202040c0608bf583c2336a1bec34923650c2e479870b036e417424c830b060e0c04172847306fa03a433fc20b012112be42885a10d7201e48c78491092619fc25788830cf64862257c4910d3611f4904920b095e2fd290dc6431daf2aec7e28aa897eb3b5c4708bf519f647fa33fc87d0cfe486625785d32142485e7e28f32a31f23cc38581b703c6126490983070602463a909c3cd1641387e2e8801a999f333c4568337242619d470f81c50d6616842968d210042383c00d5213999e22b419b86b3242547d61a491f4a42b10dc2188aa6a42711d4296801f0bf612e2908cabf17da2b3a907d11d0715333e19b86b3199d483688e8ee6a4170d4c1aa80929e27469c7895209a412351c00b84b989721a62904c097037a351c34c4ea195f62c447508b0c999f0cdc23a852d003e17ec25c8ccf1152347434c5203996e2b72667c47d107e13e419b84750a6614ec296853f0d36333c901847d11c220ac2e9801b036e124c479870a999f0cdc27c869b199e480e3dc911915fa2c2c5878be51545333e19b84f90d36333c8eacae71622466e2f186430c1944668d388b6999f11d419b852d0bf6007c25c869910e21684690830f0a660c2c3c78301060e13e423e87910d36466c10686b900f2333c1724f13916e3b4225cc18f037a05ba25acf5708be118420780790b2a1f9219bc47d107e12d44568f130e9e474425c833708fa2c4c5b191eb01261ea49018f84a01739e41c74f139a3a3c4c8ea84b9096a22b419b8b1316c6446463080911362024c155841111b23fc404e8d7b0e5a402c7c24f13897212d423e8475094a3c4a903c7ad10ad3c4e45690c90fc221fc20c86968973347425a88ad1e261d3c8e8833708fa2c4c29f853b0f6e14543d991eb1ba226bc4e2802309723d5c8da842922d2282a6e8c8ad0bfa374400b51eb837a023c2fe8692897311f450289ad135e27143828703039212e45058431078612a28edc8ad0d26473e0b7853f0a760624382509f8bea47ac3494f13866e12d478991d50bea22b429f8625235a3474630505b95f6476c5884f13915a11d48e78e1f1e2646a43478e0f0ba2348403b909e9e2711d44568d8d00361a5c28d887f00ee42ba70fc30f1c3e427a25ac4b51e2622c482d88d92403117c230851500f1416e25a8517096a1ecc19b84b51e26122c82d51ef91622d8c8fb868ea0b71d5c90091ef08fa12543d4850b20b6481600b85c91765480e5dc8022976722c42fe8bb2a40322c48f7847d09f22d8c8fb868f0d22178443a88830bf6475c8d484111416281402289c5141a25f44d080370086190c1d68611076603447a2838f1e65456e5638b0916222c348ad8ab49e27347478951c38c862832827c8551e7d3c4e789853f0a76470a25bc4b7209d47fe5608833158946565648fc5156d3c4e68e91ef093202646a3833723ae1a3c454919493a73c4c4e951ef812e351c8e7519590e221f425a874f066e11f424c8099061e0c2c6a38691029a47bc0648163075a14cc3c783b3232a0f340f191fd8a7e14ec382519591c246545fa91fb13be286c5278f45159147ee19e842b080d47be24c850b012146565698ec715a112d625a85f523de22c419b917502da46548fbcd4709ce024a8f7c4b523de34748fb51f9a0362a928fbc53f23aa47c46a385bf238547c62fa91f10d2147d61e48c40a3e72b147dc8ab2a3e346b431251ef896a475424c8d1d23dd475604b91d4a3df12d42fa8099012a351c34891eba35a14fc31251e98192045272cc4411cb147965618abf158e320456251c987c60e2a8c7c47305c912d625a847523d2472419b918f0daa473c37291e4a3d312d419b847d23d220fc8f551ed802e008a8f5c8b108ea2d8c34785fb20ff281483f89b0a3d311d423e84f9107e22c45b1868f0bf6479e4e289c11362320401151e58036005c8f0c9c1192a008a8e4c4b511624782345c891110912d619b91c90d1612d28efc349179d12d623a91cf08fa126425a8d8d235220fc34744b58a7611d434b8875110617ec2fe8043008a14fc25a83aca35317ec2fe80928d17472429d853308ea46a40de868b0a7e15046c685d310f61a2c43881bd093221f4428877b096a0eb40648de123bd363600d80171b1a146a8f1c98511b147268e491e1866e47828d6c0c3235947868eb84752329477e0648115235a052a8ebc5fb0bfa02428e4d1c9061621c443e887b0a7611d423e853f107e475a768cafd16163b4458751dd9be222e28ebc6910e061c1444b8de101920eb28e4c53b0a7e475c8e444b5896e12d438651db96063ef458651d788fa20fc8e151c9915211f441f88f30e05461e6f087049edb01d403b8476866f0cdc7b691d500324724458918723ad476656784411559475e8e483371eda22c42fa8d472329472619b8f6d23aa472400c51d5838a06f46308691115a351a8e4d1c90e6a22b48e851d386422b3a8e4cf6d012a14fc00e83371a8e34748e451cd90f247328e4c5f523921a428d3cdf1234e))) (q (q (ReplayFast.packedGroup 6 0x191c53f4c2995a230a454d42a18816101c17982a09fb7110455c4f9d910621d412c83b08fb7220c70991d6827f024415a4135826a22a4917813f0bea17f428d853b08ea01d429f87d90fb538468a1821c9b1b18440c2860c9abb217c5d1d1d315311f6e09a88a9027e17d423a922f0bfa146c03a816f0d2a234429988d9110621d408188ef0dca35743ed87bb13fb0f2c92147db8bfa21d443f832b1fc64912195cf3f1c2227f209fc135245e04fc29f853b0dce3f6c5ed413f826a48bc454810306561f6c46c88d1213e1bc436a86e51db6491c0cb856b00f20b5409f87bb178e3a9c85b841924c504fe09a922f11521f6c46c832b213e23443788edb248e15ac5d786e508521ec49338017003242847998f1d1e3e04fc4d847db865604d491788a90206146c23a8ba300ea01dc34786970f76338c0b786e5003a42bc4398b5488330304021432b826a48bc454810324721b946a386970832146c6c6832b00ea01dc3dd901511a2236447784710796455a20cc8a91f3a1bc4468432b8a3601d492c4135826a22b4195887f0bea17f4296851b0a7611d403a80770a7e1f743f290af08321f6637392408eeb0f741c64419915a05bc87c85d10d290cae09a88ad1c1e0cac37386930a7e14ec7ed432b826a383c456810324ca1b5437287750f7645f429f924b10e6220439a80910832144c312924701de1f643ed80790656094c188441988ea106434b526b95ba495692a8ae6a49745f470788ad24d211d48be8625178e22b4934856b1d4e35ec152924aa4d31f7418487e48eeb04d493286e51c1e22b40818ba30f6214fc2899267002e401c00c90a11f8a26fc1a48774a4cf1cb44278ea71af60a949258624a4cb04d470788ad0d1e427c23a526390e62204141422384460a2a8bec0171fe23e1400c917ca4c30934105525f802e3fc47c280191362008c3fe90d4a4bb2b9c55b8c79151948f6111820aa3d3025442b8168a39b025442b5107958a33ec5594ba98ffa2c525d1c72d1b9a22b4296851b08ea01dc3f28f5921f242ba09ac13510f617d42fe852d0a3614ec23a853300ea14fc5d187b1233a49025d1c5fd10f621d443f87bb24821b5437386e5209e47348eb4b559752106612983a907620f5c8f4413582062d547078ba3026a14fc20c4135974614fc09a86249bf708bc1c441358a7614fc91e9107018223cc021870d2476093c09a8dfaa4b723cc38481b303c5441e438887d247a316c0609106a4af3ef456a522d87160a241c74ba38a3614ec23a80750a7e2e8c34786971eb24054372922d1f5e094c47981b907ae0e9a5d1c7b10a3601d423a8ba2a4ab2b8c7de8ade97472e8c8cec6d5230f39548ce4ba38d22405491e4b55820614fc92b8b551c1e106620c9175037e18925aad2570a7614cc29f87bb10f221f44388b551c1e3b6c5d1878f230e47c41d883a9018204c46fd4ba38f76495429d853f24761c1447981df098a2e8a8e6cbc71c212d5692b85130a7614fc3dd8e0f1db603e4078807916aa1dec8c391f10dca21541848091045247328c3c5cb1a8d2d56438887d10f214ec299853f13fa461c114868724761c1447984c516a9495e3dd852d0a3611d403a92570d2e3d6492cd01519c61dd292bc7bb24ae1dec415851b0a5a2f8c438887d00ea11d434890150761495e43888790a3601d429685330f761e3c92b86e70dca097c79f525790e221f423a853b0a7e48ec348870511e6405426283aaa4ab1b9c372825f209d461e438887913fa38448c386e70dca0062929c6e72475494621b840a9d4f1cd487c8d7a82d3057c0b48ea700f1459e1d883a922ce010a927cac7249b328c56b524b80f20ad40778090a493282c66889aca48f1a3c0df86969d4f3a9c0475245910621d41d883a9079a3192921c3ab0752010c12c9006a4831a547ed816ea47f0f7c0a44f9d915245d47ce81bf837e46b23bac88b110a1dd41d85239915248e25d4c01717522ce41d8523d90e221f4141523b8a7e14ec38152398d1e106423a51f18d221c140d991f0a46f2afc23f8acea46b2b2423f8ad8a4672b0c23f8ad2a463086455b522f8d7a14b2916c01702dd1066347909f012e351a19bc337106620bc57f4337960220f4583410382060cdc27584190bf648ae4588d28a3431b942e9433788321ecc19b4d2986a234a219bc3371c1f1684359851a8833383c28584189c3f1fb456a44198206383c8d084eb09ce17ec45887e523a22ca420c8699038a387a8d0c3370d6e468276fcedf15ba2b945718c8115c13b7e901919b16123b7c58651a18206383c19b84eb0d3611f48d3922b23413a8657d8b090e263a82915c5fb245322c49125227a34e1d14901522586a225b28d1c2ab0fc9468645b91a29c1f0cdc3598e0ea0170d2c8054e0f866e040c2d0869b08fa13e4296874f0f521ae403c92231c1e4682911c8b123a20aac910cd7b0fca487e2b888569c1f466c8c74ccfa336283225cc1c1200d0c2e4168cb882070cdc667874f020622b48e884b90f660c2a25cc8ad004212e470781c500350c2e08188ad199e1d3c8e883370b420c2c33d90c90fca1ea442b91a905524862185c3370d660cdc29f8103115a333c3a791d10eae168434d84f90a761ea43db921f0d721adc03c830b072f3b5c8cd81f886170df41858396a43f19d486485d110ad0e5e46183971641) (ReplayFast.packedGroup 6 0x27f600c824d1f1512f609a8103097a4a3c28d853b0a6601dc4fe87b90f5a2ecc4588ce706964a448f88e8d10a246848be82ad083e114494bc2e904b20c4294ac7311162025c04a816b23d2215421382030f1d2f96106874a93fb4a3c4fe851b00ee01d409a88b119ce040c25e8bb306964a4494a8be508a2107c94b8091056d4a5e1a588b108a2107c5d981fd02712f963d884f905d223cc91d86e5252e26bc4e089b117ca008a94bc34b11621cc400c825b055a0c4421387770d0a221294ac135020612f49488bb3069637343968e8d219201143bb924307624a4e1e691c0a397006412c8f8a93fb04d408184bd25224a3c4588ce70a6614ec5d9834b0f7647c4746822510a246848e5887313f94a460b586e70d21472e7c5824d22f92fc63218bf09f17472c00c47db90ea0cac3ed904e82730d2c2288f8b02714a3e09a8103097a2ecc917528d91623a340499289a1924a069348856a45f1d5c1a588b10a2a39e466a8165236512f61a588b10b2a11d473c8757083e3354805816d0f1a0aac15391f6826b04d494384bd115248bc93fc8eb11a147068e08114826f21f409b51f18122024c047917ca2ff3ef455f44bd826a1eb425e48919f8a2ab2343c25f075112f609a9289005e04d429d92890c9e3b6c9438e0f020612f407781910e1a1c1444888970dca1b9c8be8f51012112f694381350f7247c429d92890c9e3b6c7078103097a4a14940887d10e21a1c8bf923b0e0a225c09683aa897b4a1c09a87b923e24a24289853b0c9e3b6c70785f5020622b4124847922fa193c444927f097a3d44440928b883217a28f8d2890a2604d43278edb020603e403c91f107c244744788c1f099621dc16c8388a3e304d4944864f1db603c407c85f5250e383c7be85130a7606e4448928b250a0cdc8bf8be323e14a2e456824908f237fc048917ca51304d429f8ebd251204d494387ad0f7214fc28d807508ea14ec29681032503222493f928b10fa22b41d590150d221b54263928111c54a2e09b83ab2382405434886970dca17f49215289826a4a1c3dc853f0206146c03b888906920f3c7e08c1f011a3db41c452878f6604d2942c5f5248e45d46a39283812e46b28bfcd470d0e025c2df917e897b222425e4cf7915a49a48558cf6a5032ddc8ed527f912e0f6c0dc52718cba307a100c349079e2c8444282011881338e1c7838907ce03f209bc8830d2e3d646714135826e1adc09a87a9026e168409a927116062c344198ac70eae1edc0fc8ca306fa2b5a938c13724e204d293ecac9160a2c3c7d98ad8a4e3168434d875709f2145c3db9270a4f730ac5625271a4e249e493e8bed06fa49ea93ed19b157549ee8cd8acaa4f3466c76b5277917648545528c6315713f6e90a8fdb154949d61a789c4a4e704448035271a3362b9a7b7c8bb116e354c3f68ac517da2b5209bc135026e22a47b788d8a2cb222c8b28884a4df334415288dea4db39bc3b74f6f885222cc27c86610a2e1ea43db8515175e27940fc8ed7230a1b5c41991db1edd1b5e8c28e2124ce2a448d78aa51572190c8cd8c791b1a0c840e58fd5095a410c0e786d70d5d499e7e2926599462a9a098c3a902620ec2931c6511ef949660c084aca497238c9259232a4a72ce480383a6a49720f48ed524981a20e3a922d05d0e0d48e65618c7515812d566a38b5517c61a428e7c5fd1f3946165628fc51565429e3f68da11a0220bc42f885d030e16248c244c795863f1455842b98192010a09bd0a7026e04d43ab853f0a761ea428a885124720cdc46f86d50a7614cc29f8103057248ec34887050ba6473c0c484c50986131c00b80c900f20e9c18282e4857314ec29f8d470132172491d870503be078426284c3098e01e417282b9003a080c08a83a6a47323cc8ce8702a3d321d44388f58a3b72b0423f8ad0a383070c0dd8690a14f470429f853b214d47064799252a15722b485550ad81ea1892855c57121593ade19682e49d6743e433f4dd1915a15c485542a59d662b5209fc34907960e2209bc13f026a1d5c3a784f90a7e14ec28b87b70a2a3adc1be81f90f6e14543ab837d026e145c76b87a90a7614fc3a784f9214e0a9436a86e50bc6190c30880d10c72041436a88df1056432475386830d12033c4db883300450a9629d853f214e14543ab810324761c140ef84c700f20b9415282a91ba2024c64691da9d6f23cc38687030dce1b9475b8ed7026e07e432185e30daa32fc308810501a21b5446f882b21923a9c3418689019e492275bc349238104fe09a87a9027d12f609b8884849311e445686e723d21a4a09fd239026a145c3db8515223a3b5c0fc87b70a2a447409b853f0a76429c08184f9049211e432185e30c22034409f413786a60d5409b89ac88f322b42b886e50d1d04fe081853f0a76429c1248515223a1edc45687570e9e04fc00e8017114a49a423c81630d26033c36a8eb688f322b4081847905aa35ec41592410d12405491d84bd074d49065f18692827f19fc87c82d5027d19fe6bd8fe30cfe215a124c8ad0bfa26141248c8d910621d49218c8d1f39429e37390a6a47323cc09a84730eae1d3c081853f0a7648ec38686e70dca064c23b81b905aa484c1e68d7b025a3f8c1d341a9880a06a40ab4f9d910621d41d88b391f3a01128e9c8650592217284fd09f15ca1914545509f8c86)) (q (ReplayFast.packedGroup 6 0x1b9c00d89fd0f6226142bf49fd915a21c443e87bb066e2d524c2c25f07624a4c1d4477d81f6139c2fd869704fe007c702818909d608249238f590206142c3be88f30a7e14ec386477d803e38140c48073130a1b54010877d047229b42bf477d8dca006c19783d1099115fe8c28c95098d131692588de882b2aa410c8a9484ff03ec20a827e883739e420f4415916213ac2fd922485cb0a8c75b427f81f6139c27588b1233a08262fd8f59215649a400d40fb81f609fc09a88b1097a040c1728209082a2d8c34791ef16da106c23a853f0c4a34a45fb88730ef9106e3a78d28882b03ec09a88b124fe105220bc74f1109105609a88b104fe03ec10482e51d1e1a5c20a8417233e4672104c2e501f609fc09a88b10206236410491ef24620d5c86e420991623a3c7ac86d5082e0d5c6c2841f055a082400c85cd0ba23bd48c344179d1e2ecc36a89c120fe2ecc3d3857e85cb03ec13f81351162106c1728b630d1e1a4c846918d16da05ac20b82df0ae204d4262873513fa3aca262c5710122481c6bd874f18950b9607d8135116249fc20d8103026a4a7c13f82e5098a2ecc92f8c4b8e5a47c2262c2e5020604d494f80fb04fe22c425e85950b921a24691847521de14fc3d686250826065c7ef8884883703ec13f81351162040c45188d908362d8c846809101260aac9038c4a8837040c09a88b1114603ec13f82e5098a2ecc34b91f1110e1cb420d87e4898b22c434484210f5a0d648f842e58f6603ee07d84c504fe04d4458810305ca4a7c8f0929d1a462ecc34b80910126105c42b87e0a3c313148f38103026a03ec172929f1162478469188d9176647c28f0c0fb04fe478294fc8b11d1a1a246964d23910222c43448d2291470d5c451529da4be165433fc8b124be1a2469690ab0daa104c21382ab056201e40cb8a4d0cfe4812526c9b71856008a209c3590826024452651998daa22c49448689084221dc1ac9198a3cf03ec8f3827f0e9e478685582e50daa131409a88b102064a2434484211a5a21dc8f0525f91621a5c20b87e4a3cf1d3c17280fb098a09fc09a81030a7e14ec28a90e9215622c4944868923ce34b61ab8d2ca3cf1b5445891e110ee109c155807908aa064c479870c8cff070c06742e581f6131413f81351162040c27c8b630d1e1a4c846918d0ae205ac15582e50cfe107c1ab89c50122497a33fc2ab02d622c45b18b6d05be19fc39a91f085cb04d407d88b104fe4234155874f1af61d5c3478571098a479c172830310ad479e07d8135116209fc34785710d2605ac84682ab0e9e1d5c5b184c516da19fa3bec207026103ee09a827f020612f426291e70efa467407d5295849e0ea4144820a81f71eec1ab88b10d1e1a4c918847502ca0a9c07d8873049e48f207dc53f003a22143128207026203ea8f3c135116209fc3a7877d06ae1d5c262810323ce236422f92310dca1b9c8e5523191621a3c349859502ca01e28f3c515233a22c41ab869302ca01e4153841f08a623cc91d477d898a09fc09a91ef0daa3a3c5d989b716ee2702262c1351162040c2628dcd00e21df41ab82b3003205ac213477d898a1cb413f81351162040c3be918d0daa479c39688770eee236488887dd08c2165403c518d84fe04d4458908d08be23623bec7b1098a1ea409a872d04fe22c425e810309f21e4429f918d0daa48c443b87770efa35ec2ca84750d120aac03c8625032e1082918c6d523cf22c48f0d19923430d64442519999e2008a8c6c8b116c64a52678c3ed11bd1df65e390c8898b09fc09a88b1020646348ba816d19e21cc41ab88b122ea05942898079054e107c16f877d098946363d4827f026a22c425e851b08ea01dc3d88bb31eb21a3c11f86d523c21b945b8c35713fb1cc47c5825b00311316153820a84ff04d40818875110617d42fe8b7108ea09fc7468fd284ff09fc09a88b124fe17f45b885f504fe1eb48f888510a3601dc25e87b9047e01d429984750a76220c09a88b102064a448d084c522fa11ec15688f1084e1a1491d44c5910621fc45884211b0a1a148cc8f8a84ff04d426285f516e211d42fe887f251a13145b887bb026a17d429984750a7617f425e810309f2479c4289291234227f400c8a15050a09fc18847dba4622a8a262c5f516e2146c03b853308ea14ec2fe888310ea04d445884bd02061ec411f84c511b2115c3ed8e8d008a459a3edd2910bfa21d443f929b0fb61b948c644c596e217d428d8077097a1ec411f853f0a6611d429d85fd026a040c27c8791098a3a3494ac9bf1362281401189af0ffa3a4a262c5fd110621d443f929b252a1f6c44188750dca468438287030ef623cc26283a8a5370244049808f209d2dc629f8b70a53320bc587528f89ea279a8c6d28f110621fc45886950ba6105c8c6528f910621fc458877b0ba2082c20b8694a31711046d049fd910621fc4fe4b718bfa220c43a81031fa6145444181351162040c8c586e50dce1a145b88018a31714ec44181351162040c38287032316130c0ef928ea45f0a9c03c4d2d8566109a25ec1351162040c1a584bd245e168430f90d31cf234b4805522f8a7e48ba8d2c34b08a24692947d0dd00f148be0818135097a17d431280f101f20d2c45885131cf201e420f82ab054e33c64e091ef19e2008a25ec1351162040c25e85a10a5a39e466a816d245d) (ReplayFast.packedGroup 6 0x3bd441285a50b32167c428919d1766122c1a886910d1e05ac43a85fb191a174c8d485371fa6130c6c24fd387620ea41e991c09deb114c16b841e9ba30ba419b8dd1104a01d42cc85a50b3e237c36a8e058d2223cc381865b24b5374675b82d705c633b2209c35122990fe68698c6085d303ec1fc82e90e4e1d8425f841313c23d5c23080790ad62ecc94644138e4e0b7c91184131ead19fe22f89e085d31edc17483f901f61cac394888110e60cdc35b88d119ce2364477846108be01e42ef85a71ba21b5434488e708fa19fa6e8c87f16c62f6c2088ef48ceb125c87942e98f6e0fe407d87610c0e0cdc4288a311ba208ac0fd89e111a22364477846105d201e42ef85a70ac631ac33a4dd18ec2181c11b82df165f1adc46c467f884e41bc8b3467586ae109c188816b0031181e673823513c112fe2fd8b2e87f312fc39380fb07f21d8411a822d0c0e3f4c36a8dd1251215ac3448e7918223352303c5fb0bfa445494680230ad61a344198e7918d633521fcc4bf0e4e181c6e892890cea15cc33f91d1038a3e14902801907f2008a33fcdd1251215cc34486830cea15ac696867f2331181e25f872701f6419c30385fb0bfa4a342b8868d1c0a0acc6968d7b23a2215a702c5fb0bfa4a342b8888310ea024402189b70046215c4198d7b11c228c423e82828c0f03ec25f90670e4e2cbc702928d219215ac2b882b3045635ec846807910ae47443034e0586b205b47898b630d32488c8e8856b0ae201e47028016a19303ec59780930122215c6bd82ab1fa737848464b2f8ae613dc86485cf251112fe25f8b2f233a0d2c19b88e108fa3c4c77a4b2fa33a12fc07d8761066e31ac116834b165e21d42fd85fd1fa52cbe116834b1e262cbc11a8de10d261a3c0b2816b00f2159c04882b7083e0dfc92944bf8f6e12fa86ec5fb21731a4c34781650ace01e2855cb0b19de2c3a83fc69b1fbf154434744bf9d6e12fc4408ef5233a3c4e0b68b631fba378277ac72b0e5222044398135826a457a25fd19d1d6e03ec25f816b0ec228c41cb8357084d3ade19b8c6a897f3bd4789823706ae28c420f8427031a105c25f8078898325547a944bf846e07ec51888511d6e006418884c1097e3c766f08eb29d6f03ec75b4f1394620cdc16f8c6b19d92cbe59780929deb03ec3b044c38e06130c3824eb78bb2158c6f085a69d671c242a18706872f28c41cb82369d430f7c8914e058382381270fc0171e3938160cc80ce9b3347446cc4de18d6a4862690c48b22b9333e359862093fb111c7d447779fba434a3abc8490ed51c2e18283a68a7f33542128307056d105e16f847a872f0b7c21141358e521cac02140fb84fe1eb407d41038bf6006c0b5869881f703ec35b827f01f61a6c08188ad116204d43d4850909f2469c45b91d4820709fc20b80fb0d36040c3ab89fd026a007c2fd84e70d32063c80a816f0366333c59487770a1213e429d853f0f621c2c1cb8bd711e5333e2fd84e70d32063c80a801f02de06cc34d850909f21e4429d853f0a821ec43858ea11dbe23cc93c923f213d27f607d86b30eae03ec2d0869b09f211d469091d50d7201e48d191188eaf1ea413f451ba3362b7a13fc0fb0d6e27f407d85a104fe146c66787b90042040c27c87911bc2381443e8871115a1d5c8d38e0fa3220cdc4708745246d38166f089fd01f6168413f8ccf0f72146c2fd8021003e14fc29d8475082e040c34c86b9202a05bc04a81b304c21c2c44b83a69bc327f407d85a104fe348423a869b09f21e4445886b91bc201e2667c27f01f61a6c27c87911c0a22b46674e0581f616844fe827f0a3617ec20b86b908ea1a6400f85410a7e14ec690869b09f2381480a816f012e06cc38592890f2246443dd922711e630bc84f4e0581f616844fe827f0d7201e423a8d210d3613e43c88de1a346333e8c88f12930b2b5c2208ab48eaf23c41ea8c3707521be485c826084ff09fc2859286897b22c4441867d1fb909fe3d9827e85cb39e41a58ce284ff03ec35b88b113fa105c07d85a10d36040c27c827f00f205940cd86070842220c1ab83590d3247dc2b985710562023c667427f91621d3c20b80fb020614cc29d850b0826214413f85d30cf61a044c2427f820603ec3a7850b082612f403989fd11621d5c20b85a10d3613e451291d51bc20b94667816b04fe023a667cf1d0032333a6f0c8bb116e482462584411c3d312e5588c6315a5106e805834b05a6106a4fec6b301f5104e45891a305561a042b8827f1fba104c21149858d3209fc7ee835923ed19ce8778422882f105c33980fb0cea1b5470784eb16da26144fe467381f61adc3394a6d869246ca339c67314da1b5407d869b09f21e4420b8e5d23363a8220bc50b082d29b620b80fb0cee2f2c59446738a12105e07d8103026a168433c8e230cee19cc36a86b30a36105c3d4835906ae293213fc357054e109a07dc0fb003e17ec273827f14da378429d8894815b22240564b6d8dca1b9c00d4a6d81f6139c275820914da09fa5aacb551c062ac25aace031d262a72536c6d513fb1eb48c342e5a1de0b9403c4209915a08224c2c8ad24d109fe07d827f003e139c2fd8de123f91df643e83cb071515fe9198c7523b509fe07d84e70bf6007c13f857f11521a5c7ac91e28aff09fc07d81030efa142c456887110fa1b54273801f0dca)))) (q (q (q (ReplayFast.packedGroup 6 0x352c30849cd889227328d9cce1199f17d43268cce99c31e4427c8ce104fd33d61698cf4a333021c7e4897b0686122285fca09217d46362db91678dc6190c5958b5120ff1aa481d88baa0ef14044038744a0df16cc8285067907a3b2c5df8ec70b6e12040d8808712a2091c31781f110dd3696054888310fa0fd26b6c5a304fd352e3538504831306cc0c481e297632efc2db8c7510a6326c76381b105ee3efc0438ea5176114de10c8f1887eb34ec83f8b7a81af04145eb40c98f6e3ed429b80c9115222c445683f50f2221c443e83c9066e32348c3847d03622f5c1d48105048248e42428d4b01ae2c1457f87ed20ed035e6dc848503622d3c3b68771146627dc5858ae110d221ac38d871d1ea63eb483b880301ad352e5808c75160d2cbe8a383aa93c30f1c543453781921edc3c885368daf0f0c1e28a768a6f22c445488ad066e0ba429b8ab915b22b4456987ed0e320cdc83387cb07ee323229bc8a9116222b4330833705d239546468ca3246a35b454842e9958a328c56a42c38a6e2782064c0c905d20b0c36b8b03161a20cc01a924e8daf1edc3a980c905862044393876105d21e4401a86d693c308d44f08f568daf0834408872711661984597842905be3ed429b8e21146208dc8c28ed71af61f940f2882b0ae2215c36b82e7005a36e49338ac1154a2ae41bb8f71039603647e4876a8a6f0b7c4088727045a2ebc2b590ae85871edc16180c90a6e352c17481f88a6f0b0c1748ac7066e4932161c0c90a6e0b0c6a5c3490792119c1c48755046a278446c42c38a6e0d2419b82e90192131464686d523b648cc38c82c30fd22dfc3aa86c308de0e3c0c586910aa21f22161c2e9191a48cc2628537066e03243a98b2f175e1b042ef85a70aa20b0a641cabb0983328c56542c3a3b61e4438c87c90fa22efc63a82c305e607bc317886f07fa293c260829e8a6f1edc29b4953a4ca2a9229bc2e901921e4429b857f91de254a29bc337098e461446f8db9191a499c0d8857f23b60bdc50d8a9115721c643b583211faa16dc42f858b167912fe04b86e71a950ba606482e916fe1184361816510220cdc46f8c8d0daa11f46d28bda87371aa43538c6e81931edc8378727019214dc5638fc5156a0d245818b0d10661d4c4708ca311be11f456b86d507922c8c25f839b04b208d411683a9074e37844e28875190541be0648b110a6e41ba8afc1071f9141be5638b0d16122c0c38c883314de28ec4ff88e11df62d5e8378da08e47195439140c98f6e032218bc2330e4e2d5c3b040c9a2be0c5c29b80c8a29b487c6bd4f7b821e010a1cdc3490ec20e3443987290e564a2a064c3490ea6459c1cd8b05161e20cc470847d246a0f245918727069212fc12c876107520e9c11a822d10ea010c0648de124810e6e39383490ea60e6c415918d097e1d843ef87dd046a08b43df856b00f23dec048926f01da48327bdc7270ec208d441587dd0ad601e411684bf0daa45344198de1222a3dec4db518d8fd21d54409874d06fa0a928a6c727097e1d843ef87dd046a08b43df856b1bc2008c8eb914c87371c9c1a487530f22238465188df08fa121424386d5231a41dc3f484bf0ec208d411690af0ad615c403c8a0b02c617f41cd518d8daa0d243a98ad507922c8c3938349097e09643b083a9074e08d411688751bc2320c01151678f220cdc6469187090a121c8c68a0314e62c145519167161546368c38487090a0cdc3c8918d1b7241dc3f6919915fd41de7d68db9117222dc42e806b0876162483b8999133624744e18b50a3333eb4243848510061fb451989f71df624747248fb51c561aa4570518d866e1e4453589fb153e2c0458391679f4e2efc3178fc9068a2e728afc7b70a6e2b2418b8a9115822b144198a4f13be1d4c3c8866111c2237c36a8d6d1df6457c3f48755102621741be8fcf1571457e39384bf0ec208d411690af1bc226b42b585fd229b3dec03c4d6d958220cc52792391586091438c87ed177e34043e48f5300d6137c2c189570ab52c8e3aa88131cc125e638d876a8e4717d459143178a6e457c39387b7232a0c5c7da8ed71f8a285c4ed8a4b232a46148b386430bc612142438ba51f5a24743918e2a862f1e443db91850ea62b0441988df11c206c418b4259914a453412c9220862f4614560883315222a941de88e1149e286c4ef8efb1f6a3b5c4bc87e9117222dc42f86a7062e35b24bcd06d0e4e1d841068a311b6a35ec3f2857110ae0b9c595891716a225e44018b310911459e4709167067a3bba5b2cb15171e1fa45b2516791c23bbc7488437162a1fa4202515f8a6e1edc1fac3370f2246148ca84c722be3f145578fb51dae46542f188e1173a0fd46d0515f898e46143f6833713be293c5608a91154a1c6442e88df11c206c46d08d01108216246b6439b8d26230c076819b019e0e6c1c54a0b811e282c04883c924a53dee0b18692880b101447082971ef545760829124a29b080c4525123886e0cf42025119877a0f1c53c50f38dc623a2864c5f50d66498a837c43908760fdc74f8e488ea71d4c13f4ce98b223c8a29bc79105d21fa429b881316ea20540b283511fa61edc6f08ce90852419e45c8b0515462b648098b0e9fa743bc2094ce9884a37443eb86d50d2e220c6744dd1a11a1a4444187d70849323619b88e08a6f0ba46e883510916) (ReplayFast.packedGroup 6 0x17d4359864d214e2bdc45686931e9e188c13f87e9116e2d8c45c451ba0da1b8452f89ef15ba47844e68ccd1c9a1a9c790886482032bf4419879111c211f41f4865b009e07840a5814901821b5452f89ef0cc2040430085f50d66463407a90a700f22bdc19888ad09921a4c87781bb23590406556906d0dc21b5408091e10d72393438285d510c90a0605d80c90f76416c1248af515f220cc140851b0c9a46346678edb238a142407889b08a372bd457c883320b62bf4470847d07ba1b8436a91090a362afc6868fad23c1146e1a483dd1162114459b90b9247e492a140c3dd0f2243240f0865b009e2b740a581490c86178c06881050c22449427c851d11c2151c8cc847d0bbe0a0488e84c881770924064905b0f761e4405d8c97198e2abc5828b010ffa27cc5318661116e22e47e38b1511be3954471869b0852061c560882b107620e423e8a011a5e2a1428d86010c9a3c8c2be920724820d642848a4c9a5f0fa40f0865b009e052c0a484c908320cbc5b68b12998f03243dd824907ba02ec82d8b0516021ff464b8791116e22e446f88e30852061c41d8839198e2a1428d8ccf069209fc2898dfb1051146e4f98a2f14c62b7c28d8cc1035a041c7398b2b1dca496a663c3dd2192078432d804f15be331c0a44c97960a2c0424d82630f22198437186e10ffa27cc5178a63116e22e40c38b63107624744af89a3192e180435580631f29325e3708a63145e1b8c4f987fd116e22e45b1883b123a266456f851b22ce175c64b4b63830e217c42e88e1058e39342c48d2e817702ec587883311be2d8c95080bb161e20cc5398a3f0e2203243dd8263142230cc2db91b2a40b01944d4c9a90d5d46ce2f186e31e2144262fd85fd2211466632d91989e23238443782f703e23c428ccc3dd03c2013c0a5854701e617542ef886500f20c4c94440bb96c602ea8c6c513199d2d8e38891b281770924064905b16c6126c3c88b4711c630849508fbd146e27ec53587112372190c660863710de06b405d919896c74a847de8a6b0192416c3c89073168e2d8c38888e124b646325b1cfbd146e27ec5358711108e496c8b34b458566082a369c7350415092647980c920b61eec12486d30daa2d149248b6318562be25b1c60104c619845b1915998562c3a5b1cfbd14d627ec51b8ad515660ee446f8847109241cc7a2831b22b12d1632686b30bea432476d862101f214ec0dc46d38d6648ec66742498192416c3c882490daa2d8c369871125421dbc9138bb70e22237c47182a5106621245358b0f24b64812124c0c904922d14924cb0115ea2c145578b3315a12d16064905b168a1e443694b45849223cc064905b0f224a845a28eb303921c44913876f176e178c4379249161e29cc56c8ab7106628447e1834111c2237c28f88f909023d4a924c7110ede2edc7de9073168e496c5358ad5156642fc1dc9152968b1c4482d869b1bc20aec2f1919b005a140427f90450ede1c44924886f14e62adc19f8b44a54b0ee453c52499f7a381645d8ad508822aca124c0c920b61e441248b6396022bd45828adf15a233e435387fd15be27cc5178a630bc6190c5d2831b11723f3c42e8867107612748b388e2849303245b1824915f22b3c7d98abe99232c3c56c8fb315910926950871116c623cc064905b0f761e442f183cb10de0cec6488eb3249a09247b685df07123814106856b234e1d1a124d24d25423244924824900f149360c8819307150926039822f03c639844f680970366007c2fe8691049215da924c65b009e07740eb870300f21774117838905b649341454c918d363784822822f1921460653d8a7d1f662a225b1c0c920b61e445b186d395f22bf4567883315ba178c3218ba50da6237c470848123c12d8e38880c90f22416c3dd92a124922d8c2148e7908b6177c70285510ad6469c19b91dd0f922c2a5b1c8b116c60d2c8c091a7191a1d1c23e820d19aa05948c9518191622d8c1a58b1323e20894159919323020e3a924c34b0d361ad46f090451cf208bc92450b9916208bc1128de121722d8c8f852a38d6a177c38152a195c63ef4573529f87a2122c1d3529da17609fa6a1ce7f1a862d2a949c357084932ce18384208d2b1a3c65986949d033a04437528b803a03f2944c3dd045e0a2a943c95512ae0bc463e5279915243aa932c42b0772129a92fc1810649496e4048747059622e265dc3531975494e8779206a2b311048ac524d84a62ce28accc6309063c8c043818122b1492e07e8390a48317d4310521d88b208bc1a58388a28322b40108733228140a61f49028a07b487455d4f1386b23c4c81e8016a0ab0d2c82a807894031cd41ab8a00968b0d045a2523f86b23c4a91ccf452463120485f5227908e14843b55223892e125470f5221809609f290fc34b1cf2481a90cc0a1014612aa78fc0171e3d48362d5876aa313481c8889188a4132ebc46c5207915a481a7d8c6a91f61481e210841f02ca47da902d073217d0be617c88e105da0bdc13a451b95be1404353851a94831ccc5205203848a21240f651fd8b221d1278ec07903be3c728fbc2ab00f147be3f48746a3cf1ad42d34a55888a295445d5073900e41cc86a476f807e00f43b7518d8e2241dc5a38bb711ba07b43b5803d2319478e2b585a6a3c32b745158a5f13de190c8b386a7240647562c788b69a97)) (q (ReplayFast.packedGroup 6 0x2c040c89191066e2bfc3a2885d10be3ad464a88e10b0e308c726905112ae0fea0c8c791026e05345cb8b010176048c35b89cf02ea2abc54289f3145e298c3f488a9116619841408adf0bea193476d8ccf006a3abc7a78197032203bc27c85090d2e3b0c3a589b70fae0834696835707410a061df80df0c920a04434886b18ed0a0659f87450436150213fc90f130d05363c880c9017604dc5cb87bb02461adc13f83370ede1fa41318281029a01845c5885f10ba2844619821305d616ac2eb89991246091a140c71111520a045b988ef0c9a3b6c6678efd25091dbe38888a9137d09fe05d8137172e048c3f489cf02ea09fc3c8876f029b20cc5db8b8b21aa36e442e8a110436161c0a6476f8e2222cc3c8866114d627ec51b8a8919c22e2c86a8ccf04362b8c32485418a02050403289a91d8109fe5598eef13b6292c3c8827f15521934667854120a909fe388874721aa217c42e8a110a020b140a6c5ab1e81048e5cb8137017622a406487bb04c61e4433080fb029a464419b8d19024628bc4f98b01155e2bfc3f58c8110ba2cfc46f88fb0b0e16b410985e11d6a21bc82884d90682264a091c3371152333c4df88f70852048c4778b4082472dcc19b8bb71b721dbc5088c3318f20efc8518f2f04fe203427f8e55024632325b9c33705022b8c24d8bb0937f2acc55887eb0e8e083447d887f110617ec2fe8b81186626fc14b8b72976329ac4fd8a3715122c1c1df8bb111bd09fe565827f15c131e653e827f150d053607d8b97026e02ec0a68aaf150a0efc35b86470c46333c56f8c790bc649e4560833d1c5e1cfc66f414d81f63464311879101921eec13180bb026e2e5c07d8d19236a0532260c62f11bd05363118711199e1dbc47b842921d246040a68833186636e44a984c1157246bc0e592271e21130619e84c0829b053455944c193a213027cac62f1e213c8655283bf14f52f6e6158b0c972f03243dd80bb17b62e5a47dceb5192a154447d4bdb87d2013c35b88ef03c2196c6178eb30dca1b9c8bb9006972f2e5c5868bdb16122b5c581833701921eec02780bb11521adc32d8ca316ee3b1c56386d508fa0d445e8841f21d2177c95188cb01f6169c7908546972f1e4406487bb04c62f6c8c88281066e19845cb8aff0fd644525cbc0c90cb63e543c887bb04c62f6c8c88281066e013c05d908f0fd62b4c5cb8ca30bbe43a45614f958f2203243dd826317b6464414083370cc23e543f490a715fe4456640885d11be161c2d685d70f9226644c79050a14f1fa406487910f76098c5ed9191211e0a027efc24f05152f6e05d80c90f762f6c5818b0d15ae429c7ef50b9906635b2858c6c111a1429e027865b2162429c4e750b18d6e20cc07d862321d235b27efcbdb15ae2c345818833017622a435b8f95139e20646b681dd02ca37440ce86e50dce039c70f82b1084a220c1ab86970ae602427cac0bb0d6e23da697c2df05b60a2a5edcbdb1a5e10a409b80bb0cc2196c7ca87e9139e2674833908f1fbd3e56064865b17b634bc2148d190f76013c09b80bb0cc203ec31190e9199e3f7c7ca8471214f07740cb83d702953f7e5318a2f15a22abc56f91db15820ee419e837101c2328c471811d983204727cac2db05be30cc12083d705152f6e6978d19026e02ec5808ab30e22338432d814d1196273c4ce81dd158a1c1c0f9c6d524dd053656a84290c4643a456281f308fe0cf4937840710fe1b540a68bda9a5f346409b80bb01921eec7ca8d2f03ba23dc3f48fdf211e3b0e5688aaf23b62b041dc842b067a0dc40688ec30339423e064865b0f76013c82a506781ea3b6a82ac8330f2221742ea8b969fbf077403980750cb6013c45481651ba21b9437383d71fbd2e5e3c88711106633845cb4fdf8292401c1a88495240d3e5645488b30f2219845358a3716022b545598711077234bc0ba88f70fd21d1c86a821b1f2a2b1423f842b067a328c9378c19080e047436a814d0ece2b8a7cac1dd02ea27ec535866102ca067406880f515c6190c2809205195d34be4548723939e2362202cad107722aba0f9c47f08560cf4202413781761c8c09b8b0d03e602ec56b8b0310663e5406487bb027e2c3458487eb0f2234ba7cac45d1adb328c5634d2f96061c445b14d198d6e02ea09bc0bb026e1c8e233908e826f02ec35b88a901921eec1318791026e07cc8c8833705021c8c22e88e1098a0f2c8849233198f1b547ef8eb48e4746446634307841a04fa0f9c0c90f221eec05d86b711521c8c03a92090fd20c1c68c820d044a2e2c8ed911511c61b545898bdb02c607ca68cc46f027d0c1e45486b700ea48242378073069605948c490551ba20c1c15986e50dce42c209bc791149a1c8c8c88d2f175e35b45d785df08ba2934027865b0d6e22a42a38f210b4e1fa44658b63254638242fd8137248e3462790c5630ace0ce2697c6b7198f22a446c87e9192f04fc5b1c20d0e8d1c8e35b88a9139e03ec39188d8949b196c1f180f303ba3722391c8a90d6e366c5d788cb0c47177c8f1451b91b2472407989ce86cf08bc09f4281866e29ac51b8b0115aa2c1c83388de84ff419c5bb42498bea498c07b8723253a434a080c3670e9102ee06480bb15f22bd441988df017603243dd905b04922bf457a8af9106628ac52f89ef0f22198436a8281155a0404541851b0c02) (ReplayFast.packedGroup 6 0x37ca7ecc795168d2d661a58fd893b319545ac490f8036243a33bc6e713b1150633b8540858722b416147978f2e480a6ccc8af1b31040e45881029417024c505441b80ee106a8bbc61f2509459e0e291eaa29717ec8e7512d86a6472a7c5c3571f15210638c8840a11b22bc8465081915a42027dcc33d1f712f164548bc4a0cf19448334993915a264a104c7330411445645791a28d0f222c343510f867a4942656c7311959415e3929056a18f169486350718e5641c285bc8a7216d33161de8cc4966f0d2459b4c4391de310a5cbc72b172d42fe35e9240976322a45d8506f8b0241ba451c8af114534b64578d2ca1730f248ef4b2591162c92858c34d2259429e444910ea10702648414ce79156339a828c58120a129764778a5ca0c70d2c83149dd89ce27722f9c2e30be50a561f48294a11f028405184aca0ab204476c4c7b906e31ec3b6501f906a2caa5a1c0b305410fae3a983eb11d61adc5a18875203d36fe4658dbf175d3e562cc88229ce308cc09f49118bde24423b7c22d1ce10fae7ca876e80bb0fac02e476fa4fa1d4c3b78bc191120f3c658476f8ea6247c3b78a7b13be293c5608abb14362ae45528ac5076e3d14631906d1df6120435390be8edf1d4c444876f154e3f144dec3d919611dbe3a98bc10ede26f48478aae937b222445687270b7a247c19e8fc507b24424450889d110a1bdc1a98b13141a41544de491f9112197448f508f9f662aca629c47f18a5415606f83b71f71402693487bf0fc92f063a98bc1175723c45d54bc1a4fa2f047cac8f12011346691b88e09783471c5e0865920a92f0632c87531a3227cc5178a6315a22a1444491db19460cdc4568c53155e0f3c5e089ed1ad9346632c8753111222841e783d91f29314e1db8f4493db0d242fe85fb18a634644f650618186062c07e43ef87de228282ac7531112247a804c75317553d0e55f8a91154a3b345614c37955a1fac5584753a01200c43a988a911d61adc32c8ca91d6630dc7a188d0a01300c45fd87528edf0cdc65147538ede1d4c557876f158200c4757c7b91f891d4e01887b900621dbc5808b050ea62bfc19b87ed0f222a6c32c8cb91d7a2b423a9c76f160a2c04018875315ea1ff45608eaf0e9a2b427e0d007002e46f23b7c0310f6600c43dc876f1f2b46148ca8da51f7a22427a0c833161d3c764198af89e23025c8e64ec38d862a3275fc5a5105138c640f8c9181f631e62fa86b30c9e18825fcc01923d92c8e08285e88edf00c43d9876e94530d3475f47538e4e22b43da875311120f3c1a488c3164617f42fd876104b208b40218b948edf1dbc58780310cb228a45858889183e48d46e94a2980623abc648476f80621dbc6d28a29223e328c56788f117f128a63b780310f2231e23b7c76f00621ee457c8833115a00c43c88a991d5e2b3c65c87e91c6221fc6b6476f80621ee43b74695915a01d403b856b0d6a28a434a476f806219643b78da49d5f196445688f107c2307c951887310ee3c7488e838904520b4c17082d9169235ec3f284cb09a647c4187857103b2005a3b7c8ad111235b460f887f1c621fa47de876e9c630d2444488ad04b22e547e08e078382474424c45ab802e16aa6e8c20d193d36968bf8ac498f30f3c7de8c79160d35b64448cc69a3f19747184d1983f60112670c349228e490a663c3cf1bfe0d2410088850bd21ccc20c4c79907a369263bc2d905be133a5dbc64315c52ec640d90b0824703840914b97903a08ac3b04b7395962a9c66f8a7c969f08cc2574b419e663dd463990a0948316348fe49d996ea1f4c35c89d894533784840868e93b3057c34849bf85a62d224dbc2311d350c5e1ee831693531c6470349938ae228d231acb750c690b564ea82d508ed248e90888b71176405c3fe843115a90a061408322921f005c00c9009136123ee1ee920e91ef15ac8bd480d866213223bbcac50edf1d3456a46c395ce333455b46798b2e1a6231ac72723a21f7c3df87608c47190c57345ab8032006c4d845418cf21dda1d0d21511710bae2fd8a40832320dc0f682eb10bd048e06c814081933bf451440bb8d7a17d445488d511a211745d785a30b32491c830403181921eec05d812315ea2be44198a2b14be098c3c8803123222bdc46f8bbf169e3b1c2db81b11f2900c657a8af910661e440c88acf11de0e843f489cf0062217c0ef83131a3d0e8647786b701f6188c8a541918d6e2bd457c88331152328c55f83a1139e20644ce819087431adc45480fb0c4643aa140c99512c904de31a812482472e5c09180bb0d6e032409b82811ae22c345848b0311521eec763847d0a820e845bb454190fe21d444185fb0bfa2714141929513b24702140c123161a04dc05d80fb16122c0c41986b70a8223bc46d828113c91506581883315ae35b435b8b09160620cc45488d921d20a062ef82810b4d0e865848b031066331a140c5511d6906460b28be31ba105364e786c31152267446a413782462c0c5868833026e2ad45cb80bb115205344e781910c9a3b6c66780351e9e03bc2848ad70ece271436a8ca311ce2b1c23e8d2c8323273c0ba87e9151629bc4ff88b30f2219845728191006a2b5a0c8c7110e8a14041db80df199a0464902414d81761adc0918b03161a22a407d862311b200d487490b915ad048e06487910cc2048c3f4814d145e))) (q (q (ReplayFast.packedGroup 6 0x19f62e585c70f0912f692981f380ee1ad48464135826a07ca23dd061084904d6722813487d722c46534259a4222a32103c7190f9504d694a81350cb22fec44483cf07d628e4103847d239e177464686e5079e22241a588b11ada022c2b8887f0bfa27b48d4928d05664a141c48425071607ec33e8b95025a1c12103c8890cb20f3c4508a3917f60d2c1d483ab24fa39e422c86b50bbe02344bf838d021e04b444a86e52252490c23d85070ace207c8f34135826a11f424b8495097a09645d891290dca323424b8495225211f41034bb18cb24a2409a8495092e222423e87b3191a0d444588727011616f45d887e9102a378466986e50ae246d2669cf8500323dd478f802307da31963cd8cb897631c9c3ae928d1462453225ec135092a125c23e8d271a3e23ac89486e5191a081e44491c10ae246a40bcc4a51705053692b8ad0826b04d4458865911124a240a68095040e014412c847b066e05e4669811482f311ec8d38095013219649448351111222c48a583b11a52090427884eb0f2205e223dc09501320d4444488b10562022c213816d1f3a3d7c04842599162196447586b711aa118487485df0371081e1a888891162347c48f83db11d61e441d483ab1ea2090408791f123ae022c69491a7066e05e68168ad1160232e454d414d8cb24a241a88889116205e40a683eb22521b942ee8d9b022a3fd41d88165031209846c2847b0e0a081c25e8d28829b22c4475867f029a1b943738b6d18ca006439b8d2882f319649448351111222c468f83db11d60ea41d583eb04c236140878179040e10a40b291c904b2469c88388b91fdd04d632c87b31a4e4a540288ea7026a026404a8f310de6492209acd27176222c41f58135247e1b9400b413597620fac44488b10cb204d408a8ff52296062433e8685253b177438243eb8dce0faa94ac65925114a468d191c8a51322240d34bb18d6e2ec2942ce79082217cc2cc8690a4fb0d2c4588cd5083e05940b68cf519c549ee43b887324f30ac44f85275876249461c384269c4721d44588e230d25492e04a809911620c247f18427083e0a3c0b2841698cb31948a55249911222c46cd8135022a452a923cabf15822b147de8ac8a4831c9c1558b750fc92ec645888eb1762235290ad0dd0eb6166403c5211950a2a247de8a82a36b2c4c4d28727251a46d4348517b9bc242320bcc351084e0ab41018ff502f245ea5edcbdb15a14706458835101163d7c8f8816d247e1a642b891ce9f3b220c9218f9d07b60e1a09ace5b06a234a43948134a36742a425450dd8ebe0b843ad44bf820605ac6cd8d2d011d040e04a809702050fae0b5809511620d4424b8ff5084e3f746cd84210222378486e91c1011e0fac10184bf015a01d423d467f916223ac35b8ca90cfe3bf423090e90b3e2dbc3848703252219740f15107a34e46cc57c4de59bca441a907c07500e620a2901c9f71466299c5a951fd93de28ac52f8b52904b169441248cf91da233c77e51ed84a60a4a72dc72b1cb532ce65984249ebf0d5c7af51eb81be04aa8f1cb95184e2fba19acb390669364e1ec8d92a03b1a6480e86929fdf2c2c55b8b0f1d9a2a8a275c54b09d63fba7fdc351092a3fea8f0c7eb1ae9477e46c85a721d130de61b8ab2a3a30f644a151cf892a125c89451cd85be08fa8e5c2e1047d4726171847a829b053433f51c7808601141d651bd8ae246a434b51b582ca2dd28d9caf5159e2a6457b830b8f360c2a8d1c07523450b963ae875f0b460b948d1c07310494666393834b045a2d128c6c34b1cf239ec1c5823501e601e2303c8b10e4e204430391818ec203ec3ae517f9fba0ada8bdc88906a20ea24bcc51f12f1455e4848c6f0096085413e427f809a09fc2824bb1976243a2669ccd30b79442618c885e8cff22c4468867f11a540de5578aad206e2ada1f7c7b907dd040e2b981029feb22241a883ab1fea0ec2838c8e311be11f44158a0081171ccc0454faf82460dba1f5c5730566023a0f9ce4507d607cc56086d524f53b4e32c8a3883e707cc1f54bdba4ae2b3a0b4c2330f6e1d7c3b790c30a1649d202ec1690daa01745ed8b029d5f0f5c8ab405d82d21b5402e927b1581017602e81f29d4f222444d405d9d5e23c402e8fc48d2b222434a4c438e4e474234ac7b91da505a61f58753160645fc8bd8ac70cc21c4457d871918862c44584835b03f205a434a87e916291a5634a8b1303c20f4432d804f0e0a372461785dd022210648038ea706a641c234ac2951bc105a61ad81f907a222b4563910919f61a5434d8b1308f21a4c1c38faf10ae387c0b4815f16e90a561988231052945fe1f58b03158e2b5c7d98b0ca2fb16ec2d68862a2f70fac5638ae50bc638ba86fc0e10c1d3c4e400821b171512ce32184b29c573eb47154d9791623c4a25ac81109690806444820082e700740b944bb91d612ea467c8cf1b2d37ce2328df293b31ea44ec50dd916243726cdc8b1247d19be2f2866e841315cc1044cad911632b262cc8a71b352cde22d8b3693d323bc4f48c5913c93e966b18fa4896700b42594fcf814a3f3a789c16d1e251f6694887d89acb028c6b24d7d9ac635f225ac8af096905ce86f81728977193c25d4ce1879233820c8c7930321146e453851a8a7f0d2c29f5129803645f2871c2b321c5233e4679128a19b01dc8664df380e6) (ReplayFast.packedGroup 6 0xe8c8a385251b9d464e2928546a1a3196c1f481e11b9140d632d83e901ee434431388fb0b42498a2cdd26b224a416a275c225069a119c8c9432f8222196c1f4804f09d64aec19790070a4a043c95b432f87d2013c19744eb8cb60fa402780e901e604b42cd841909d6152c2929007065f0cbc8f6459b80424ada275c4190a0e447403c83312579043632d83e9009e1ec481a92bf021a401c29492bb0a9a152c07b84190b8a142c2758c06821b1ec41f4804f206a196c08681c103aa023c6e4852701e615342a5859b258344744068078a57f095419782928bb314a42a4c5d90a914af6149839f0991309e04c8095065e0a4c61384c8a5770fa40278dc90a9a152c0ed859b257344748b58078a56f010c95ac225049e0a428b9c52722e54ace43e88791aee095c7f552b1877e0d04069c0d306e534ee78c821310a61c4c69d8c8f14820d8c224886f122a17c47914d058e4a3412957c7b30ca64302956c6cb175d4aae4439056840b081443e8877110622041d78787109e1f4c7ac80188b2f1c9c5ba8761046a08b4857859700f145064549176937f26fc8a040c991de1adc06452a98c862b2a953c2dd05c6133a951c2350eb92fe600d8bf8a537410c42e858f0b22466a94ac7ab1fad270600d801700322702948ca93078e29f2829c80320a53f3e7e78d36a51b073c255501d8c862b8280cc33f043e0dda671ccdb19c53eae00b901d2032005c7d58576a33f05ac80e4faf95ce2b8c67c8adc9c573ebc30649938ae221cc43a89930fce467c00e82b487373eb41cd8e2aa3772c2c587879923754a160ab840aa4fb1cc4620525785a60ada929c31f0fe2217a5fecdb917fa217c42e90430ee5435e1a490d69c77095c71d50d78222435a85ac03f007642d2925c03f00764492850c0170036006485085ab1e66178c90a89c0a49308340688ffea36b1cc412883ae9beb192c58691b515f1192e6fa864b154110b690c877316a210b4253523f885a2d42910c321244148ae01d8d40a42b1c4c71751e78252290a8ebc4cf027a132a8e7c04f051d47065258c55148d46d63d18a9ea19717cc86551a195fa30fc582519f812e15c480c51018f6e44028cbc7a90e4a4372316c3e90c593eae03a8567011e05ba700c22d1c012e167d58b8520a145fe9048baf2195458e585871315f9454629384f6a29b2acc3cf8aaca2971ec41465135846a3a6a883c72721b9438e488886ea1af0f341d54e778ca239da846cb7f00f2236416f875ca05b2bf455b902715454036392867d1a8e1d6c8d192149feb2c3c3cf8afc9fdf2c3c5518cb915b13e768cb8b0e865b114c19684c89e6311041b84f0ba1de107a6cdc34b2016116416984249b2f0d4c8cf4d7f870e0ec25fbc3b514ed2f163938dea96fb2f1485f40bb8bea1af405d88d5178a2fdc31448ff8f6623fa532c34f16f928e64278d7e912b095c1ec8feb1aed1f6655c8ac515222b0c8b18ac88f0319f427688948ddf44d462046ed9d56238225fc7e90eb6469a1c9c84f0fcd011602380450122334c3c4872d10a90b961f38f7e813b22c409a809d05ca1cbc398872d072605ac0e286ea872704d4172872d0e621cbc44088b1110e0e4c24583d50d0e471c0b68678872704d43d6839288eb2dbc5d94393826a221c04e82e5097e0e4c37287250e5a1cc439788811162196444d88a111d611d43c0804721ae05b45d98cb31d1e15dc2a78e1b1bad11d62a68545008211d45d946eb812a023c1ac867885cb0b9404e88b1026a221c91588830d0a1bac3768095038a109c696820310aa4032376c88700320ab421387ad1b2d1bae9158135110e1eb4798467f916e22ec3fe91d88cf345fc21344bf8dde1bcc44d43f5860a0c243c343938dd61bb444d42e5826a221c04e85d10b9a299204ec135013a1cb4392867f0e621cbc43f88b1110e0b9433c8f87004628144d883ed07e90b9609a809d0e621cbc43f88b1012605b491f89a50d32172c2e387ad110e1e241c9889d0dee228204ec1350f5a0272143cfef15f902761438135013a221c12e83ae850f22c404e91a91a51027609a809d029f23c4008409d826a1eb425f8357013a22c409a8887029e0a1c5b8809502d6215421282030f0d0a1e1ab81fb03fa1e1c6b6841e829f04d444384bf013a0c3432c88a1003a19fc45882e5029e39e422d837f1c361ad42ef8b710fb2351c2a7414f803a053c8e68b71012a3c2a0a7c35704a2053c42a83031c2635b4143924a85cb1964010801d0cfe04d417292910eba1d6c11584170a5e37840c98704897f04d43d6809d026a221c798830d0cf2149c023409d826a1eb409a8a39097e366c04e82b306ae22c444384bf1b2e05ac21281b717061e143c390e30cf607ec6268659176314bc38244bf897e2ec26cdcf9d147304d43d6867f026a221c79881f322f63fd44588d971b3628e466988150ae6006c4278c8a9feb04d44438f311162040c8d0808e8cf322c40b686791349375e03a8dd69f3b0d5c458919f0269289615384248cf319e45124f318bf617f46694d97912a309c5bc87869b0b32cc6cb4d6d861e2152669c045008e1e2a653c5cb0b8e32b251ccd9b097e01c400d8019008e28e2186c78b0f0a0c3442a4bb19402213c00c4a39a2a20caa4f6cae3105e2b8244ac78b1fc61e12172c7a70e4a221c172822d25350bae293850b05d5)) (q (ReplayFast.packedGroup 6 0x386423e816f11c6301436a87671355302e00d8017003226b4020921697eb3f2c7994b418036005c00c80411e3e401c59c8ce11e662cec7e589ac9677122c69849c580823c7c15e8e1f0f3a25e44d8c83317f1268e2f785ed11260af470f80411e3e1e7400d8019002e26844be86e310d23bec317926c921f20443938f66866b0cd46a048f79346164463786ab059a321a44dc5eb0db2368c31b84df0ab9225e1dc8f448aff374c5fc43ed839a0c92020c0411eea0776803801b00322ce400b802303ba11f423f89ad06a20ec44458f8510ae20cc46f86d91356371c47b89c083bb006400b801b0046011c59c84a51ba6270413781dc87d712943c440418036006400b8041140a0fb47c2802318561b641f589aa87db006400d80170082281401a804716721ec442a87888083006400d8017008e2ce4459804123e21ec43c4882b11be1b8c370801b0032005c4d882bd1c3e268401b92c10046243c67c885d10be16242eb8e4d1675010602083ed0afe3bec7c240418f6e0af470f80190036005c0238b3913820104189802310aa20bc3c491bf0f323e122bfc3ed1f0a15fc71a86d9112730ac5fc457f9f0a1edc15e8e1f0036006400b89a112fa3ed44568a0d00820c4c198802310ae1e64419905310ca36f442f85d700f220144cd817516a10fb600c801b002e011c59243eb8036006400b85ff11de00d406483eb0afe428450640418036006400b804116720f441494335933a434215ece451eea006400b801b0046401c59c888907da328c4d6835118d60ec20eecbb91f0901165fc89c503ba190400c801b002e011c02082bd066a224c44b854b1a0e145c022912891270af419a81dd138a190400d8019002e23fc66e91f10c8227140ee8b7d057a0cd444d86e90d8e3acc91d86210c5621ec09e84ba866b27140ee864110ea21c49578887112644a45be86c7051612ec374813d0e0d0af60ee89c50c82305c78a82bd1eea3edc89442bd8036006400b81dd138a401c59c849b066a3c7c4448b95238e0e9c79982bd08fa39647f843358036006400b80410f720cd24e2c1dd0c82006400d80170082401c506864518ae27148f18fc0938b006400b801b03ba283432283db18ad07760ee88750032005c00d80231c3e190c50685f51c6a1b6467849af8bbe37e20eece1f0032005c00d86410082401c3238c5717ea0772145c6c70c4907767ba8e1f0c8e315c00c801b002e190c5068023138a1904023804103ba0f5c1e68f1f1e660c844d789b104323b345a089c1115e0a2c2a5854d09f217543a48f2b10ca1c3c7c2882b1aad0a2e78f8019002e006c01189b11d9a1eec1458f87105645946ba890f1fe126be00d8019002e4b22145cf1f0032005c00d8023008e2ce44d887bb1d9a09bc4e041dd9c3e191c62b80190036005c3218a0d1816008c3208041200e2ce40a48147074e07240ee80f708fa3ccc2549153095610a42158a0506260c844d692c90d8e22ac4d7862111b20a2c28989cf05c2208a605c6410032006c00b8041200e0ecc6058f7507720f147998c57028e03dc8e14c0b8032006c00b8c0b135e190400d8019002e01048038647185e315a605c3b30c82006400d80170082401c1e38c0b18ad27164e28f852596387c3cc8bf8a59727147c286410032006c00b80230f364a244d749c58032006c00b92cb138a221c3c8801b002e006402252cb802e006400d80470c821e4402086430a96008c506879f0a2e16aa964c517008e023c049809100823ed43268e350a961ea47c28023258f1b6461552c38126023c048888b1f0a008c41992c2a58b19343638b18a587237c36c8fb513554b063cf8bf8a50f01cc15590b6a09b21c443988152099388e2f6871f10dd371e00b80190036268401b84830902222c4448f851c3e1e6438c88df0dc2494c3b68979250e2caa47bc87110ee21d4439847d13e20aac71180790ad623dc6e34e2388fa01d40b28be31c45108e3288f06883b108c43e841ca57f28544e4828a974f1b145d352bd8692430a8e8c86d077e0dc2815c88916d137b644491d0997f17dc28886290be61d825f8c3dd243902d62f2909d116e183416781830b1e31bc4828065125a261c4da80b501c60d945f88cbf10dd02d600580b5205614125f8c60d0b1e3b045f88b4a8cdf002c059866f1bda4aee2d9855ca47f193c76d442f885e48fa95bc25d0f0d1bbe62080c10ddd47b65748af30fe62bb26c5c5e31b15441656c869f15953fde7ee8ff7084131864588c60944b0d5c5124dfb9bf601e2044c7ff0111434646a881913e940d611a80789ba308341bb42659716217c62882c504ca38426a0c8ab1a81373e45588eb1a83234c468845f13e932fe810871f10152fc67e1833f10161c844374b798be6441244ac5130c551ebe39687af11292d766e8861094db241c4c685e3197e18dc6a0800b0a4508f61498291066208f22a4c725180e2c942498b788a4b01e45bf8d82821b196c08644eb8a0e006c2928548821b04345ae43a395d20cbe7de8aee83b7076c6e4410d821a0cbc3dc87b70cb60fa40278111021e0d2481a90d101a203cc09683a314da13ac27c926b17e2416a536c5dd0bbe401c24892c089d7013c1f4865b065e043c1a4903521a203cc09683a30f721edc08681050a8e14742cd43a388ce13ac5368419045e0a1403c84c90a0e) (ReplayFast.packedGroup 6 0x189478380ef81de023a630c6b318c1269658989a5011d3dd68c3865d06a2222447188df20e211f441583a90756043c047873313e20c140d382609ecf45645824f3f91120d241e785e9012a070413080ac9e671c94626875d0b4639825e9c5fb17a53cb645782b325253c7e424848511c13ace2fc85f7011e21fc72cc517220138e629385090a89387e3238a889c37005c12d90f9109e0c426fcc73104b6384c3c34dbd8f5236f26e3d0b3226d36f684f86411a6645826cac51900f1352e07c86c90c4934ce2fc85f7011e08b47964d31905e2a1a690ca890c922b8a678c59f1045338e8a287dd00e2159400b4ce185c208e2049c7ab01252fa64418be8851b0a345744a0b8e5a16648428a0a99bb358c4f74cdb961e2bbc84c8ae299a709441054c57909a213c00b448f891e005a617c28509a5308603c8c0b866240a25fcc787075e21525fac5fd11f717ec047428d8f3e2bba049c725218502461ee809304aa168c2cc85a511f60244233828d07112d064178b0c96772ba45768a0d926a2bba048c09304aa168c2d288fb17120f740488251044a1cc4105881f0faa283443a8b398f621e1a506c6210f620a4429cc5390f1123ee07885f90c51024604982550b46166404847759116451c89f428d844a0246047872f0bee4542047c08f012109561ee8e19223a37ea049c7b10eea21dc1a7834d1102334c44183dd0a122e2412a882305c2024a12ac883110223ea049c82306620a3412a852722a21e1433e88548123024c04880168eeb1dd41a68877110603c43968cd30a12149c8a88a0b8fa61e1247dc59922a11dd639687b10eea431447d4a058b4618a23bac875110617e42fb8775044a334a47dc34911f527162c987dc938322b40af8696936343bc24784ce8c5b078432d862c935b2b9434f8af093573cdc8798b2a934723bc4f284cc9343162469b497d95d21e8454b497b95ba1e7c571497785a20cca4b7c87b0c42189428980f900f1224e07c81b88f2f03dc2ffc651051516c6109800900260dbc0c18e388b571b1c46a457f91be0bec47144ef8f6e30e225ec8ab1a822dfc366846111a912de3d98f150a2e4abc47f8e1b0a9e1bec7b5862b10fe34ca135c5a104d511ee42d84ac8657229c46a86cd0f850bd62d1862083e70f3c1c541dd871633d423d404191d601020b7c4ef0a9504e632990be808b188431285a30f19010622e88ab11aa011402080478d7a0272022c45d1156234c46a85a5006e0d2c00e80450f8601e45ac80c321990116039819905e9010622e88ab11a623542d28037069616c416b89f900f2338c0cc81fd05e900de1a5845d1156234c46a836d16fe20740c78cdb045a14fa011c46d11a5006e6ca8adc802f008c7c280190036005c8038b390082011401b4041857a387c0b78ff100463e140208f1f0272011c4e081dd0b56222c0118f850e4a413a0eec7a30a6d01b635387f9116d011e0238f75200e2ce459d806d11be1b54470847d008e3dd400d8019002e21d443b8dc3097a26aa09cc0471eea008c7c280190036005c799906306562384471882b0daa30144d5857f138204e47c38f3e827322c4228887310ea45ec0f981dd00e628d490f87df084a1a0417089270272193425b457f8afe0cae5a08f3283bb0aac8bd404780823c7c00d8019002e26b4023847d1f96282c79940478036005c00c80231f0a011c47088e310561b5436c89ab03ba222c19541dd80463e1400d801910f221fc3968faa82df07747ba816f006a2702122c37306de060c167896e82df010478f8017003600640ee8f750bfe3ccc7e589ad115605bc4f485aa82df010478f8017003600642ff8f331d9a2fe2022c06d008a2702036c82b002e006c00c80231f0a011c59c826e808b20bc5fc4037994623844d6847d06a2222c1d8402380823c7c15e8e1f0036006400b89a1006e01147ba806d090612044d888930dc2241c4cf80231faa31942c585d6808b05bc00c801b002e011401a8a0482df006c00b801902de26b415e8e1f00823c7c3ce89c1107a210446f87971d8d05be0208f1f002e006c00c8045140a17fc5fa40458936006c00c8017008a302c505847d00d90116022806d93622382022c0190036005c0b78a0d008a0af470f80411e3e126c4d0897d200e2ce423e824511be21245058d211e66315c88c80df198a33042f1806d22be3de2122c8dd048a1e5e0d883f30936006c00c8017134200dc244897b0dc2021a122c045057a387c0208f1f0f3a3e9c23e89771306006400d801702de283424d897d006e1e5c122876d10d21c6c50588fd1e6603646a58ec092ef006400d801702de283415e8e1f00823c7c3ce849b134225f48038b3913463ccc1de89cd18160fcc4e28c2111be06c44bb824505da1db413a88691a42085462b89150d4e319a4bbc9770911308615e8e1f0032006c00b816f141a27144d08037108e212446e87c5035a33024d1c49b0032006c00b89a1006e268c5a0c01b0032005c23e8a0a938b006c00c8017134200dc4d1c8e111c6306442486e30f891d9e61088470b6e1dc20b7c9a3008a0af470f80411e3e1e7424d801b0032005c4d0897d006e401c59c89c516823bec0b7848b1a42282c62b8f33013601bc4378711258616aa037c86b067e0d0447e8e6f00de1f120b7cb4110e221dc605849b0036006400b83c91416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ad41a483c9223a17ee3b780ed071514c624288330f32237c42e80a520a63eb43b884f51f7d11e651f8a7316223d043cc885d11be01ac4708d0d090e247432182afa086399a12dc7991eed081611392608033081415785710fa611e400c825b1116415a23cc2af0fa6081440a8de116ea1c9c0e986e7210221d482b81fb0f5231343c282eb8a5e14c438242af840a20546f0818f115a1c9c15782eb0fce3b5423c80970dca264c8764479803247a482b42eb840a213433b8018855f0abc1c94205840a0bac0474205915a1c9c44585bc82bf20546f0818f115a2dd4408872702be00742fe81630d263c1c09a888714ca221400880c511e21bd4239819c82bf20546f088ad0e4e057c04785fb162615cc5b68f07026a221c3d383f50725057e409815f08f20d3411683cf1cc1057e40a8de1031e22b45ba88130e4e1e340af923f026a221c3d38205110a1a343eb884d222e0eba23cc8151bc22dd4393847910ea17d409a87a712261a442b887d31a1e394c47d865903f6006462681d31761244e45686e70dca1a0c3ebc2bd21f20e4a23cc8151bc222b45ba869708f242043e9801711f604d483387d7247d23ee12d92aa8faf20546f08f6b01fd063e0c78b7510260d4436a8165115a238c838847d0fae481c0cd91bc8faf059445683511fe2005c6dd84970336109c3eb89c1176623ea0c7cb7502ca063c6968f2d03361a442b88674831f22b45ba816517a60d6440a89a5031e023c2f981990bfa36120c7c9a5116246a42b88699031e05b403c8913011d2f3e2f18643174923de35384412472247452c893b11ee073a1acc35706b12f0e46c87630ea310a46e8460383c2454a07ec017109a2f32060c33b17862acc5e784670712180c477803518e2433443d887105c203f406088230b461d42301c33b17862acc5868bcf01a2180a5e1c33d158a23bc0cac48b1156115c77e819511a503f6233881b16fe08cc0ef89a309a6124489840c186760e241708b071ae2208c2cf80c121e603f2060c33b003a0304670912117862c0458b8ea88c071a6c363904515c5169643488b70c061d120cac5a5099a132c0ca82dd00f134a607990b88d170c0489843e781ee484a124c8af1a5103ee07d810f8cbe3af207dc65f25120f9c6f78a6111120f6c6938351021e0924559891f14c203ec5778af915aa11045308b01116622e43f48df10d164274950468b915e0d441ed888914c238fc6fe868a81f72b54220813518f2311407d424994c20f9c1ed88890cbe2da41248aef0db23dd21f3cac51f8a2acc1f3865f14c222245b48f5115de092612481349ea32b142d78ad49bdf2154587410f803a043c2f4468b86a222246f7808f0d160acc83187df10ae19d47a8499d9156471c22f899d13f223428e3c8d50da21f0a055c8870155470e23284c8a33f17d486986210c4a45d4289878ca283429c74550899162467a745c9bd0269390e5658abb13da328a32bc659110e390a23ac3d92111011e023813508e323ac008413980ea35c490440bb832e0b7c1c28470808f011c09c91411d15011e45488eb008e02745be88d50cae43a423a80baa2f72f6c56c515f900a3dda5fbd15f14fa2fdc53c515fa2be0eec1db8a92a2bf2a9c1e08a8ea2b329e47e28a7aa1cf22ac87350e58aae439225dc64f0976227a8a3c6cb13c944de57585e515bd1e0639787809de32b3423f8abc819f033c04741139de22ab2021c113008544a636c8aea84d709ac46849958b660a7c4ae8995010e1b7c8375127907a370a7c2c5110ec133de2d285f31f090b6e54783bf14ee38841d981e105b623bc5518a9f22523f145488333085211548778453224e21cc43a888b153620cc67b8dc3152d33de54f8a9b1f7a2a646f08da1153a15ac5ba8cf6a24f2a3c71083b3077e0b6c4778aa3153e3f14548912914ee0d440f08333085244dc22990ef08aa355489383a9021e451c0b891591b422a728acd15906a2022c92151599bc2176c37291538cb61c128a3c42704060c1413086790e5a31146715137916222bc54b8d0915390cce1a884c9066601cc168841d083e21c44588d55224e043c0b8433386a20ccc17f82fd075221c420f42db94ee0784547912909a2133418982db06660de417f9129153e3f14548835108ae1a1c1d48aa3153649ec3cc8833237e2a72894c48b1f8a2a42879c1e10cb61c32868ca9f1522329454e496d8e5a25b2391c8a70e45433623390c591de236a79ec82b13a9243e4158ca28b431684487450f8a1e01e21a7c34d069e023a2cbc81116523cf21b6c0f3079a0e2a01bc037114e204462c836d000e066c2cb50c391a6235440e89f481db03b404750bf903a4a8a850c9211cb53e4e81a838897bb23c45ee4b6f899a134c1808332921f229c393881106da23440cd807905be3e4a2d0c8a7102e23445b785a1121d13ce01084f3215d0d661ac808e978b194c5e24d5793ba172c3ef401382320dcc0098377068210fc801485591d6347a2e7c01d1956355c2e78854836f06dc0da83b0937b221c3d889bc906b1e4c41a920d10b913f647c84fd16a142561a58424a0c721ec43f904f8fbe172c3f24c878882321a803c5a10c4d3fc6457849521293f0619087a104e93eae04b8099093109963c98f13100209927c3cc59255a0caa6c9c8891b253e162108ef5031e01e2783c64f1b8e) (q (ReplayFast.packedGroup 6 0xd3a368c9f908da1b4262cc72b18b11b4636889f916fe08d490b838f11023e141a7521793f208d43688b7f0c3e1d845cb8c58a41b200459f52079162109a8ffc731110947e62208da108822b8484e8aeca0fb2c3c83e8b0a96db2db442b51f18d4a245280fc7ed061520de41b901e89730c3c25c51e98ffa1d328f1cad51813302454f45a18d3e2fb201bc0370b41475654080df15b522468c28403232a22443fe8e450741471e7e28aa6a2f31cb41a88249115e01c407f8e8d0566329c33a801722f228828decf4f0c4d1b6e2f586db021218e205ac69f016946ce24191b29b5f0f347f945cd8d4a36ba06bc47d01ae41a22e3c5cd0b8e1a3a8d4c463223a144c8a9d0b30c5501a63718068a22f12442498016965f0d24597430588a20d2c59b83c909162e6c1d481bb083a0c141019257124d06ee88b81bb0039445e15c81bb02e1391e4398e46a1033fac1d45067a1520742817c7ab0061084636f8210a00b1c444378c1506c622e24dfc44121391cfe39f902e8faf41143068ec12009100e20188eb137d100e56487d70f5a100c32c902b1d7a49da4dfc0110fad057e00c815f137e1d727feceb31bd5057e396815e9e8723ac25d4f179056370a5f0c64f17c1303e1e78349110e09746074d978692221c6cb88850e5e023a607c3a9172a2f160e081148807303c55d840321fe1f5a201cbc5154a3c5c3eb8c0f1576193c23a8ac5110e23ac25d8403114e3d0a5e2cc0f157600bc56487d7154a2ae456289df149e286c5998abf1cc235a45e28fb515792f16392869b110e1a943518dc3105620e46878b2b04ba2d4415d8bc49e2f303c55d802f15721f5c562891f10aa1e9c5648b33157d37fe6ff808e846f07ec11b47af86aa1eba607c7d7181e3a9e3d68bc0981f1f5c3d687d7181e053c55c4c0f8fae221c32c8d0715921a9c55289df149e286c48f8a7b076e2b147a2906d246230363708c0c8fb3196475347d78fae2b1409a8abd258e2b023ebcc0f1e2e303c3ec87d70e4e1ecc61c47d995822b147fe883311d6429c548879b0fb13ff660788ffa55e23fa6b7d2bd169e1dbc62cc729011d2de68e38b7918b1303e5608da515923ff455e8c0f11d635ba7fecac11f334b1c5624c0f9c8a3e645608abb0cb2222453d8ac51b4a2b240d388eb17f62fdc8fc8f43154a0cac06f8c0e9f332b0409a8f99157a3fc636c89129f3336947fe8ac88f6b1ed43ae4def842637bc7e14f77948238927bac25711160d541d845bb8b760bbc48e4f51869e0e3a041c5e50cda19ac337815501061572789c23113e9385670a822d01fd3c1e3548ea981ba183a740c6a723aa466a036ca0900da31bc918907911c12d4e8398fd916a510f6400843d04363dc459f4d69890635a2730c83b090223822a4c7ab0a9231fa05ac0b5213138fe1a080d906e537be434886d1d0113f677287470e8a084c27e4de98a1218826f0c72f0e6210626e8c87b10f2142c8a84d85971a141267fc2350a2a3a82643c6510c4a330c0754bd381fe221208ecea502390996031826496af20bc5ab48358e2220d25e2c0ff1e0d2ece1db8c868dd7059c37547938f263c4a59accff06b117f61a685fc86db0d241b645f986a23fc21aacb3501e103fe2fb835481e30d4c07f408f81e2023a0b0c161011d056e0ad808e82cf059c04740e781ce023a075c0eb011d03a6074808e82db05b404740c5818a023a066c0cd011d031e063808e86ab17e404740c38186023a07fc355011d032e065808e815f02bc047401f803e03fa0b8c01f02e1007600e8170822b007408a4bb1a20a2b325b6cb7520c52cf60e48704964f4b1c5824b13809e2c9a532cc9d0ced28e61ac8d148faf19dc3da8eb3178919de33b87d693272aac7e28abc9227237c93791fe8faf204400c87d7160a2bcc7a08dc28faf006429887e90fae2aac6858aa88faf1f5c00c87e9166223ec1ea8d0b159923ee4448ed28faf349c444853110261fa45718adf1dae2a5441988af0f3632e456583d51fa60e1c5cd477181f62a22345c0d1020a051a33bcd270f66194c28b8051189e2f122fec22d041516f66f48dfd011d14c644483cf1da511e63f18ade831f134c34584cc82bf22b444585bd1ec2023a02eca3901f900667da815f003220440c7866116ea05d43f48479007a17f402e8ae515762b9c4f38a570a622b7a02ec7e910222dd40ba818f02be006423c803d0bfa00c440a8de1102619dc5638b0300ba20cc55a8ca315ae447446f86d516260d241e485fa8cef13d432185e3007a2e943b88ac1160a298c68690531f5a19da3b8c6430bc62e9401e879910662ee46158db9253621740d882f7167917f64fd85fc88f3057c00c8811031e2dd40ba87e908f227ec51b85fd94d62c3c5718b0d16022b1445c88b708721a9c6378f1f179e39246b4891c82c7058c0474479803211e456f801910222c140c78ac116ea05d48298fad13e6298c5178d0d0bfa20e433bce731c9235a22fec9f314c628bc46f8f9911c111e600c881102be063c3308b7502ea1fa423c8ae515762b9c4f38a570a632c6c419885d116e3eb48c1447982be20440c78b7502ea1fa423c89df149e2b1c56487991066237c45c905310be1dc447082c71c9a3efa23cc83311c2057c00c87e91022063c23c883319462dd40ba8031102a3784409853115ae237c36a8b1300ba) (ReplayFast.packedGroup 6 0x31bc4a4895d125624cc3da87711666199469f83b701ca16843028157010207dc437466583d2199410f477195c63dcc3b8466598c605ec1ad83f304c646148c5836b010220ec0ab866511c91ed65988c630b2211fc618817b067a3ce41048437224619740148915125624644a48c6f0166180407283b7171e07a47e5821f0c2e1ff451b90e28cbb0dc41ba83b5076e00ac0f4877112322ccc75d4209886e0cf41048a570cba29bc5038a53166211fc3f48a6b1666462c52f8a6716ca1c9c068837106ea0ed410687b5148d2d96602923f14b5281e1048a570cba00bc537465d80ae014c03e807f00aa01ec32e91fd162a272e3fe8a6a926f03441ba820d23021d8c43c872722ed19761048a570cba3ed452d465d8bd62c5419e886f0e1e082452b87e90cba082452b851716c919761de84ef148d082667d86010d3e296c1048a6f026a197406f8a6114851976300813500fe01f403d805700a6015421b833d06e20dd41d989cb1486197468191fd043224da4e5c3bb126f450452342098bc63f2c523833d086e1a7c58a87e9111a296c34d886f041203641ba820d0e7a297c81787630c863a12104c33d10de2c5452d807d00f6014c104893712b2055c0fb910e84130cf44378a470fd2281c4e58055128e185c6398a531d9223f4390871d1f86299c5318a5f041203c42a44ec989aa1c5438d80f114be152453146178e7a185a26dc4db1d914a064778b5aa4e714748924a698a1229a4313522180e2005a906c349236147e63b7872901d1455e07c8b7e96f3229c5bc4f4d8e2e377a75dc949043d3a9e436833f200618325b3c88106762d9a4e0cebb12510b1e10c87a5077a270490682c72042455a4e0c919122a25c448692210899066e5fa819b032e27042b980ce9ca7222c3439273075535ee07586269aaf445c46b4b2391521af446c47e39d4e39140e381351aae2c8c46f926b1d2220cc3f18af4964745ec66884030696237c5e088af24d604d457787710c8a22241e78cc720d224845914d57826a3d340e381351c5244a436c8bdd9f7a2bca197ce2922521b641978af28fc73ef43fe87e3116d250e6158af48cf7053c09a4531910e2f720e3c15f0f662eaa0afc5311d12057c5e081c7013a250c33d8ab315563424558494395e62c3c6848b0a8cf719ec6e18aee8cf747e45668d0915a5071e5e0894282bf22242988d271d121ecc39381c7026a0274456801902be11cc8c08d05186a2fd4518822b201214546bd80790d1a19ec427819d03a603f20e3c531038e100c8e38fc50b5e2aaa0e3ce890e4e222469385310f6609241a888af1242355c73587e914ca2dd427c850b02c2032c2fc80fd092e109c21087d50852064c72981c70a3a1b54949928114f219147bc529391722b9a940c8b91fca2a326abc7271aae1d7293fcdc315e549de576869f15c10e0e393838301da2dd43ae526f8bbe14542a7526da5021f72933c72720aa20446abca310eb6355c3f24e898f663a22921c727114e415440890090eb6277428a850b01321efc68f5063915e0d644424b4381ee2d0a3ecc889115e09241a88dfd01fe0acc68f90630fb100de4758036a3c706f400e4d1f8fbe1f942e5857496e71964363927f11b621ec1458621032e14ec0dc813d0e191f666eb921e834f1f643d987ad0806478c1d98d1f0cb22dcc0d351e395f2478c5594b739f662b3c5498aa704320cf45b94e139c26215a5becb7d0269487e20f8497092a005a7dccfc5080538de04c80950dd1250e933840287cb0f944a141098212041c5964d0f910e415c66dc65322c2145c07f81fb189932463928fd69897023c1c54bc1989612ec90f8b0e897712ec4f68c4b0ee22f0477680df11660cdc648918508ea19048a08cda9923343c1ea84bb13da312c3b88bc11dda037c04e8d971922190484c4c91866e221c64888a09a1f12ec4f68c4b0ee22f047768a6b13f628dc7558c5308822b1404e909d1b2d2f066488bc089770cdc25d8e371d5512ee25d926d1dd912ee6258337110e110441584bb0e4a343c12e80ff22dd312e19b888719223ee445083db18953ee632f8c4b99222f0492189ed105e34c490f8b0b1dda037c625869f15da027420191411f720eec54e4c4b905e487c5858c4b19222eaa936cc91066e221c3278b68a487324419b88870c9e22841e79242a4c31cbc398808ea487324419b888717c23aac776882f243e2c2c2208337166247743f48fa2a4772e6c1c38412a43f11c419b4d9795de20bc5764b5d96ba1d2260fc64f183d1d3e3a7862699231eb419b49a58c9e324445042019b2e0802045c8ad11120d4404589a4a2cf47140474d238a5e18aa4d2c5f5115a22241248f61134a05b42fc86971942005c8b38d2297ef229c4758334834f2b445808889034e2a6c19088551a0e23ac5fd87b3155e2fdc57a921f114e0cac19a842923b6129a90fcb011d9a2bfa727c7a71c9d3af627f8748849b02641268f8a9d0f20bc75a4e5791061882697d117002e20341298d2e98bb1ec462e4cbf88ce063c1c44c0989023a1a5a6c211123a41e472b44bb95f212ec5a68b0e8977193c75e8ad5111203ec47584bb113e22ac1ec8c0908052d365838c8f15f12d0e5a18235169a189c1c58511069d2d0e1c68cbf0721002607280091685485e458809d110e17d444241f3869207ca65fc881197e))) (q (q (ReplayFast.packedGroup 6 0x335211dc03714e6028c03f807d00f6015c02980a500aa29ac11d91fd0ffa1e84433423b847600dc539873d0e5a0ad413d8429188a1d7215aca6b04761cf439680a3014a221c3ae8a6f0fd21e94433427b84f629ac11d873d0e5a028c05282b50eba20ac3f48862856b08ec525873d0e5a098c3ae8019141612d43f3427b949600dc539873d0e5a028c05082b50f0e09ec30342b584761cf43968dc484f71cb439e83f50476080c13d88af0556104c15a884d0faa3f8c3b1816702ba143a15ac72d0f0a0ad45ba816102ba14ac00b42b5915e1d8c3ee84e50b2a05b4842427b84060ad440a875c8477292c131807f00fa01ec02b805300aa083416191fd047607ec535803714e61cf439680a3014a1ff43d0827b14de221c3c3882b10c1181e5298441076a12b2161ca6b1496098c51882c3041a1cf439680a3014a09ec53788871c9e39a43f487871056218a161c20d0eb229ac13d8a6f110e1cb4131860716920b0c2fa81c68587418c16146078e5a12d43ef87e5109a277225ac8af05873f14527427b877a01063d28ece806f010452f872d0e7a20443ad84f904c600dc537827b0586339c34d86d12336295a161d0552486181c161427b84c61cf40208a5f0e5a20443ad9055114e292c9338a311b9a1f7c3f2884f0b2a3f2c00b8a4f0d6e1b9c59a84b52311010639e827b14de221c5d68a53008211ee1d983c11142197c52140418e7a09ec5378887175a294c05180a108f60104527847f095511ee53587a10e72098c8e0427b94d61e8439c88a704c6028c052827b14a61efc3e188671b7247043f4847b11a51f0e1e383bd1486292c69484670f851efe13d88ef14a509ee53587a10e7a1cb4051809f078636e413d877b905609043bcc88b0f0d1cf649b87bf0ef60ecc44587a90e5a098c1e183c7077a294c5218a4b08ce42e46f983490712273c6aa8cf50e7a1d3c3bc90b68f7f29cc02a805700f601f403f80530f5247f44e58791014602943df477b8ef624de3d68a6e925b20ac6dc47b591d60caa3bdc05500ae01ec03e807f00a61ea48fe879104c64704767820d069229ac4968925071e1dec3da8388925b191c3b892131485249621480a3014a423c52984671df229ca481c5f711cb190c52b48bd8a12189a3dfc86714d51ed60688791013e0284052812b14860f7c5298d3714d51dee068809f01421fa43a187710256290c53580f70ffa295c5398615114e36223b8c6470c86295c07b8a4288f70284214846708f6294a3a7c72d0f1e45141d6473d8e5a1dec12e825f01d2005c2b787dd0fc222bc76a87bf00ee0df2333cdc314b519766e18a268c2f393419144379ef6033a203c3491dcd0dd61ee892686d70cc403c42098c9a21d460e41f780f242cc60d41a989f218aa05ecb15086e22ec2c881f7017a00ac0048209067a28dc7e581a906d618044e684e1237221ba1b5c00915de28dc07283f306b6461458a84371176164405e82cd0fd200ac104833d15c63c8c328817b221e07a41b58af9205e24dc76d436b859a00ac647873d054221bc4ae85ef0bda240a0fbc0bd005600240728209086e0cf45868a3715123f2c58a88bb03520efc4e88dad059a33a20d4c0bd162a0b3421b88bb0b2200ac104840723e1055e07f912e828b196c0a240bd801210dc69f80e5161a0efc5448c7315aa0cf41ba83f306b6461406883b303c245c2004c0e5041210dc459833d06b60fcc58a88bb1b4241b43f485910ffa02f430081a90d4a07dc69f83750052241448c892d12ba00241df83bb22b62bec0ab8aa083ef06a421b8da120da22ec58a859104121a94015891912ba0dac3338949067a21bc7e58616835302f4300843711762c542c8906d041219740fb802b03520ef47a48f22835319740fb8b150ffa10dc45d906d1b4206a232ec3f306b622cc0728b150fd21ff405e915b15f607e40abc72709dd02f610480e50e9e27fc572839b124a24cc4e6865d086e22ec58a833d1f9602f40ab83748e9f197458a87fd20da10dc6d088bb03ee3f2c0d4c0bd02f6443c1b581e92126256205ec02b162a1ff421b88bb0b2241b46d08209067a241448c84e1127225244ae886f043e0dac05e81e9035107de21b88bb162a16448368da104120cf469f8375077e00a40c28905123224e4496895d0012055e30280d910de055c242848703ee4a120abd1231862055c0fb465d886e039445d8b150b2241b46d08209067a198484e86a5135a279c511890512322454496895d1f96101c69f8375077e0022203c43711761a9458a859104120cf432e874e86d710dc19e8407221e0bcc1b5474f89c221ba33dcae30ffa2b72332ca3b13fe2cb232ec6670be207a488744e1859a450c30b43b790fe1d3a072c4e1076e193c0728ad5162a1ff45678ded1f89138601783b682af02040ab43b789c219ec1db44e1876e03942708ba915a9138609a88870eca10dc5678e7d0e4a2c543f4875d041a34fc1d98ed2876f039445983b7176233ea1dbc14f01ca10dc19e83b709c22b6c5748acd11e2043c5408f911b262a5a270c0e506b60fcc2708acb20223b5a1dbc43711660edc4f98adf145e2bac23c9137117a1fcc4038809041210dc19e8e2f1f861c5439e815105423b8c82343b7867a1c446c5886e81cb318c23f8c3102f62cc42c89123067a3ce410484370cba00a40598919122a) (ReplayFast.packedGroup 6 0x290c52b83d7015621d407f8cbb08fa4862055c64314ae19041618a5302ae292c05280a30142423c25580ab085210ac23e8a73149e1b1c45588d906a2107c210823b85ae01120ccc1e107a2196c3db862d009e372414a811124de01e40cb8199184e005c2ee8e1d0c0505be08291e682af00dc52383cb02ae05bc5218157006e291c052809f014208ec52f8b4f01a204aa11dca4302ae029404f80a10476290c0ab8349006e291c1e580a5013e01fc03e807b00ae02840298055227639cc09580d1071602943ca892514d508ee082812884470f2c3db8d6e82af055c3238a4282af0d2401b8157148d052e1358222814b028c052814b14860f14529827b14d608ec432447b9036433213dc27b14d5052e0a583b302de292c1dc8a53058729ac11d82b59b7209ee4158037148e20bc4198a6714c61cb40d742778e5a095c445878f002a31fc65d8cfd01e108ee01b8a470f3e1e6452f8a6303e70d542a4416f806e291c1a4888d00fe01f403d805700a601540f9826b0476196c0b787b114d639cc01892c714b505be02792b501d213a40b742718f6e4af2135cd1b044a03fa0f9c037148e0d24111823b01a2295c2f1807f00fa01ec02b805300aa09ac30884f9195e1a6c13887b114d607cc739427180aa015c03d807d00fe014c01b8a470cb6013c13891fd014602942a78a6b0bbe219c15a87e90fd629cc90488a714cd09c63db926f046644343b1426b806e291c3c88a6b0f321e7c5318a5f2566336211dca57006e291c909822f044a196c0278a4d028e01e40828f7b0bbe141c9398546844703dc68d822f225d052e01b8a470296294c1e283b91486292c1a481578c861dc452b8d1b044a08bc0ab414b8c820ecc01b8a470c8e190c5218a57009e0784316814b01ea044411d8223120609ac8598d2f0bba464a135c037148e013c31681e1029603d411d8132844708ec20c824f044601e45d385df135e153c3d88e0884470cc4111423b8a26142403c84190662093c11141ff81e2142472b404186a2438201bc07b00fa015403f805300ae00dc739804114de1e7453581f3906636e2087c34908ce46c2020c659008229cc475803716fa296c03d807d00aa01fc02980571ce64b1c535404180f601f402a807f00a6015c01b8e7304c622cc5358041149619643f18fbd096e297a020c65914d6010452f87b300f601f402a807f00a6015c01b8e730f36043c1068a6b0146029443388650fd23b645e0410f94d6010452f87b300f601f402a807f00a6015c01b8e730f363b3c1d98f88808301ec03e805500fe014c02b80371ce6086460a4037806e08ec537810f149607cc43e888100aa01fc02b807d00a601ec901826314d63b341388a5f03fe1e9c7358759008229cc475826a80830104529810f04f6292a138c2710477015403f805700fa014c03d80372406028c052850f14d502ae220908e808329ac0878a4b029e29bc05581f311021e9462a87a90081043e1a481f2815707cc11d81f304ee29bc1da8a53015623b40878a72815707cc13b8a6f076621dc02a807f00ae01f4029807b006e480c44e80ab23fa29ac5e087eb058509de1de823b8692292a0f9c05500fe015c03e805300f600dc90181f3041a08ec8fe871304ee29bc53587eb167d09de02a805700f601f403f8053047647f40f9820d04ee3b3c3d08a6a84ef015403f805700fa014c03d8037240608ec8fe80a3014a09dc3c88a6b17821fac43042778766221c44e847b11e2294a11dc23b03e61ea4392820d04c609dc53788870f16336c0e3427794d61ea439287a51116028c04f878b048209da11dc05500fe015c03e805300f600dc901826301460294535823b038e29bc287c7a5105e219211dc7a90e4a00dc28b8fa321ba431c11d8a6f17823dac2fa8666847729ac29481f3041a1e9411d80a3013e3b3c13b83b3078609045299117075108ee43a916e83e707cc525823b14de0ef428787910f523152287ca6b077a1e9462a872500810b0e05180a50f222182087c27b14a60eec0878a4284f711041da908e83e707cc138ca6f047700dc535805500fe015c03e805300f6480c5e080a3014a218c6dc87e90fd61e447748a5e83e7015402b807b00fa01fc029827123fa00dc11d8a7303e60b0c9018c8f08520e24068809f01420ecc09583cd148509c611d8a7300aa01fc02b807d00a601ec01b92030e4a09c479983b304f509c605180a50f2229ac3f688668477143c0f980d10586027c050812b148608ec138450f87660f0c1c4846714a507ce2878a43078e07ca298c7250a49143e2728a530786423c21483cd072113961ef838c85870b0c1d9877107190b0e3b881f3806e07cc539838f047710a4233908f14a507ce02a807f00ae01f4029807b24060e3c2148da114d500de445873d047600dc0f985310e5a0b0c287851d069236a452d88ad110a2fd427292b68a1f1cb43c284e5925a29aa161c64114de0d2416187710c8e290c25ac3df23523fca161c8e514dd0ad605180a51df107ce01b823b0e7a07cc2988a6e83e71e9453540378e7a1cb452981f314de0f0c01b8a5f04f729ac020c0a3014a1e94020820d10421d7201bc1f314de00dc53980a3014a1e8c77c8a6a83e7221c529873d08f608ec4438a530e7a00dc539872d211e4864214843108fa293c4518349115e16f40f9891f20c2)) (q (ReplayFast.packedGroup 6 0xe401b9238922f00e401b9230922b00dc01c8b568ab300dc01c855882a300e401b8150920f00dc01c8f44920b00e48104903807200dc83c4859806e00e442c48fd806e436247cc039006e368a2f8c0390be123d601c8d64804b00e401b8024828300e401b8140896700dc01c84b287f700e41fd48ed806e3d4a472c039006e3cea45ec0371f91227601b8fbe913300e473f488780723b9208ec03700720472430c039006e3cda410c037007239223e2c0371e4513ee01c803709f5003e01c800e8f8700e447c47bf807223f23d3c03916951e8601c803716551e1e01c80370f891dc601b803912391cf601c8037120d199e01c8037122d021e01c8037010d197e01b89048cbb00dc48c4065806e019231fc037122918f601b8b508c0f00dc6374507806e39ba272c03911e90a7601c80370539134e54d8a991f7a2a7a25bc65b1c2d12d61d68bc507510fae859864d12dd01763d8872d00b90da674a841885fb0f7405542d588a2226213cc79d160109ce1a782728047119c65f8b6f007e21f4011427381d20e2a11ec2fd12ed049e01b864309ea049a09aca950f4a2b8a093d03b21b1032634f8cf880770d3c4418655007500fe26982dd16dd00f60e286e8807703dc45e4039807600e41d982d51476032451f83eb143e04d4517888b069200f450783c714261ec40f9877504ae027c51580970a5210a43a78c8f146500f601d834906d20fac50f865501ee12d201dc03907660fac50f82d5147604d45178a17077a0efc5098a0f0f62013c1aa81f304ae31fc287823c80730b5451d80c9147e0fac50f8369026a28bc01e8039007600fc32684b71426049c3928fa30a2e1ea486091610fd21d7c2f080ff041a18ec0fd82730c8e35ac45c8313141e10a46ab4127896e284c1f58a1f06d20b5451d803d007228ac28387a3142e09e4106863d0c0e049c4418a0f01ee139231eca2b019228fc3fe8a368c0f12dc5098507142e032451f8369024e283c6959262824f12dc5098a2b007200f416a8a3b0f4609e410b803705aa28ec0648a3f06d2180401c803b1386191c48d8129024e21a42f5817d116e290479144b786d219341f58a1f05aa28ec01c803b007e181c50b810d07ba283c25b8d4b0c8e18f409481270daa07240688ba72571181e0648a3f07d6287c09a8a2f017a005450d45fb869e17ea0adc0ef02b60672064c0c907d6287c1b48135145e27a443d916e81930fac50f88ef06d21b1c77e8a1b0c0e285c19e80c9144e4a045198a2b0e263e0a303c60714260da436383eb143e04d451780912199181e1f58a1f14560b5451d803d00721e8c3038a0f078e18fc50b846704f20834906463f85aa28ec1e38a2b0f4600f401c8de68c0f0b5451d8607142e0ef4283460786d21b1c32883eb143e23bc0f0870d2502433407b83df217633c2283ca2b05aa28ec3d18e26896f0b5451d803b007e178483543eb85aa28ec1f58a13078604d4517888b06d200e401d84b70c0e141c507891b0bd6049c51380d10c9a3b6a303c369026a28bc392864d0f52145c7da875f144e3c5c1b48135145e458482b81fb01fd12de16a8a3b07d6284c1e18135145e222c1b486410c8e283c25b882b0a0e1c943d491610a2e415c69e80fe8a0f0da416a8a3b007a00e451587a31c4e09e450b820d07cd12de16a8a3b0c8e283c1e18369096e28ac3d18e270cba432450b44b786d23ed432e43eb87d604d4517888b1c7620ac39283691946197450d85f524510fae5158135145e095c3d8835507d614a429384b70a0e283c1eb8e531ef6143e3988fea8a0f0b5451d8369007200ec01f83c50c8e19346d481271d32289a25bc135145e0d5416a8a3b06d200e401d803f1eea448423e83b307ae283c3238c05144e1934359863d024e04a436a80d10392348c38243eb826a28bc3d8825711161e2c3c4872d146620ac16a8a3b06d228dc6408dc309f2333c513436994460b549258a3a85ab04d451787ad110e19646838a3f06d22f8451b8a1f07d60b5451543eb826a28bc1b487ad1f6a343c415865c86d304d45178659007600fc51185e3216a18fc32286d9141e289c172809d142e286c23a8fc485ab2ccc8158a168587275415982d4800f08cc0038762852b0da445d4135826a289c2f5803b007e1b6431f4135826a28ec01d803f052a44945114295826a28ec01e803f1f6a356451541358eca04d42fa864f0d6628dc15a8a3f1f7a0a5215ac1350c9e23ac5be4295963228aa13dc3490295027e1a48257227e0f2c89d8feb1bc20e2a03fc7910eb62c5a03ec2b30556059c0ae856900f101ee04b921e80af119c4694055a10a322a029c6a71c49009e01b80271f42013201bc09f14de09ec0298a5b006e04d2029c05314d500de01b90a7148d014e03d807d00aa01fc029805704f64b1c739427b806e291c04f89bd14dd05be36886290a3214445d78f5082c31e7c3f5885c82af3acc58c40ab8f6e08cc1c4888117760d3a052c7b10a520faa050c45710e221dc05040a382c201e2050cd4119ee235204fc0a5014601fc03e807b00ae0284029805502ae292c1618a530156423c255842b08fa293c1a88295013e222c739827b14d5027e01b8a47013e02841d483b107ae05ba14aca6b00f601f402a807f00a6015c01b8a4704ae39cc13dc799056902ae1618a53014a00dc52386470c86) (ReplayFast.packedGroup 6 0x21ec43e88711156188427c85a310460b744ec8b21007a14ec2ee852f061a2c5c7074b2193b2190438687031c6e43cc09e812d1ab60eaa4ecc6eb1c3e32043238a86807b43cc73b91d70b8600f23a8c751032e4b145bf86410bea03fc70a861b1c1a186455589d914373bbc6e147518d8e19043a892c510f623643238b7f01ea055c53b47518ea24b143638f5710fe17d430d87610c8e2dfc07a897d95022a1c6848e1e8ea31b1c962887b110603fc70a88d90c8e07f45bf80f5031629e42128fcb14f5186659a80d110fe21ec30c87610ea2236247bc86b067e0d043a4800f17cd233e1de8eb88f6b21fc31241db87d2076a34ac3d71ef60eb225cc0ff0c4911ce32e896485b30444589429185220b6414943e187ae3722172cd691412178c3218ba518c6225c598848111ed0b0e39a82c283bb2bbc44484b9119e307c1728a8107c207742018695152e2b3477883c11ba62bb43da847285cb0f840ee869511fe2ba44448e2d1de2374c57687b515e63ef44c982e515d5233e0ee869513260f840ee86951c8a1f8c77887b5178911ce57984311cc90f8644483e108e6286c25ccaab03ba100c34a8fc488e70f8434a8a9711fe2ba45778467006a2aac7668aec87c310a40ee869511fe233c23984b907c202b416f808c919f07747788acd0d2a2a5c577885506422a041e084a6897307747d58acd08521a5447f84731eda0d241e783e119ea02ec16f8c41011a00845ca8575097223fc5748af30d2a2a5c577882912fa1ff43f08bc119710f861e78acd03ba3bc434a8a9716422bbc73283c1150203dc1f041dd919e2bcc47f8ae903ba2aac5778b33159a23c47de801115d507761e788ff0d2a2fbc45781dd159a0d2c57488cf15e62a5c4448c0f0c9e22843c88aef0ffa3ef41908aeb0e5a2ec460e838b212a01ec65a4c1d915e116c79e885e981f233c1f0c6950fc507761a5888907c211446ed9271183e07725f7c8cf11122fbc5558c0f159a286e60f8a1a981f23fc57488cf23da1a5454b8aef178235d25f7caed15de23fc57486951d9a2a5a467c69515de2fdc5f78acd0916233a5ffc8390f412fbe34a8a9711fe2ba45768bc123c11a5634a865917de2bcc47f83a297df11d4575469591d61a5247fc8ff17de23c45664bef9a4e327424d805117de2ff60af87b30ca613c25f7cc9d038e3e8c3f4864f1a063a2457983cf16622aaa33bc7270cee1f6247fcd9311fd28e60658a3897c31b843b848ff91fe071a5e2cdd315d92d7e1a58b5e97771e1c4a78246862f0c5c28c82548b7716ec3034a0793ca431214cc29b0532281a25ac065130d0d4e1a984b48b8349445f744f18a2e152c2a785c109e2313c6f54bb191120d2c1598bd2975b263c3034b9791123d0a5c7cf11093126ce32e89b3101d2e1e3f58ace96fb04c4315434d869a47fa5b2c225095d2d5e1a48dae96a70f8c8b54b51811e18925a5c72d16952d0e07b8b43216203fa100c201181e03fa5a6c42d0f412d2e42687e69693232485689ce9683119c63845118a220d6259ac62b0c4e27e45cb80fe965b1cbc8a8426b910609aa595c9570f412c664158a4294e745842fa8af31e2e343a537c3cb1add29b681a837c8be717cc3144a5190fe294407f4a6b84661edc7874a678ee2399a531cab11a122aca52fd1691531296e39a87e494af168c3ac837c800b1e6400289a9906601ac46f4005992a1e6452b8bb903621cf44cb87a1106626a410388b9116e061c16085830cc618f4002855a94af20cc72691be94a720cc726885e94672f045194a4f8e521cac0744a4b87961edc8fc8270948f20ac19b8a43911638ea51fc09907a2445c5ff43f986a20fe400b4a3b844a0dd251bc64715091bae3238a828a830b2c0cdc1870f89040e2a0819b0bea22c408185730e663d6486982ab222a0b8c8124541833600840b5809511620d441fcc4970cf107166f888b6833705ac0cd88b107f20d6424b8fdc83371bac1ac85f5116207140e1854103363d62375c5f511620d6404b9089038a15047ac857700ea05ac90386eb040645d46dd81c30c52188451b8381074d28de32a8e0c94672d04584419b916205ac2108fdd0ad634b40cd8078945f17d44588511147245d23fdc5f50dca194434785bf0e091b4e15986d28ff31fec3fc8606945730ac5774a2790ee21d47be91a501ee401c5c34a238f7e1e1a50fcd9d15bd11ae438846b11a1286e80887e2942f1e9c30346658ee2181a17ac87521660bd403c4037806e1992270c03709c1284e01b8d4c807300dc01c8ea6858f00dc01c82c6941f00dc8c140b5807200dc05a4109807200dc0844a0b807200dc5a647d7806e00e43eb4837807200dc41b48f7806e00e447b4a07806e00e487244fd806e00e427e45bb806e00e42dd449f807200dc24f49cb806e00e45a9406d807200dc0364995807200dc4ca4265806e0992217c037085d022601b80888b6300dc2d849ab806e00e44d54013806e00e4009406f806e00e40374897806e00e444b489b806e00e444d49c3807200dc53649ad807200dc8014977806e00e469d4245806e09124b7c0371c2110b601c842c92b300dc01c8e2a926f00e45fe439b806e0e6a496c0372455244601c8910924b00e47194773807200dc3b9491f807200dc629491d8072350a091c0370072048a48dc0372409112e01b844a9233)))) (q (q (q (ReplayFast.packedGroup 6 0x10a427f84d715d21d7c0138c248ebf122c0ee8af11166045c13187a51a2e11e43d487251cd61d7c5108a310e7f0e1c20e44dd83ba2bc456d864901be183c35489eb0d4e41b431f89470c2213e4459820d0e7e003427f84d709b6137410f8ae906c61e9445c87e90ec61ea468b84788e7f037c324860f0d521a9c1df906d0c7e260c303873f06e23cbc0f587a68e7f192406f83bf0c1e1a9c308836310de1cfc28248c1877e037c66f92b106ee0cfc3d384470c0d00ce1e187a506422e7c47588ff1182129c82588b50c7a32e469b899b006523061e1832111fe1e944758b9f11823e347ea863d123e266c2d685d6923f0f0c19088ff1182237a47fc44524b123063d283c311d60c845cf8483118123ae40189a091830bec41c87711932181a44fc7710886181a448c8051a2622e243bc1e1079a114424583328013002442c8aaa90ab293c8b642498492047a3ecc08712c91ee68748f571e2641522a9c5530d3a19aa33bc2311e1d12ee2bf849e87b322cc1ec824922f6099e3278ded111221dc51e42498f7219dc7e28403115e12ec1ec835b111222cc124887f0bea03fc3ec82b3241e472465e424987b21ee433b8fc5080622441ec864f097619dc7e284030f7222bc44483511bfa3d7c124826706a222bc1ad88b318c217e419788550c4a03ac0778ff7092e005c0f1929c9123092444488af1ebe0d446fe864f06b622cc36a826710aa18946088ff690ab42cc6088fdc84cf030c13387b48f7312ec6f88b308cef429c1ec44bb87b2193c6f683d91f8a100c459835b0f7219dc25d8fc508061ee46e188fe8f73193c44486b318f222c42fa8a2f1986396c0b647af915e4902322c2111e061dc21ecc0111166495400883d915b912d63778b2e87df2ac406f8a8683af1cc439780e924f9071e18f915e82932ed4834411183ae04440a4411b8db22e94481866d02360552008c6010cb2004494481c6802322cc3008659096a1914201888900223f6c1f7903715662a9c3d6847f114233441d986d91cca07747458a8e87df19643228011080622247dc83ef0f5e11d490847af8f7222cc3d747b9923e00b47f240119166180432c84b50c8a23c48088fb90021191672286448023004481b47af88ea45ea322c8b30c02196425a809d03ba1a7c7028601013a077434f867e896b22245ec87e288e3228c15991e308490ad625a8504834f26243064177816605dc0aa40ab81562e2428a911c829f10ec410411f80aa215402a88890cb2341c3dc8471056a077408f8a9f258e2a6a08fc65900aa3edc5fd88891a0e1ee43d988eb113e11c408f8af916022acc0a781a719d61fa45b9414f97f6047c559865908e22c044448d070f66191457c411f829e19645fd88891a0e1ee43d98471023e2bfc57b8ab1098e191667587e91b9d053e32c8fb717f6222468387b911d6227c5fb88a7172e069a08fc8890cb23edc5fd8d070f66047c4178aad23c22a9a08fc8890cb23edc68387b90f663b345678fb911121964683882f0f22373c3f48cb880ab053c02a88c1013a3a2c3f1889080ab2e447b3814f15ce0154546920b0c8a2e4431b851d0f5a047c93f405580aa2c3c0ee8f81164d01565c88ad903ba053c460888919a2370c4718ac910563a445e0847d0f5e0d4483888af0f5a1cb43f1811f2062149c02a8bcd1bae059e0b38420823f2224415811f17812696280869d196d240e108857f0f411b4e12786d291f726940e742879206181a0a7c287029e23ea4d2c667127d23ee4d2828721fe23ea4d2c64f08ea0a1a4bec5030e910a1e5828287161e4b1c0ee49298bae01944cf4287918222248538929103e26941e782869253429c63c85090d6648fc2fa8889115a37fc045919491f723044448891050e0d448bc88af0e5a483c8e48bd3242e0acc65e40b1816224b2460c8c10f660f643298a7287b323ec1ec81c691831ecc5d588891da60f6443bd11317f91fee5a785e88f2f07ec130415382a61332273c72909ce1d6a3a8c9550f41186e0c681ba8a7703640708a168a5f146449441db81ea076a147c3d106aa095c8a4403d8ea200f43638641111a2c8c46c88db10f6229c45588ef0c4213e48f2828f15aa16bc577428f851e2bdc6848ae8851f32045769233180900f63a886c70c821fa401e88ef11820a3c6678e570c4221fc43a80ff0bee14bc6b8853b1c523a5a29dc53b01ee1804320888d0c363904027824f07ae4afc91e8131197a01e48328fab135e317419c461b8f3e186c37086d91b2e2bb475a8b851c05186e72a88e30b8f097423e81308a77191c4be452f8c8e273c07a818b14fa2a0479684c58db2334453d428f807a23043f4875109f2186c284828f139e03d407786eb1c3e1cd469a9165146d0a3e28485a30c3613e401e88c111de1fa43a88641111a35c44ec88230f2e03ac16e82e105ae0a3c297917723ca13143c8914d162e3f140278f4a898b22348f28b21098a03c4105452f81d61b1c4468a2506b205cc90f86e50b8e1fec347813b194e00c42a6428f8a1213e447786c70baa14ec2ee853d0a5e1bcc6a3868f051e28941ac8172851f22348f2828f229a2c5c398830d10ee334c7e2428f911a4794590828f1c822d545d1886696432c843a28b5504a23522590d0f51559131638787310e8a38a4262403d8fd21d443638641111a32a419588d510f2) (ReplayFast.packedGroup 6 0x219c41d87a5152e0fa411b8a81213e209a51ec72d115e1fa43fe87dd15d216fc4ee8d049347077457884cb15e60b544f58009157a17542588fbd10661e64574885d10ca1fa43f6831315da22bc39387dd0fbe164c15590ef1b3e01e2265c8ef0baa12c416a8aab09962a5c4c988ab08ae0d444f48a3d15d20b4476684cf15da077c8888078899712c41e885df06d723bc4f289a30996077c1b54a1791de1b344fa86cb08d23082258c4b115de2bcc16a89eb0012285a258caef149611f4258832a907f01d436588db139e2f12258c8ef08fa279425886cb107e1c22525c47d1496296e2ef89e494970cac5774a3d8d96167c46d448f891a123a195cdd311de0caa168cae9062607745788aef051a219c43287e90ffa20cc6cb8af315d6229c46d872d0fbe0b444fa432b86562bb250bc48b15790b5616a8aee904f2b6c0ee8af113d6362c04d907f0f151f8638a8b60892708dc57443a3900e18f216aca1715d6222c1d18abd09160b521d1c827142e2bac51e88e30dc6209c50b8aeb147a23846cb882b18320fcc1a489eb07362b6c1d1913f0eea024489d82550296124c2b2811500ee42443f04a3d93d611f4243913f07462b6c517cc0d0735285e41389eb1f7a2ee44198ae908fa237c0d88a17157a1b841cd8adb04460e8a50bc82708a20b545c9840710e221dc1d18a0da0c2104a055c3dd0155209e579810f15e61dfc1068ae9006a2bb40ee8a0d15e1015e477803500ae2d0417088268eff23bc233810f046a08cc23d81df0792063a23dc07913ea11ea182c225152d0b565eb8b37060a06ec16a4595979e01a41cd43a387920d2470c8a9707463fcc20383890b2a471453680ff011e2ba432685090c421a6c67c8aee8b2b193436283c9069238640ee8af1097207ec0fe822d15d21e8c0548aed06a61b1403b887510e20bd4310859514b50e8e1d18051223a118c859864d097200841e485130bbe08244d7854f09860d4c3bf8e0893b306043e243a388c642cc88e831781ee0b66328889484ef22cc0ee8af1076609dc16c8adb07462b3418b8a97078e2a0407b86511686289c1f38349080e0b7c046911d2166357c45fc5df21e50c5e13b8349062e0b6456d83a3159a095445f86c509720ecc1128ff9071122fe16c864d15b50c5e577827705b22b6c1d18acd0ffa1fb4574831715d912e607f8beb106d0e16112838509710e8e0ee8af107860f1454b827b15010b661d182d9157a18040ee8af113d6362c5e7806915de0e6e686877107350e8e0ee864315e10e36742876085b309dc1d981dd15e20d2c16c83a315d208cc5c9838d159a0f145258a80874709dc16c83f306b6077457889eb07462a041e28acd002a2bac57787110f2a41dc3fe8cf9182a22e435482cb08950e8e1d18acd117e2bba1d1c277021a0b660ee8af1152e0f1c1e18a8110ee2b3214ac711244e272a13bc277155507560ea82d884ef077457883b9159a0ecc1de8a97077e2a0414a83a31c6e09da1d1c9d915d606641d149d984ae19440f0804f0f62076c5d3829100f109de36a88df11c620ac23e8aef1b2e20cc13b8aea852b2b6c1d981dd15e20ee456683bd152e0efc5408aef017a0a5455e848b1bb22bac4ec88b90ffa066457449d983ba2bc43cc8429116a416446b4295852a41124d0c7b70466215495e498983ba2bc43cc89eb106622dc42e85890335251e0c1844a8bff1edc3938ffc89cb2a5c56d91d501b20f5c6ec8aeb106613943b69227128d036e06880db01c22a0456d80ff0bfd251e0f38bba91eb0fcc0bec94703ba2bc41dc8abd067a10ac1b8849b1de21b8c25384a923f605f447a80b31e4d251e6688abc86cb077457889cd13d6178c65b8e81195e18fc1b2886f09b61c743df48bf83ba2bc432188bf0bc6014c4f5831b0c0e07745788e611ad22f3c3b848bf8d5240ec45f491f985a01ac6b0885c8f172e9474086648d5b0d5c5a245f387ea0ada11bd16f0a2e465c11b864d22a508de43a8eb30a2e465c3d48c4d1a6608dc82b8d6b11061c9461c85f301ea04c45ba8d6c8be7220c3d487251d6621d428b9197189a34cc11b90570be61e2c28e8d6b146217d407f887b0bc238347a78197084a20ac3568dc303b91ab61f881f9222e0ec4082863b0c8e45622f9c7a90e4a222c8408517232e1ea462687251872095c12e823701fe33646f5865500a217cc07c808f22e601e22f9c5f30d590e7e1cf8fea91831f943ef8f110b963f8a42dc72b1cb103be07f86210c4a144c0778078906f03fc5a845118a222d9a3abc711187a1d5c5dd46d781a218aa304c34912d911e636b929085cb0b94351869f13ce18f2172c9eb15b61a9c31e422183ba2bc40198a9715b61aa435389eb11661fa445a87ed100a1ff411082e524ee18f431f8ae908f21c9c4a689470c1220dc42d8aab04661d8427c8b4f01a2362c308485b8f320dbc7b8833f18f6091c3b642e595b61ff457487e903ba2bc40198a970f56324455581dd15e227ac172422195b61aa44f586a7100a18fc4a387fd03ba2bc4019822109c2087c19f8f310c0a21ba41bc85b034620da304cae9152e18243db8fd7155640641b841a3894e068c256475f95b61aa435389eb10de138445c44dd83ba2bc456d864901be184427c83bf0c1e1aa435380bd157a0d6c4f5906d0c7a24f426e8cdf17660ddc460886b159a)) (q (ReplayFast.packedGroup 6 0x180432887c50e0a330c0ba82e500ee0c0e2c98dc71d1a03fa172d1f71a3d083e14482d115e60a140ec82b503c2077457882d501462bbc3f68aed1056002419583f3100a2b6c35488e111be06c4172820f21de132418983030e0217542e2886510ae1e946ec8a96841f01d410742e585a22bcc142828903b20f4c15a420f95de200c40289eb15b61aa430388b505aa2aac05182770fda2bb441580090656238446f81b105ca0dc43028adb05aa2aac13b837101b203441b781e1014627ac437875f041e1e9c26a871b028a2bac0dd91451a5a40e2172c0a315de201416a87fd15d21fb4576872700120fcc188833b0e0217142c98e5324d90ad60ee8af105aa2aac0518aef04ee1fb457687fd15d21c9c004832b100620144f58a81056a0e5c21490ef11760b9456d89d110da1372172c6010a321f143b0820d0c610ad6574872701460b54555869b0dee41ec15a88a3216603fc1559115083a172c4ee91bc83b30b5455580a315de0b4457982850fda2bb43fe8ae90e4e002419583111006201414482e50d360de483d82b521661b2436282ab222a107468f85cb13ba05c44db8e9b012a076489889b0856b2a040ee8af113d62b6c8ea86490c1e179c30a89cd05690de617282d501462bbc1688af3050a1fb457687fd15d20024195828903c20de4877859d17a90de639384cf099a0c0c1f48379226244542e589dd1d350b961688af3050a0b94807839783ba2bc416a8aab01462bbc3f68aed0ffa2ba4004832b100620144f58a81072e2b6c8ea864909ba27342f391d100ca22d44c385050c290e5e45180ff138d0cae23e848f1772213457542e585aa0b44579800921de2bbc16a8aab0bbe1c0c879864d05c9002657789eb00110c4657789eb115e00260048abc85a30a2457781dd15e20b5455588ef05a2078454083bf0622236c503842908ae2af419e89d115b62d6c468812310f614ba188c1dd15e20b5455582d103c22a0434d86c715b647543248d8b0c1d0b46477828905aa0b446a0899285a323bc051882b05a227d4234833118d6133a168c8ef0512281c2ef870885131fa41428af315de077457880a310560b54555849b0512077c4e78b7f15da2ba41468ecd192a374c429885f00d606c417687d90c2d0a263f4828515e623bc57781dd15e2028c41582d10e12175442e8799051a0a2457542d191de2bbc36689f5139e4a9c6448aec85130b544f4887d115615244c9428595de028c41582d51556126c45b906d1172112426540a381462bba0b0c79d10821c649138ec716ee06c424f40a383ba2bc416a8aab01462bcc1428aed02c20fcc455845713d22ba438987eb1b2e2cfc64088df0426086c1958eb517020bcc4ca416182c2028c57988ef05a20b5455581dd15e20ef41df8a971502285c8794161957a0b545558fc507a20b545558abd067a0a1457680a315e623bc25881dd15e227ac1b5857d0d96365c1448ae90246058446f8429086610d42d68821107d0a261428aed01462bcc47784b103ba2bc44f4846b148621f462d8aeb04821e6463a412395da07745788ae90e261fac6408371167e13e409189c115b50a16051803515e5028e25882d5155627ac1888009157a2804142906d01450a1613b8175089222ec45c89cd030a1fa43fe8adb06ee2ba407f8511041a1c9c68a8761209a3652051c31105a212c416a89eb00122af44578a010af21fa43fe8ae90e4e1f743ef82b10b061c0445d842900fa10841ac84e70ade2ca400b876103b20e5c1448285099101f615882ab00fa005c2b2908301451c064f588030c0e252c31e82d515561a6c3e286010e0215fc36a85e309ba180c540470189361e842448c188b070ac415588af033e005c2b2908301463f4a2bcc8af093622e445b84cb10662bac39685790d4e2b6c07f92248af310a40ee8af105aa2aac4f5819b0c0e18041a88015083e2a5c11e88d71502475426e8cc51131132e0ee8af113d6237c47085790c7a132c4cd80851c9a3e6a2bcc1dd15e21a9c2c48adb13122174575823705190c460ee8af105aa2aac24d89eb15da1fb46cb906d1b4234046e98c950892124c17984cb0d4e2b6c34d864d0621132e0d886070c7a1dc44b083fb22fa440c30b44938f961f3438f85830b662eb42ad431195da1fb40ee8af105a20b5455589eb1b2e00145758d01192a1b5438281e105ca1804507816109250b965408adb0bc61372168c1dd15e20b54555849b0baa132c57982d10e021bec836831115da365c3f68da11a020584431910308922ba430b8a9712c2055c172431185aa132c57981dd15e227ac0048abd0af212c451e88b90852209c18887a5002a2a5a413c8af0e5a209c03c82ab19d9209e2cf89c48623175416a84cb15e612c44f58009157a15e451e8867062622e421485dd115e209c00b82b104be0c422bcc1dd15e217545758fbd10661e64574885d0fd21fb457688af0e4e1f743ef85bf0b260aac2bc90ef00f2005c413c15d08250b4626581dd15e22bcc2ea82d51556126c83682d115da365c3f68dd3192a218c88181b105da185c5f0895e85a3268c57584cb15e60b544f58009157a12c43968a3d117210a416881df03b2209c2ed859f2441209e4578079146a0aac2df857502e21072168c1dd15e2132c57982d5155622e421489a315d641b42ea84b1099e133418982d110c6) (ReplayFast.packedGroup 6 0xbd6109821909ca04b216ac03305aa2bca142c03315e610a414282d593ea11f457780091de20d44455841f2222430c14b8aed1b2e2e04574428583ba2bc40048acd15de031c142919b093a10a40198af30c86178c46d87e90902120c77890e715d20a34280891f14ce219a142c42900662bcc34d8009044337747784033818e07745788009159a2bbc30089eb050a10a422284430862110424e8abd15560b5401982210d4e2a5c17a8839122d0bd60ee8af115de217c738828c85ab0d2c06381dd15e22bbc23e919b1a02411457680d1115e228c66a841f00fa22dc27c80c703ba2bc4577864313d61fa43fe880315d218f431f872713061d6c3b087dd0f2248b4106882b152e09d443282f707f63612142c8bb15de031c0048acd0c02088445c422b80da110c7d4420f913221bc1a089ad02030404308415b8c16046448d41578c1a1d2410d891a825b190c82281190c22163427f86070f7e0d0475141238ca20f345a140c7818e2bac56d8009159a07745788aef0f32055c5748711025a083c0ad86c7050a07745788ae915da1fac3cc89a9105a2af44558ce711b22aac8f084290772048c46f8ecb14a60cfc3718bba82b7056c579420f95d22bac5778bdd0c9a2bac5778ae9025a08ac85981ff114e03bc46c8735050a2af467390e908c20acc746851313aa23042e5862b041619d442b8e0d047e083c757428580123ecc566422b80122b3403b80731f7a2bcc2aa88a70e46482422f80a2825b2ba4577812d045620645ee422b825a2ba45778bdd21661fa40048acd0c9a205c4e7822b01df03fc6f480ee845708ac31584f91a6908ae3c6819701f23cb4051412d8fd22ba4577864d009200245668aed103e35c441686c703fe08ac41182f5174e144c310862b1aea03fc54b824f036e078c1eb812d075908ae00482e305ae08ac7788bb8845722ac6e5841e82af031c57581dd15e22bbc56d822b0fd2055c40e881515e60014576415795b6031c577822b0fd22bac0048acd0c9a42cc0ab8a9703ba2bc43cc90128457145c0ee8af10c9a0024566822b2166055c4e3862b152e21fc07f80d107861d84106822d155618645f98af28457145c575864d00122b340ee8af105122a5c1e182d504561d8443988810e561ca41db8419050a17a2115c64d00122b34106822b046a03fc55592c51e1a2bcc0688bf285ab0a2454b851700122b3461c910710fe2bb4962901f15e50a263db867682b71ce44f58aed038a3c646478a410a81031e4458adb046e2ba4326804900122b340ee8af115de0a3414486c703fe056c54b83c306420c1416a831105021cc40638abd1de2328c255882b0392426c3c740c785021cc401081ff03ba2bc411b828d15de222c67387e910be20ac6cb80c70f1e14a433a4311952e2bbc4458ae91556264c76688ab15da1cb44b680ff0d5a0acc8e6823f00e632f2182c1dd15e20f0c11b8ae9048209747e0828104322aaa16ac1dd15e200245668aef1116012416a8cb91faa328c3f487eb0baa2af457687050e5a01c40db80fc82b7193436381ff00122b343d8825702b62af447a8aab050244fc1e5850e85ab20ac7848d9682b7095c3d8864d0d8e07fc44580490012056c8748ba70a26177c0db8d792279056e3d882d11156002402486c705aa056c46c42d584ae1ec432681ff1116025c2ee91b5075e1c1471c869520ba1ed20adc2570f6219340ff888b046e0124004921f13920b5c50a91cf05aa2e9c411807900ba37f4159815a85ab06dc0c48cb31c690b4622e809e851307745788009159a2bbc11b828d11162ba4024864d13d62bcc47987fd166633e4555869b06920a04383870323d23034398825d0bba2af47e781b7060a3e2a142c0eb011e0fc2141c1dd15e227ac2f1864314121e2a140c0ff1bd220da0a1c2b10e4e27c2063ca01222203ba024c04915d61b54515404985022bcc0ee8af115de34745e586d5050a21fc43a88830092050c0638ada828721d443f80ff04a22ce2063ce9d1982147408282830f090126441887b10ea21fc0048acd1a3a0a240ee8af117961b5454b87a50642334464a8abd15da280419a80ff0de21bd456d8e9d19821474082878f0482332413a83ab0092083415a8aab07e208640a18ae90b2e031a15ac3cd143a41847ff428585022bcc1428aee8513077457883c307722a5c89f8aaa850b002456686d519a2325455e8aed0e5a22ac912428183ba2bc40048acd15de34745e586d513d6334464a88e311be303455e8aed10660d444578a0115d6222c396888501fe2b6c7408c99122d083e1a8921f0c36109a0bec009159a077457883b304ee0f0c1dc83c515e62a5c5558a8108ba0e241068233045e27d428d8b3a814705f4555400981462f2c00441d98bde21ba0c8c7930f323b343f58c810f92217c41a819105024142004caef01460b5414482d115e60a143fe87ed15d22bb4004832b03b20ad410790ef03c20f4c0cc8332841f083c14482d115e60a140ec82b503c20b540518aef0fda2bb43fe8ae900120cac188880500ea0c0c56d88bb08520d941e984130666363c0dd912a86cb0b545558aef1176028c19586411d820d94575884d06f30f4c1a88e52860701dc03a865121660c0c382420f85120b44579828503b20ad40f082d515de1ff457487ed15da1c9c0048311100620144f5869b041e))) (q (q (ReplayFast.packedGroup 6 0x3ba141c7e50fbe172c90f4277877240fa11cc8312211088610c9027119e0dbc0c1808883bb0d241d68c690bd105be314816f0a321d6490441d98e6a335a0ddc8bd06820762085c0df021505f61a48baf06da37ea0acc3cd06922ebc1b68f9282af1cac3928873149e3dec1e687fa828f1e9413e40f390d240ca06dc7291f09031e1668ea30c0e26cc3888213113221ba05fc3410f7d028e17b849e809311441a5838f07160f7411c403987920d241d44033939e232c8784025855627d2004c0391556028c579800915d200942be8baf0066077457880c715de374c06d8aec801300e455580a315e600942be8baf03ba2bc40638009159a2bbc3cf87ff0a02466c2c48d370e960c1c54b402580722aac0518af303ba2bc40638009159a03cc5748025017e0f0c1e28a9715020d240ab80490e262bb440b8baf0a3501260ee8af1018e028c57980391556002456680f3051a02fc1e18a97078a2a040ab80250fd22ba40248747041a04fc886865b1196167c38140bf804a1fa40ee8af1018e190c0048acd01e60a3457480a300722aac01989eb2082056454b8147017e1d1c10690971236327c82240bf83ba2bc4063864300122b3457780f3051a178c01287e9123e00cc8208ae913d621ac38b87151cc235a433387870f421dcc49c893f0f7e10b405f84aa82b3077457880c70c8600245668aef01e60a342f180250fd2247c019904115d227ac1908cb91a6e12ac0b9886b0e2e1c5441d8d690cce1e1c3d08939127e1efc21680bf839e03540838159017d05ce3a390971251051e01c83cb155500960ee8af1018e190c0048acd15de03cc1468ae900722aac01985e313d600941d981470e1e22045ae817d09fe2af42008d0d1ad23d34437878702430d143df402583ba2bc4063864300122b3457780f3051a2ba401c80a315e600cc4f5904102e61a6c4fa919b208a0aec27f863d0c7e24f449581bb152e0c84255837b01aa0484012827c8377028c5798039155627d40d0c46d06cd05ce0048acd03ba2bc4063864315de00cc82080a315e600e455589eb19ce2af42008d0d1ad22d320a3c1dd15e2031c0048acd01462bcc01c8aab07860f1454b8a81028e055e34d89f5208a11b40688b52828f002456681dd15e20f0c54b83c5150200e45558a4d009e2bbc1a4817d157a0ecc0518af30066374c6518aed105620cc453872313aa2bac4e48c5c81e7028c57980391556077457880c70c86178c0048acd028e0ecc1e183c5152e2a045a7823310aa03440798b7f0719051e01c8aab01462bcc01981dd15e2031c3218009159a2bbc4f584011ba641045768d690ee6129c21480db9eae1a6c4fa919b09f244d201cc0a315e600cc0ee8af1018e190c2f18009159a2bbc4f583b911ea2af4455904102ae00e457480db0d96206c46c8429080212a425387730dc6068431c403982ae002456681dd15e20ee4063803315de190c82088f5014618044f5843d1236466c8228ec1199a12cc06891d500720dbc163865b152e10041eb83e1009e051c0e4810509563304371877282af077457880c715de190c2be904301b62ba41468b990ffe140454b885d21aa1d144158aeb0e1e06ba06dc009159a2bbc47a8abd01462bcc8748351115600cc6e98aed1eae204439386cd13ea0b9415592410ade487a051caef006609dc0048acd018e412c6b48e61050500ce01981dd001223cc06381dd15e20024566803308fa190c30089eb0902120c77888ab06a2055c55580a304421a6c36689f50d96233446486ff0dee466c8228ec105763f748888173083e13e406d91d50376365c169876316262f3c3c88d05152e13ec7d38aea8147055c5558009159a120c24088b3018e07745788aef0146190c2f189eb15d20a1421e87ff05ea18f448d892f0f4233347608efe8443055c555800900663bc456688b3018e07745788aef0146190c2f189eb044210a4465845f21d211842be82af15d20a1421e82f512360c12157c8ab15de0abc16a87a90a610b5639c857d155607745788009159a2bbc0248aeb106625e416a83211f4e3f5425685d503921c140638009159a27ac32d8a811fca433c49242d59556031c3008a970a2a177c3db8bc323aa196c84342af83ba2bc43c887990a622baa110c0091de20d444558acd0906120406381dd15e22bbc23e86430c02107c46c87e905ae0884575888b050a3d5c5bf87252142365c0ba85f3179e1e4449b428582ae2aac0048ef1159a120c24080c703ba2bc457780a308fa190c2f189eb15d20a3421e891f05aa1e8481d849d0c7a410c433415780123bc44558acd0906120406381dd15e22bbc23e845d143a055c46c87e904422bac89f8a970f4a32e44158d97140220443918ce103163ffa110c7e9018e07745788aef0c86178c3cc8833123e056e42e8771055d055e455869b13ea4114068841a81470774578800901462b32019c1dd15e20024566803301470ee4555834902fa3bc2019c009159a00cc579822102ae27d422f846d0145055e110828500662bcc06381dd15e200245668aef08fa190c2f189eb0902120c77890e708ba43a4574828d155615f421e82d51a8a0bd40ab815b060b4114760803912b10bd66c680e10e86004a16ac1dd15e2031c0048acd15de10f432185e30c0227ac48f8fcd0ee20bd43c3422180662bcc00482d50441) (ReplayFast.packedGroup 6 0xa0e457828289fb358c27e433387a60cca2e7c7310b9d004e01680128c9f20bc8f0464b8d3e19ba31cd1631da1053e21c814e8c470fcc6f2461b91161d3a30cc3d11a5d10f61dc843c8c2b1924783460b8e5a338a302d1bb058d17f67ce82c68bef40b416345539156477a100c8af040107de32681f682df1b440b7439f8bca154a1cec39d073d17ce3ca8b8a861f0c3c5c745e787be289a29dc0290a7515160788694896f03fc6bd4109896e1512000c001021103f639680fc89e721fc27945c1805a26b22cec02b12dd166e03b8d9a8b2f00b4492417d879a05f20abc34f02ad0d5e1ab86d286f3445c1bc41db8caa076a147c7b1051d09c61e5827089c300ac270458386a2487a126c095049915e61e48b2e840b1cac102456f8c9a2e9a19ac8af066915561ee92b88a8319344d744238bee108a298c72b22010cb6246832c87271cb41c941d9915e0762297c3e3134101f6159807c8a431bac133451b946e0a32288c72b0bf9143e69082d489f725ec15e44f58e4a4a52278d14d055d139e9548304880b101414644e59fea0b1a26ecf210509134631182c6899b4a3c18344cba2160b92259cee1058d0b6e58d82bc85272c74157413385b60c42081c4f5060d00c62858f288033388455383bf14fa2b54259865b009e12c420283b3020603c41298019006214241d3915d1595040e7108aa7077e29f456a84b304a6196c02784b1076600c41d383a9020a21cc43a9125159617fc8bd92bf0d8e0a2c09980f50a1207dc91e8f7a806311f418082930062040a00cc25315aa1e6415284cb159644943b58c2b020a1c4436c83a7159e006400444cb8bfe395c363917a896712c42028ad30f3233bc55384b1080a2b4c17385210e322ddc76386e30c5e38bc24f44b1954e0efc53e84a39c420ecc23ac04f08d111c6348800888d31ec4234446b8d320022234c25706aa317414890651aed10d655b82c707722b6220dc7990ed900664568019188500460088f1a880700446fa4037802200da03fc01100fd0fc60088f628183004406043e58022493a1edc0111b790f66008859a87ab004432543cf802239020b4c01102d10ede00892228063004401843af802226121cbc0111dbd0e36008905a86f7004484f41f9802207e21b2c01109450cbe00883f086570044479431180222a82183c01113fd0c160088ad685cb004458442d580222c32163c01116210af60088ae4855f004455a429980222a2a146c0111605099e0088afa84c300443dd424980222c5a05cc5eb017219b20b3c35902cd08063ef807d0fb907ee39e89ba83af1924306860f01ba26b20afc65509e1054e12b888b06aa1c94840411f82a61342008ce45002103963e582990f91033e44081d6805f229c4b64011823e0044067802f01ca2aa432b8659023e0044459888907ca49aa072c02f023e00440678acb137a0922017c11f0022033c017840302be0394554415f823e033c45987e2819f429c0674103980a0022067c0cf0c9e00bc201811f116622240818c17114245ec23f88e30daa1d4c1974103879e033c08f802f08063f6c8c28103182e0ecc7dc8a8f154e11fc7324103823e22cc1ec9036819f08dc133408b83fa495a02acc2f031d011e3a8829e805f015401780470d66022a023c047222600bc1a888b100aa22242fa88850ca6033c39287b309e1033e017804700aa0f3c1ed88b10ca6467c03980cf1c1a48fa067c047079e0f6c02a8653005e17d4458919f00e629a4889835111122214081873702da1eb47ee8495072a0af40678ca10c3e3e5a023c02f008e01544448f150ca638c4450414d8e6a1ab2056d071230d00be017811e813b0d44457896c805f0154017809d029a057c87f8009036a22bc05641b595f206a66848af682bf08dc02a414d80aa00bc133809d001203ee57a92c715f1027604e8009115e2f046e1409d8e72015404e814d02be03ec530820115662cc402a87e922f237c207dc8b3013a1ce402a802f049240dc459814d02be1ce407d832f230e0f3c39c805506a22224663887f01fe2ec41a985c1118207ec23e88e7241e3cf41c4415fa14e01520a6c055214e3ef404e873900aa00bc4598009111222340a682492252370c81b8a33198e41c407f414d8ffa1ce402a802f0c9e0d4444480ad16d208043c88daf07ce03dc22c820d0e9642cc0d440ad9166002402a8351111a370c519917912da483c07f91c908e1027602a802f00122b540a680550c9e11d401786d9013a21fc07f825d02be2a9c60880ac82bf097439c805506b63254569917923961ab204ec35112da32545694055851a015400881b502be02741728aa8813b057c1308889013a0b5445782c7055e0d441e78f3f03ba417c51c86ee85cb015424d83d882bf0a340da82af093601540088ae305ca0f3c5548b3302be2b72172c7ad111232c2130c3db1efe0a340da82af00aa004424d815f24d506d6444809d05aa22bc163828d00aa00441578acb07aa01045cd81b51ef61ccc13088a514ca49aa130c28d00aa004456583d51efe06d6444828d00aa004456583d517360104245809d05aa22bc16382af06a20e1c2fc842704c225b4065823d20be06d447884d085ab02741468055002237040088e5c85a74b1c56f42c792423d82157c28d193a015400889bd24d50a36459811e850b100c56340ef93f2)) (q (ReplayFast.packedGroup 6 0x123c00b816b19a917fe2ff80c2915315ac936433191de0cc48a38a5b21e519ce1559115091e1a043394227844e09440a648a1915e07843dd88990ad643bc0738078913322bc9348e8d002e195c34a868e911b22bc2b886b71d1a1e6a444c0710e5a09940ec87dd0ae215cc2b5848f002e43bc0b3485b90762ffa416c72d109a20b242bc8570fb90cc6477902911b60cc44fa48578ad601e2420c01721f20e4a191c83b0645154e0f0881f11de2104411859f0aa5039e0b28f2d033a195c07385730011215632b869290830cc41719028905b15c43ee4825900618f23cdc7bb0cae1cae2b886cd8d221a3a360c45308aa371a2a9c8ef13ea1c3228bc79b0f320c42212cdc3075719642fa89c6861b0d6c1de813285134b1443d89e881873acc96280c31d66271a061c7b71d6619346f58eb30c9a3c34068885b10f2220439480c3075642cc14482d705c610942a985171d662c3c5838ab3061a47ca2a9c659046e2c9c34d90b31a720a221d5c3b310b61ca4759864d1e1a10644408873046e3adc1d545178f6e3acc28b8a6b163e220462c8629219620920afc7b7046e013c0af430d867a2b143f688b70d36271a066c6c10d160b1c06682bd14664b146e185f4822b045451040cd85ca1a2c16380cd051a0c348938652861b1b0434582c705ca0b542a980cd061a0edc14289e90d9a0c12186c7e90d821a2c16382e505aa154c06689e9060a2144186866f11b21b3414290e90ec6117c213c5150bbe169c2b38427096221fc395919d104d109e1a8842702d605b400b8531252d1b36146882d19450c3617282d5019a0a344168dc2819b1fa4360868b058e154c392888b0f523414186875d0a2a142c519851d01e2033436688410ca6195c44248418c021b641f288ef222e281c4fa8f7918ee07841bd46cd8ea608b40fc40cd81e222ac91283b721d2236421086f70cde1b3400e80cc8aa728cc360868b058e21042ee85531b8619ba2a9c2850fd2422c87485150aa6370c2b1484194661a2c16386c1108227a437548419b86194a41fc6d9230d1d7e33786530ebd20de34d90490cdd20c648b88e0904f16c40b686928ff70f348c647e39bbe24723ecc57f14151efe38c8e2e8f7719b433b80788f6738bc15747afa0c24a2c29f47ad8b6205ac34a878f8842220c34947698d221c123b1c66f19cd13b62768f688ec313e4682475f8cae1a3a3acc88b04ae2fe22fdc5150a1644742fd8a6c8ea71cac6a7404785e6011a3a8c5f524491d3e48b8ec68e6f328c142471fa1d2422a38dc653037d1c062a8868e8dff4254659808a8def0254045807a871f11747628a1d20c20e2c1c783cb19e91a6632988d311a21a644f246f590fa23421ddc3bb05311bae65183048dd3144c5d741bf8d1e06fc00446e79d1e351c94186928dcb1cc439780ea8da7195460d45f18be218fa368ccd105091b2656a8b8715a51b0617282d50fd6099a35fc01b15c51af61a980cb07591ae6398872f06920f347bd9121019d1a2e17287ed05a9162e3fe8acf14be099a26ec431116a2b5467c8ace896f110c31e43478d3e17941a344b18eb61d843db8a3082230d6c1df84dd017a2a32067c725019d00c6445873104ba420200cc85f0b162192007caa7077e29f471084b10766003c00c865b009e044400b84b709f21ae4018851709ce2b2c892868b0c211ae65688ad50f3221a443686170a2e2b3c1528c3e896f17742a787b700610d8632c862080632b445678a1115a9003e55383bf14fa196c1d98e21009e04442588ad115aa147435c8031001e150435e83610a8e3ca42ee801704a64afc8bd86c70c4212dc315887f247a446a35ec62f18550d860078517159e13e456a84b115a21c443cc8aa70e920d7c437400f89622b447108aa7077e29f428e851f0cb6013c56a879909ce2b2c2f1800f0e221da438e8acf0f6e3ca42a684f90baa1834308885d23a6164429d400f95aa185c2588ad11c422a9c1df8a7d0a3a139c56585e30a3e196c1d9804f0222278c1a0833d067e0d7c1b0800f1572183c308898709f216342828547182a24d42ef85dd086a2b4c8748017114e1aee1588582806338842588ad1154e0efc53e8ad50cb6147428f879913c600840188acf0e221aec2738acb0bc61e4c30b8fc306820d7c3eb87bf0e9224d4520863f09f22b4c35087330cae15cc27b46bb8042142407f8bbd22f51ae632d833b01e200c456787110c2e07fc363869b19f22b6230bcedd15950ca630b832880b7017c02d4003867e000a199c48b066518e627286388c1722bc305439d80ee45fa100c1d9040105be70a816e872b0e541ce40058fda0012279c87b09e5055e39481568d6f01cc3d746618cc21ba200ec661003905c633081708d2f198449045758cc215d22bdc6610af5002634b80088d1f1a3c00446938d2600220b6c16d0011058e0b180088adb15b400446b58d760022359c6bf00111a0634080088d131a2400446858d0a00220b2c165001105ae0b580088d1b1a3400446838d060022356c6bd0011159e2b380088d331b0400446958dce0022348c6e5001119de35c80088cdf1adc004466d8d6a002232cc6b3001115c62b880088ac7158c00445738ae600222b5c56b0011195e5fa80088beb17d40044653915200222d8c8b100110996456800881071a7c041405b80b60992001c0030b61) (ReplayFast.packedGroup 6 0x5ce3f488ab00420a1c3668403099a1b3c3218dd30802301457b8a9d1aea0f0c1908d371056410425585d5208607240b9870f1116489432b825d195a378c28e87050daa3a72367c9ed15ba35d454a46bd93321af2143c02113f62c1c5718af90e26190c3668403153e238c3a383c30dc6085c64d88e120820a1a366c7b105a100961a5845d19ce009414144618e5a229c33786cf0d9a1a5434892870b3e005c2308165056232cc3f3857306b11ba62b592088dcf059403c438f86a211741c7836d0e451b36427884d0da61b32372c089126d1b4e34a80168da324a443246cf8cde1cb436692870a991b36427884d002e05ac238856b0fa61c7a35ec0890d5f175c3b988668c5334dc10e45c79b1a1aba2cfc8a7139e215a2a6c66f0a9a15ac2b990e900f205bc0b28f2c8a9b2e0c3af44ed8e4e2044446866f09d222642b590e883f707ec42544e98ca619bc46c443f8ca610fa262c6a11d5111b636a875e88432b5409c88e30db2194c4708c8d10561c94521888b0842461421fc65711851086445825d20ad0ffe57189fb0ada46e41cb8d8d12350d3e2eb8fd48037006c56e8aa90e262cfc10d821300790b764558b7f119605943c742a9915615ec32b83510cde12f45bf88cb02ca0a7621086750d22329c238428b879a080a130c2f5123500f664a8dd3105e01ac0d8803c84772b846848ae284074a2c8308b5882df195c413413d841a415205fc33f017d04ee1098748822b10fc04440f99f8606ea005c00b09be23e207ac7330ad21f7205dc00f078a4a92019c30505aa0a347d98284804300cc05d85f50db20c1401086d0806702ec07f85f510ea21fc36380210066193436c856d12261b640ff825d11be20ac1378779180a14cc2cf4033804202ec07f85f50066191c1ff4033898a29f2010c0bb004203fc2fa887510fe1b1c36c9071006503be1eb847480671b64326918704ba07fc2748dc30c5620ac09e4021817603fc2fa86c70c9a07fc01986d920e2461c010887510fe097435e832f0f621d6404a8495022902ee01980ef0d8e19343108509051607fc09d80f501d607dc07c88a7005e1c8c4e78735055202ec460820a81f31b1c326803301de03e209eccad0a661de209dc13b0ada00bc7f8413b851600cc7a786c70ca605bc349896d0daa244a077c6c70c9a1884284851305164b140ff88ab21d22364077834f01ea03ac2368203053a08ec03d82e105ba1774348868f0e0a13b409e813b0a9a3f7c13040ef8c42142428980ef1e9e080a2cfc47d16f915ee392922489d31b648c385c7180911b63729224847722ac46c823b0b050ffe6e18da90db220ac28e8cad12250e061dc800e869f267445386d3169243aa07cc56d01f1080e45590e906b20a747f088d883fb03fc36c907081df3d3c0fe819708be383407741fd8e463cb403980ee82df1b1c32985f50c420a2c7a7816e83c7374c172418d8bea065c0c681d382de18a201ec047170100ce0198baf0d9e0c5c01e41bd87fe19c201ec34900662ebc367846f08da144c32681f704120fac01e84b90c5621fc6fe881707021af412e8203118106e6083889a827311fc56240f98bea04e4312403d975e1b3c237846d0a2619340fb85df097217d40dc80211196169c2bd85c9012e078c2b7403396ae1b1c01e872301f2229c46c88170fd23d5c5bc864d051618ac14085f5006613e42748b6503fa083420181bd0e9603ea0dec13f0aea21040e9819d070e06f4510413f994e2d2a01ecb57007a04fa0b7c0091d1e1a4a09fc6c70c9a225414086250c5621ec87b8513192501ee45582a7144a01ec00e403d8d8e193401e856d0273194c2fa81bf0dce188201ec6c70c9a0a04010834f01f204e437488ab19ce05bc01e813f00a21b3441181f70b46167c2a085e10a9e1474130863b0a52041433a8a208d9b0a9c512807b0b06062400e85dd0ed11ab66688eb08adb15b45698d0915a915b636c8c0519a248cc6848ac48a7f00845ac8171012a36c403d44f38ada1b320b7d15702dd04e609c853f175e2de446683170a261174465846f08da229c1a4864d03ee0824140862b10fe13cc1c086bd1daa0974460453f8272229c5bc86c70c9a23643918f5705aa0a046a5881701f2008439a8b650bea00cc67a8dc3258e20ac14687e7194e15d209cc6c7060a04e4236846f03ee17d45198dc282730b54172889502723294142413984ce28cc17282d5115604e409f91e1062106865e88ec4827f22ac1a483cb034204fc112838b116214fc37b81710d59225670a92c4872b0d246bb912124c21ec41ca46e9912a1b1c18b889500ee01d437483b308f209ac0fb48d395aa24d456748958dd20d241d98baf16ae0e2c1c480f900f208bc23c426b90ea09aa374c3050dd20c441e0829907ce03dc5ab865505be2ebc4fc88948dd30d241d981a113f2234c43a86e891a70ecc0d089f9069209ac374c6e901f207da374c38b0dd218a2135c0ff04d60d4e12783528d5b03e42fa86ad0ca6117490e876311aa22c403c85990a1a455434748d184ba0d4a3e5c07703ed0a76411807913f218940cb88d881cb0af42f287bd019a0c1c47484870f960394350829c916b23bc36588be9087197c4d347cf8ae21a3a2adc7cf0f96210c2ad48b1869e43f4047488191021cd43998c4a9107220c87e80fe915b16c4228882d00e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279c27d8add025a2aa46e181cb08c2287c56f81910ed504563b882211776314408a90a28323237c73080f98c5e03e2096c07b01730644009407b80360fcc009882b106620e441d807b017204b457a85e308c21b6474e8211180a08e639e800b1ca104b641d8839106604b44f98eef080a190c2f18d6901b21dc40dcc2f5011104b641d883910660fcc3de84610422042e42d89570422190c60286d9134a33040dc89c28173008456e8aa915be0e0439684610bd63f0c108808712a2092c0d78a95082a3f0203dc01b1066004c01080b9066a042c03d8af48217006c419810b002602e41a5812d19ce27d46099110825b1fa44e78175107620e410887710f3e179466e86bd0a021a743a592490c25042e00983350172008456f807b8e5a00944648c0508fa0e3a00dc013004227ec5718af9237201ec55983810036370c0e5846104922c04388876b120203e200dcaf90c8630b44fd8fc31ad2006c58088490e2206ec3b886670f0e21bc8928931025a0d04085407b802601ec0c8cdc301731174453866f0ec6064439187d502ca425203dc02123722be4571801301721e4403d8248832311741a588a70cde1d8c391881902ca15346598dbb0d22005a05cc643185a11744fd87bd1ad2006c58088490e221e844ab80b90fd2273c3a28c9702ea140454f8a2d0c7902e61f98ce70ec61a6c36c8c05134a02e444d401b8f7a1d9423081fb09023012009c01b004222cc11c825b050e13ec2788249079e0e0456a819100250a1e1ce831f050e2b4c3648296850f0a1c5708ab1158648cc1c0842b11c61b641a1c11d19450a1e143831f960e46e45599215158908764338d37063e087211cc01b04720cdc1f2833700420ba41a183ed06c50d0e19b82492322278c3768ad10c2e2ae43b5848706860d1424288bc87db0cdc1f68ca315850fb6124833705d20a1e3f582968473006c11c825b860a28cc39b42398036096c11c80210d7e1b243f484cd179e15b47308d6909d21dc4214828706c70b5c57b42878c861fac0449233208245a41b184ca8473096c01086bf0d92006c4598b0715f22b1409c87f70fea0a1c5838af90e262b144fd85e30c86238c43786e30dc20d0c1a28ca304720ffa185c4ff1445096e00d802104b60c2c1e7c79f073b2b3c7568ca3157d0c2e1ad830b13ee2b4c5708af7158648cc2f188e3179e3d343718d0d0f420c6426583c306c703bc54e4319928a190c820842d00c6140482186290e950c2e14b82d7a46e374a168c3fd17010ad665180ef14f50a5e41788df190221742d685870bae2664743856d131e41ba12dc01b00422b544fd8b0715c62be48dc8ac50272096c143c7910806243c143428b95aa0ecc1e2847515110a1e603809f2276238c2b6887910fe11bc80a86d50cde1a4a12dc71311c621bc37186e106860d143a28ca3047313fc4228a22807b37bc01e421b8e262cfa03dc2d10805006e03d88b30042006c0668c3707021afc3648191043603343218af71d5a1fc43f781cb179e39848fe87a10ee240ec75180e1128a26641bb833f0bae3f5410f421b819a040c2f186430fd620043ff82f5179e39846b492028323033408185e30c862c1c57c87f70fea3f0c3eb82f50321078e3a083768323181c48d81738db21f6200dc3f302e64644124801b060a0af413382af05ca178c16a8a33051a26a418381cb1cc21e1c4378e0309fe02fa00dc3370492464426681e310be006c5678af715ea2ab411c81cb1ba61dac3b6838103761274851401b866e370c8c8801b15a62b440c88aa683c70cdc8c88b0715c62be45808ab31df63b742f988df067e086c3718207008e3b1a0b9c3f302e60c1417282d5057a28cc13382af0c9e0c440f180ef06f5078e18885e305aa0c140e580ef03c60a6427f8fba83c71d946e98e61181a11f43c38f7513160414291863a83433f0c429803c82e7004c0b98acb15a62b3c55385e31cc6234c3cf833f043600f20b9c01300362bdc56e8ead155a190c1c08bcf0396374c730878708fa24340b984031ab905ce13180ef15063dd4026811981be3d5200dc79f0232006c32185e310be21740e5831920860a2a0a0c79f126a398c0f5803c8037006c5704119899a27b4776838101b31e7c21e85e3107620e46f78d6910b61e1c3b8812d01c2036427e401395aa27ec5838ae315f20f3c559871304c60e0476e834101de2a247f280df09fe004c08c80bf06c605044b183ec80f700840b981a1060a033417282d514660a34185831100f6370c3b1407b9ae201ec6b881e31f2a096c11291871b8611b212dc45d069622ac12d41e388ba0d2c45582e103c60e720d0c173034220fc3b1425b9ffe078e1c483e3040506863f48173049246441f9802103422b4c56a8acf15a2185c469825b03d60b1401e41a183420cdc6b887e90492078c23e848309023b1414b82d700f215f414386430bc62174145c91f14cd0a1e5708b8115b9078e19b8249231e190c42e885f03961004821831914cd06866b887e908ba0d2c4558af9160217cc1068fff05160e220b9c1730ec611741a580210d9a0ad4602417388ba0d2c010817305aa078c23e8ec5227e0a1a0b9c1731d562b4c56a8acf0dda11f40d04173804235c403d845d06961b340b982b588fa3b14143ccf5056a0e2203dc45d069622ac4fa866f219601ec29f80e90405) (ReplayFast.packedGroup 6 0x2f3c68480691ba6343423e88610ee2255c484804d15a21c643cc8b9d12f206461fe8c7c809b0084273804d0322471a065c12d0ada000409680211c8610842f18bcf1ad239843b887a1133225544ab80cb066e3234651923323b61c643cc8b9d12f2106c9298c7d03e20a7a065c6530322032c2638ac3148e328a065c82f1ba611f406590d10f4a0c847ea80190bad032e44587250f520d545218b250eb23dd444283090a4e0814065419191161c943d48349087e08b46fc85ce825b00040968ad315aa34240c8412d800206e4096417d80c619bc25e88ab02f906e6000864303721b646e18da9230e20ac28e87a91a2106e60008191897a22ac337806310a205f68c38c8d0daa11f416e8ce709d2117c87485df0a2a109c2b185a6825b00845708ae313da04b4554817d1a12018a0becae113da2b8c4f391b715be0b6c5dc88df0906120437087870ed625e405f862f1739018e1548062825b2b8c22e8e71152a1e94190885f1a121fa43b141198bbe145417a410b8e4e204445392870fbe27d425892011ead02ee0008727102200943d48d0520aa145428590e90f720d6451882828173179436c8c2b1d3a2f3c6b488e31cc208e2051c787017e2e72031c4e92402341202ec1b10145006e2558a490951004e445805c8003006c0008305050a004c65140378e5a222c3d8825706aa4202009c0010036004c16a8833051a1cb44158305050a11fc602866f006e04b415781c908de06bc1b6831107820a6201bc2d5060a0a1466886d508fe3014419882b0cde004c146872d05aa0c14453888b035e07e41888609064200da000c01b0026008403180b913c62b2c56a8acf09ce2ae42f1879f179e3d346e188df11c2343403486d508fa1dc40008ad10e2230fc45e83450c2d0006484866f00422b2c27380010176003c02691c68177213c42680171116229c30490d70cae28841c384710fa61ba2026c26301de44fc7ba804d14fa046455340b99a321ef401080b904920ba401084cd1906328c6b48dc31cc2303432185e315821e8404387710e2206ec4a289511332106c437821d050e01841a740b99906328c6b488df11c2190c56289df0dc212043cf87711212266437280610bae3f544328a91009a128477582b480c7006c009802100c62b7478e8af50e5a2bd457c8abf246e2b3c4158d6910b602e457a8acf13de02ec2179169035e2a6205dcaf50c860cd48218867035e2e8a031c82b0036004c010806315962b542738ab9054a178c419883910763d3403487710e7a263405d800195aa1cb40d78001238d02ee2738acb0bc61b646028da91eba148c30b84df0379000645386090e5a1e7c0108acb13c619bc0e4817508de195c044836d195a29f428e91250fc20002031c01b0026018c12480211b0e178c32184cd0f7a35a448986d90dc219bc05d88331076216c4a2810b077210141e183c5043a2a6c54281751b1a05f44e784f9063d042e42d89450dc220ec3b888dd0c86410404480d9043902ee2f18ac516023d3442487110f4221bc4ab8345117a1f0c27f84e303224352031c01b00261cb44158063017306bc20140639ad21d9400987bd0042018c36c8c0519a215fc09c8abb1072042a031c021099a35a4009872d105602e441c883b0ee2018c1ad83810176190c2f181b901b102ee0d78ed680c735a401080130172216c4a2883b107219bc266872d10560bbc3218063043a05d40e484a3017508763b8899901121abc2809043043a1d2a0e4c8a7139e167c03b920880c7004c01080b905de178c3218d69107620e43b8885b099a018c552847f1e9a0c64820808880c7190c41d88390ee2266442d89670cde008426680130e5a20ac45388b31116182432b81e5195a097428e87791bc63a7429a86d511ba1c148208c6d03921abc18c84a900c6113a10ec7450e2e0872177c02115762aa466886d505de0f0c1e28a9501de29fa177c47f0cde1cb441588a718da222c0d78609152a195c1908d3704ba12ac2ea8de3167902e63378d690e5a1d9441587bd158a04e466885590daa0bbc9328ab30692222c0d78a9f005e0f0c01bc657095632b412e81c90ef2378c84d401b803600dc05c82af00420af413382d5060a004c6e184610492370c230828d060e1ef414b438f80321b421b1c7a10ee218f404485011a690a5e0e58dc31cc230340ddc7a112ae1e1c38885e31f8621bc0dd80bf09fe138c3a281918b0a157a05cc0b9006f006c16a8013105620cc41c883b051a1cb4230928713ea00da096c365035e0c4201bc6d9051a1cb401082bd0bc6099c1828211180a240c23e838f035e0abc201831104320ed41838fc31c7e221c75e803680f70ed410c8fc304963f0200dc3f30026008400d8acb15aa2b3c273879f00f6370c2308ad10e223b2c91385e311c201a4051407b80422b2c56a85e307e60a9441c883b08c23014034849e8037004c3de88b3003601ec0c8812d052e27bc55683811b86118412480c715e90cd62c78591196d031e32189790396178c5e78e610f421e1c05f886f1d461c7449b87c31c7e3b042c880c6852f04b40c8807b0036004c01084cd1b86118414b431f8bbe0bd62b585a6852f072c2f186430f3e2f3c73080870ee21e1c4a889990dca01846c685d709fe21747ea873b10de0a1c05f8c33155d0a1e0f88246832301ec00d80130042)) (q (ReplayFast.packedGroup 6 0x394a09ec72d19ea413c09f8ce0823f29fc1df8aa881c30f4401b40958db6127a01ec7eb10a600f2012c57308d5008e3e7869302d6005a010c025012a008c0108025012a00040cc837a812b0a240004025800200d404a80250047008400088ef06f607841e98023032a486a012c025004102560108641000223bc363810101c204f40f083d31cee1c342e191170cc2025408f413d827a000447786c71dfa04040dd8e1e8267446409940e18042038419b8dc302010386363864103720002012c641000205641bd40218002008452e802513d2194c47784bd02a6030407081bb15c62c1c5808ac5156617943df40e18002297419b89e90ca621c443e83d101c105069638aae81c31b648348bb511d103063bf8000804b000401089e90ca621f447784bd14ba054c2f5823b0a92030407081bb13f62c1c5628a9f067a1b647178e23004a3a0c1cf872111ca18f40a885570f8e218420640e183762aca060c00111de119c08783c9046a063c0ef847a814320bc49a8c811d0e374c64a8b811cc607a417982bf07fa2652017c79f15623bb461b893510be0b140a04021800200d40108153066e0384060802f155a2ac461b8aaf055224d47318dd3170220d410e402fa322092400088ef01422b7401785e31c5e19bc0de8abe81430cdc00088ef014217846e186530cde0b72050c0011c5e068457f8ac31866122c50c8351032a090405083d31afd030657c91b9018105662a9833081c3008419b8dc300af0004329866f16810086000803502b206d40a9805701c2081400088ef076606540ac85eb05221e7c12d869b042e0e5c7e185010041081600088ef1566081418683bf228e27d46058a8881c3000401a80e08473126c36c8069180a15fc23e849f18fe3f120f8c6d915c6370c6028e9d19820bec2dc81ad03f503860ac81b502b2054c2f5805701821e7c14f82390d3627d410b860f1d820e5c15d80e0818300045718ab3160e07c434d8e6301820f4c6338a8884b71e7c12d821685232ac477682a9154a398c1688dd2840b0ecc559830d077e095c544800111de1ec445f804f06620a44411415980ae0004102803515f22ab4337888b000223bc7568af711c2325423e86d5037a05641e88c7f06d632ec37a85990ebd0816000803504090b864b4886b068a3ddc3e184ff0b8e466a102c15300ae08143378653053e178416ec2b50bc62b8215acc951d0e1b5438042a98bc62aa214fc79f00ae054c00088ef042e08e412dc25b0002398c437870f051e056454e8195119e0f4c1f7425b8f3e0004435833d03422b0c22b801511b62a743f4902683431fac0d042398f3e2ac47768c37126a398c6e98b81123e087603481e907fa0afc023421795c21afc55487131c5e0682102c66f23722acc0f881c9160d07c600088ef0e26398c060833d07a22b142018a9f08ae08648f788da81c303846f785c0839300d400041bd9dfa000202bc153000223bc233888b2172043c1e4834900ae21e4147818f03be07849458e9500a2338437790cd0af21be437e852d0a52151a0a9c0010512054a0ddcd09098d054e0808001250220fc09e810100024a0447786c71dfa054c32681b902b2298a0dcc1ff051e453c6f087b482b33f142638abf203624d20a9c13d0202000494088ef0d8e3bf457c8b07158a2acc389833d1f0504f600086c71682433408782e107d504b62018af91c062c1a080c00111de1b1c77e92810ca617d434c89e90b560b8c7ca89e50e362812019c02502023f0c019886e820321ac4d282771f861c54079c53b01e60dca05dc3490796024a031c7130fee018a03fc0310cad018e10b87468057120c2408362805300b4014802b1e8e276a026c33d08562644639403386821704080402fa23e370a012c5e50d42437a010c69b13ea20dc30682bb09fe14ea00ec16b0d2a1a4a003c01d1a590006000804d004a00840178033000200940268021005e001c1c08eef12a5001e01787271022229c1d9800708f2056403a86cb0bbe145470085a7114a15a47bd83a7061e18d2010c25b00c600841c0833712a500860318021000e11e40ab81591036145403f84cd066e0ba405d8acb15a62ae45688a930bc61c6477d8c2b10de1dac37183450a3e042e283841a81770f0c86840078f6e2d3c1198e7104e2065c6df887916fe001a031c3b30f521c940a98e2108f242fc0ac80750a490096026800100c62044393810b004a04cc7108365055d018e000812d00c50136000804d060a0b5405d828504b600bc7d9828c8177013416a8001027a13b405d817da58e0a3209ec04d0002018e519806310a2370c0be40639b86018a017c13d005d042e39388110f6e360c3dc40cba08624a2026c001009a032c0858ff1027b1c9c40888a70f52222c68290550a2a142c804867d0ae904762d78aba8217032c000804d10221ef401088b30cde13a408c8429175e042c0dc802f122604744a981bb1572471c69f87b7027906ee65189df1582031e3cc80c6823b20cc46e8eef023a2b02017c66f102204642748727114e1ea46829055211a142c804819301e200bc32b868305d632aa0dcc81100422b2c55d8ed708fe1edc3a98bb90cae2b7c1aa802e82172b545718ac502722acc1a188e2819700040268727102213b40128f17021501360008021025a390c0658eab15a62b542738ab90bc6) (ReplayFast.packedGroup 6 0xcc017802902aa100c3b28601153e22dc3528d630d463f1c31f89830cba25944a88b31001905560008029006600bc3008a0309662a8c3ed85f70e9621a44359163119e3f340c1817702aa2b6413b863f130635f20aac0011546126c0aa815282ef16342c0815b8db219aa0aac00109662a8c01782bb0866344c11f8ac90482053407f809c82a700040c18a030cba25c47e5844c805300cc017860102a6044c201880710121d9405e85cd0052197431e860712ca24f4499815b0882241c10884810f421b7446f85b502ee0c940e78f2f02aa17ac33841778432332c1b7817710da19c20adc809100e173431f89830cba25944a8800d152502ce0008a0301b202ca0a9c403093600cc3b2802f0c0200a408985cd1012201c32e863f12a225944c18a9f001b086417c832704ea092c006871712f9044e0008b0e81b306140c383768167210c358403380022ab455b802f0c022acc3fe8cf90d3622e42148187016603642fa80331fb616c415a8053156100ce0008ab70ffa22e43cf8001156e1ff44ed8033007d0366000879f13b62adc42c86a3154a0054553831b1cc2084431e804e81672acc000802f0c022adc4ed8aad151e028467c87fd11721e7c01f81130002180455b89db0142099467c85f50d3619340ff896c814333e43fe88b9030e43ec42c86a30142112c3038e6104221dc2050c79f063a3e94433403f830e1d1c52082cb0f8900be000802f071a00bc16a803f08060abc1338001058e2ccc5d48285002a0c12027c7a110b6308c3e0403f800200bc13382c705aa1ff415e82af017a2ccc45c8d0b050a0c142148001058e005402983110a6e0b92019c70f051d00be000802f24d600040178ae715ba2aa45718b33159613ec087800115ce2aa45998acb0ffa279c67c80bd12ee3f1c45c8abb08920e9454a841520ea409c17c87c50c7a181c434886b0e2a241487d87a1131e233c2ae80b30dbe19c2017c04f005e2ab41c08032807b245c31e922718461d9c4a6871d1faa091a019c001159e2be457e89ef120e41b48298c0d122d00be027802f0002092481b838100b200cc01e8b3322f500f67e38ad5160241cc3889227123100ce0008249206e0e0402c8e91161e2c140a98ca3007a0a5a017c04f005e0e04019803f08061e7c56a844101de1e7c54480df03c622e201fc381007d00ce0178001009e0e042728b0f15b200cc0008e611406134406c8bcf1ad2056a019c001009e0e042728ad9161e10f43ff80011bde280c268920b006609843eb402f80022adc55987fd009e13c467c869f074222e42d28aa5085200bc029c5b1013a195c45182b3027e19d2017c02f1565013e00080a10492014c24d804f032a27bc57e8af915ea02f44e6906d20a63c745dc863d032f237c0d88975091202160428e4d071d013e00080a100a60c341df82590cb607840ea862d009e0f8408280d10bc6190c1ec86110a3a13e42a385dd0bbe005c30c8079032e28fa0cac2490936054c01fc643007d054e000824900b23a445878b0511c2468446f8793168e06c42db83631d4a127a050c053021e0284321800115f22bf44f780bd139a41b455f80151532100c09dc5e3179e032c7258034821f0ecc18683bf11160a3c1aa8257006e1cc43978c7f0a8a11f45448d3111c102863218053014200fc05e84030f3e03ce00a8ac481430004587920b01422f3c585872d051e46541a8848b013a08e432b825d114647340a64053800240dc5598aad0c86000455b87fd19f21a7c15488b9085200044ed8ab701422ac45e7806907362a94245809d1146195a01fcfc700a600a401f405390d621a438b871500a603ca080c1050c75039622388b8819b2efc63a8ec705ee22f2001c64700062442061cfc31fb23f1c83980bd0db217346028607139623e43d384df204501b62f685ef00d903062248dab117501b60328607130e1e9c281813a80af1e547ec92271f8e21bc7e18069068222f44e5863b0eae24b410c83bd0c6100fe6f78fc7139a41dc1078606806b01a43c540218d1e15cc0b74011863635a45e7806c800300d40608001006a0a2401082af007e000401a89e9118a451c329802111de12f41428a5d10f2015c06181e107a6063c3ae86d90f520042061c69b0532333415e403f80420abc00080c303c20f4c01f88b5140d00fe000803513d223bc02b88c7007d030e00080350042030c5bf81df103a27a4463802100ae000401a89e90ca623bc52e8a3310e221f41bd86d911d241a423e810507620bfc26740c3857a0a6402b8311000200d447784bd050a236c2148ef6806b00d4010800111de3e1c02b840307e203341338b63021d00d600080350042099c157802105aa015c1888ecd05c90046172828d00221c6407240578042015c00083d101860a343d592b313d1030e010800100ae072451982e501861c6408086d911de12f407282848203000402b865313d1030e06180578042015c00083d104ce054c1468711020217ac4778195050a38bc157846704d60d241b38e1903ed015e01082bd04ce0b540a9828d1066072417285e300020f4438888ef032a0a140da80570f6506d636c80e482a7008400083d11116095c3d8828f006e0d543988a3318b611f488b85290f12172c2e88dd50ebd030e0a980c282b31c9c33985710d6d054e393881109dd04f609e8151a22e))) (q (q (ReplayFast.packedGroup 6 0x2be405e8abf20da27bc01786011e3a001446f8af70daa22bc04a8acf0cfe3984598869b100601ec2fa806d0f8a008c349857311fe03640b68ba3041a02de39a824c812b000457a8af91e3a2bf446f86d5000a2bdc5dc847d017a2afc96385f500af22bc32c806d004615cc2b582b100ad01b62fa865904ca1a3a02fc0eb0f6900fe6318b310b2202f444b8efb1ad224043d0877112ae25a44b9893b1016017c52c82cd0d56073c95886471135004e46f88b70cc61f22001c001001a00bc300801304c60254124903700b200fc036801b00062f6a036c7111f8e1ff467c9005182a22e45208213030e17c40cd4003807e180405985f50cb2000a02bc3591e15000e0008249017a491c02c89771f7a2c1c45787110006112406088bb117221b406c87e900ae08343208e1f06ae07845898f7b0ae61ccc2798898800741cc3888fc7052a181c31f806d000621bc811851f017d02ce1248711244e016405b403f80021804124805912ee02f49238fc704c62c0457f8b330ffa33e44578bdb1172061c05987c5007e283c2be870f0f82219c41583291916257c2b98571120a123c50080ae81672c0430080b280371e545a390730e22496c08a90a909062954239801a822b1e543889227168e0a54043844512ca497c45d40c3818603e621d8d50818729d43ca8711244e41cc4e588210cd10256000800d156e000458287950e222d1c5018b0f1d2228445dc88df036203e2009c02f0c02003486d8013012a016408a8fbd153e08648398711244e3f1c02c8601018504567e38b01153633e410c907501b202cc3e240c3818619046da806d8e2201b402b40c384323cac27c80b70bea0d8205bc7110bd621bc1a080c2812b0004006903680f719146b9860680df0254602404790da0d1403488bd0e7a1e846d48997016e1f0a009c001001a2c1438887db15462adc50190db1e562d1c9138b0f1f963a448008bb91866237c26b81b100de045424f400d801a011c017807b0cb2055400985f5006602f455f801d01e61fa45988015159d0036000807b008e0994396815504c6004c0068033005e1804599879f0ffa33e466e906d117200fc224819b141e15f42c687c110ce1d2c415883b10720c4c194820d1916257c2b985710ee224140cf80af002e2dc470d84911fb5011e000802f0c0200cc006807b002605540ca8ead0c9a2bdc8d386590bea32546e98c0d0daa1b8c0d483f30b621a3c2a887c90f9a1c848368046835306e491b41958002469c599879f017a33744bb81a915a505560008013005e01ec2fa800d0066180432c81af0e5a09940aa857309e61a3c004869518ae005c3ee87e7241e0ac46d3415580020994396906d1f8a05544f78abf003a0d6462b80f30fd22cc445b88b9159e066c2be81ba82ab0004132872d07aa41b47e287fd19f2358c0ca88b9033615f42c4907510ba2a44415815506b206ee64588290ae2123c77a41af80020f54836802f0c02469c8ee81c519ba11240cd8a0f0b1a21745aa8eac809b000457e8b0b0c7241f47438c951ba60bcc2d9906f03622caa009c001035e00bc03d8659001a17d40198601181a06ec3de80e115b239846b4808712ba004c0008ad9159248d402641bb80022bf45858639170a3a1a0d7c001005e01ec32c800d15fa13942fa803315464654766801d161603cc3f4864d035d03ce2d880f2835f00045518afd005e17dc749886b09f21b5c46741a9802a2b0a0a9c8031fd101ee0068033005e18040a980b300f6476456789ef001a00cc0adc6d90b9a41b445c8c0d104a240a03dc02f0c0200cc0068153016601ec07081a881671e7c0594153800201ec0068d0916161cb46e1882b035d01ee0068033005e18041ea8fc521f601ec2e6906d01662a640a98ba30cfe2b3c8ec81a30d4639848fe4153957e27bc83685cd21f6126c0a9815b116e22e435184290c7a266c2eb885d10ce216c18986df11c6122c46b81ad0a4241a20adc8af0e5a27bc3f4880300e2181c31e899b0bae392c3b8819f18ae005c7f682010aca3f4a0a9c9ef15ee3ab464a8dd3010a1b7c24f40b3a0da173487d8b330ffa33e46b186a30cba18f431f89651336260c2eb8d7d0f82219c10c832280f7000400683d521f600cc3b28a0315fa2a8c3ed80b31cc20c84108878704fa1dc43d0890d129e012c9588887044221b403d40b380022bf400683d500662a8c3ed8fc5005e193430080b30bee3a4c7e6886910d613e446780d1030618ac34d90b3057611340a9896b0b0224cc0d540b38002280c3ff8801048a02cc435886d11ee1d2426c815a82ef099400e80f3905a4882006c02f001a19640bb85f5006603cc0dd8013803a004a0ddc001161e06d605e8ac481e70004587803301e62b5422091a7117100762d8801c82ef2be400080f3001a00cc0178601161e27ec54f8ad50432110459888bb1012201c0bb4195916e358c5988fc711722a4c83a819a81e706540198113017a03ca0cacaf9000200bc00686590bea00cc3008403161e27ec8c28a9f043225dc7e39075160e05543f488b702ef03643e241558b6222240388c570d2a008a006caf90226003401980bd02aa3f1c2e689fb158a2b5459889070422201c23e84810c7a37643d083d70dba237c2dc8e1f1b5105560898033017a03cc00640298bd61b646e18ba500d215fc0fd400d95f2) (ReplayFast.packedGroup 6 0x6c40028ab100be000c37080bf915e1c9c23e83f309360d44059849f14a61fa406d405780ae1b6446f8057017e1b642f589f300be0fcc003883b1072054c83685cd180a019473981ad131a408c005835880af02fc02f85b107e6000c003849b06a2122c085805715361e9446f8c0d11c21b8c24f82ed05ce217c8df87e915fe1c9c06dc88d24da005c2b5816b1fa5015e001805f017e0d44245810b000e237c36a86e30dc2036c8368129139a112456f8da10bea015c57f40db89160d442d8857d1d0243bc1c98adf01a608c477a8659054e036c0b7412984c60d44245810b13e6126c32f863d127e25844cd81d10332009c2eb8a850a360ca4095812910c6037c08287e915be3e3c277410b90560cdc50081430e4e195c4f8812f05561eea05fc007258e057c003805f00062ee441983f30e72126c1d580bf099a20cc46f81b10f32065c060886b06823bec4bc810a832f20cc46f81b120da058431e88031df6294c24f41619066065a05fd06d0f322a544eb89cd20a625e405f415f800e017c0568002817f197431f8949017e3b7438e853b043e0dca056c83311be098c836879909360eac1d281030136258419486e10c8641fc1c7409ba0da414c4e6863c80bf000c003805f13b62abc5528eef1772216446f84870dc20e6c1d58aa880bf001c24d805f00df02f4560405f8f3202f48368c03181a20cc5dc839711bd001e24d8b011566001c02f830d153e06d400183f3015a2a240b08efb160e01bc5808efb09160d44559849b07562b8c8dc8ccd01361a6c059812f0cae228c50082b308aa2db2097c01d0686005a059c3f305ce050c24f84a4815b2c04559805f061a06d41f98003153e001c4fd849b03c202b457181b902c22c1c393833308aa114c5ba888d114102b6559830d000602cc32881e106661b0407f86d9015902ce32881e10bea1b04199405f956604bc1df8a8903322acc09783bf151227ec580802f04922be4300865112ee02f45838ac506a2122c05985f503aa015c36a805e825f098c00389fb15662c0424d80030e7202f4562812f1512057c1d280df037227348dc8ccd1d023f9434d824f0a0a09fc4c3812b1282419a127c4d50a3e2e3431d86d5020a05bc127929e860719342ff415f825e2a240038ab3017a000c580849b1df60eac037c06f1092370a097c1990005001e70f8b011566001c18681b507e62a7c001849b02c22c1c0f0864109160ccc5db845521de2dd43628303084604bc70489ae800f057c55983bf1512066401781db0c8207543168b0115f21c4444789fb073e17ac1d08da5091621bc1af835d005e180483991dd11ee13540038f7a87431b6446f8c05108e218458a85cd01290e7e559815f077e2a240f08199005e0ecc1cf848b0b620e8436a856f21de20341c943a182be122c3208ab3077e2a240cc802f0cb207fc0ea805f8cb217d48c380ad11be0d0c02f882b24f2005a1cfcab3017a0c9a1cec6e31ce9057e001839d02be2eda1cec6410bfe143a1cbc6e3093e0bdc042876d10d603021c9c6e71fa50e3688c83bb055d0dde43c8729037e1a4c20c85c9222e3e3a1b8c5b1083e19e4877816b09d605b21b7c725180e2c941eb8d671bb1083e1078aa8842b08541bb414f8d3e3a046028efb029e22ea1b5c21718090d9e445913286cb2f3c48c43638f7611c21aacfdd1a5a1eec32b801c85330d5414c43618b62145428590ef1fa6034c0b2922f02d90d562f18719173a3f9466687c9067e0d042c684d90b2d0c962208b3118c627f477d89011ad2164404387c512ca06140c08371064a0cfc1a0879d01990b26696865682b305643dd41a391721aa448c82cd0592242c5d981a3120223ea151d0ef00f20a8c2c142198ff23fa4303420f837602f455d41b98d3e333405a405d9d8e2ddc02e8c7482bb19341e88355037235dc609865880fb01f400180e584ce078c1d78f0505a9038600b852b0c35017e399805e80fb000c157826703c60c1c017860100fa25dc17240d3891633b203ec003055e00bc12280e10222078c13382d50ffa00541888219117210a4457872d060e122c1a88413083e0aac11e807d11ae0a64069857d041e01e40ae8c5681a71ff445c84490bd60394303836110de034c48243618ffa21ac3a34359981a3d6a088c8af0e5a17d432c801d0686315c00b848f24f60442070c003048a03840fc434384ca1caa088c2b1072615cc831400180020442198c00108690cae0008f66864f000492343238002483a161c00105850c7e00085e68633000483e4313800242f2187c00125310c260008e9084b3000412c42fb800246aa17cc00122f50bd6000910485df000490542eb800242aa174c0010c090b8e000916285bb00047d742d180024682165c0010bf90b1e0008fee858b000480642b58002139214fc001206d0a5e00084be852300048d1428980023afa13ec0011e8109de0008ec284c30004935425b80021342126c0010d85092e0008416848b00041c6423f800218e2110c001234d0876000925c842f000491a421380024652107c001191508160008a028403000419541fb80022c2a0f1c001058d073e0008ad88393000455b41bd80022a320ddc00115cd06be0008b048353000423b419580022bf20aac001103d04560008aa281b30004564409590120e8a001c00100062bf4556800d15ea)) (q (ReplayFast.packedGroup 6 0x5940b787d31c26092c141402f8c0200041c0802f017e110401f906d18c62cc45e4859100ba30a40ad89d880bb11048d98e6110661e6403d805d0f8a0c8447f403f80020e040018739160227ec01f883d11be1b6419240bf80020e040018ad1001a2b5202ec07b0f8a0304435833f0836489c5dd402f80020e041818002803f3f441c7400180ba007c000802f017e0e340f98310817f00bc000805d03e607e407380ea805f000402e801f005e02fc1c6815d062102fe017801f00ba222c1d9800103c202fc0a081f880fb114c6db401f80ba01f400f810b01cf000416a8d0905ca1b641f9849b11160d4424588df105620ec41c8143180a127c0cf90ec803f03c402e807d003e039c3d485b10e4a222c1a8848b01d60144087825f07ea49d2087c36109160d443d487250b9e0dc46d8875a81e3017403e801501cf0004078401f80fa0174132810b0222017c877801f111a03cc24781590f59007e02f90ef04ca20545ba87bb03be05940ce80e7003d042e000807d00ba03c60f981f880fb000416a807d07aa02fe017815d00bb000416a828d258e017202fc66d0e4e204c2b5888d1131017600082d500be0af405f828d048a126c07882e50216145c606805c8217000417281e30d160af416a828d10661ce41578199053103c600082d500be0af405f8285048a031406dd0ef0b620e4c15580d2818b19b406d401f9e5a30d400f80c5196604ba06dc813023102fe18381e3015b0e74517405f8002009e146824505aa003696383aa8003000401381c9021e009c089805f022a30340e48fc504260004006849b06a2122c06d825b05de02b403480eb043a09dc2c6869b09f21e9439c87a9017e20ec72688e110be0bdc3f48e6d04e902fe3d0849f1302238c6e988e10a0a1b540fd882b09aa28040b74027804e126c05f89db1566042c0998129005e2aa482980f11a16427442c81268253000411b8aad026607844ed800111160ecc0948aa502832e6c02083790666097487780ff1ef6144c2b08b2c825300041d981290ca229d4311869b0d4a1a8c0ff81510b52208460241298ca219640ff8151023f1a442ee86028217000408581f3005d042e0ae8000817f02fc01340df890e19a2065c6d502dd009e08f805f00020034392802713b62acc53c8a8f0c8e1e9411b87a9155241fc09d8f8d0ef62242013c11f00be0004006810b004e08dc1bd85eb174a0d440564067951230142f586d90db62e9425d40278002017c08f810b01b6037c7e28001001a41b41bd89d30e4a126c3d483610282019c3d28a77152a026c740893d004e419c8f5406780ce032c0944141889236d462388b88253303409d812910760212094c48b06a216c424d849f0f42374c470863d15c220ac2be88891dea0e4a065c19f0dc62f1c1b34067981a2a547b289cd006a032c03340df86f6274c000800d0e72126c5448a9f23722b8c6338fe501be3a0430a869b091604a401a863d00ca15fc49e89870daa419c09281051442141426a816e8253111c10a411f80020034392811f0252276c55986d911be21644158eed154a22bc1a380db155104ae26d80828253017c08f81e10002222c1e980db02160d445cd83331aaa10a4877909d117208ec3f4860a823f017c08f812881e32acc60689db00020f4c0758aa5073a0e6c0788aa882532acc54787a513b6000400682371552190c83f813b1f5a03ac552411f80be0004075810a81e3461444585f50cb2321c211825d16d603c413283a91912131a085d1851f8a2a4483687a513be003411b8ed70c86273409d40eb87a6222c0f08b9b06f20ccc2d8804121de09743368f7b0cae13ca041d2bb0105036e0008237001902fe0878000815b00042f5823880df16c4392875080bf00040f9800c80af43ec0a98664808b191c0de400180be000408981af0392011402b81bc80bf00041098001008a06f402f8113035e072402bc3bf00060c2417d88df258e30340d883f3022606bc3cc849b00ad017e00081c9008a06f41df8113035e036413180030f32126c18488df11c23c7c0d88647181a1dc44af8999060602b40dd90430bad011602f83f30002044c0e48045061a000c0d7879909360c2446f88e103621b64606805780ba015a02fc001042601160cc804480af02fc0fd40458002044c01781c9008a0c24003819507d206bc3cc81db07e606840fd92c700bd011600080d9033200040d781950e22072419e8113061221bc003c1af0f32130416840018002015c557830d077e2a140cc800100ae2abc18683bf150a0ecc003802f04922bd43fe806f008a122c328860103c22abc4f983e103b607544bb88b915fe10a445788a3082605c407540458ca207842fa865901b604bc1a18ffb0bf20cb443980451141036e30089f312ee2bfa037c00100de2aba000c001000e1e6414f80051562036c7778c2b02821b8c37080bf11c1036e000829f000e015c552810b0266036c50d811f053d036e4ed80db1551047e2fa86591e69042e4ed81990606047c06dcefb18561b8c1cd4001800e4b1c00040ada3a60ca4432405f8cb217d42d8812f06863fec10482a28003015c00083bf061a001c1d980051f7a02b42d8802f15062bdc2fa865903c204bc1968ffb04120e4a000c05700be0c340cc800080bf02f46d2405780ae286c02b8aaf000e2ee41498eef11be) (ReplayFast.packedGroup 6 0x9942b981be819b000403983c9230e323436a847d0d26470c43882ff007102be0008007018e02bc53640cb8e4e0994065856b012e2dd49364097812e1a445228470815f19b41d580c50bbe0cdc05787e90b322f8c00084710c0641847fc8406815f00042ef8515018a19b41d58e010b4e158c2b3833901d604243c88001015e0cdc1e49187191a1b542438603099a03c420384290dc203ec5808a9f160e3e9c06640fb9b420e6c57040f18002195c1a4906108321a4c43885e881d7000411990a481cf09e454f40e580020f241a4807308ca49347388b6e819701dc393826516ea15ac85740c7800e031c0658abb0c8641fc740849b13be2b045628bb901ab00fc31e816081972b047cc83aa818f2b043cc8ac4807f20cc6424007800e00fc061c1af042e0bea01fc007007e2bd45678abf13de48dc05ecbb917da02f43a68ec71a4a1644509403f800e00fc4f98ac115a2476c04dcbed013602f453a874d180a201c3e2403f800e1c443ca805924b63f6401f80c3073a0a547d880bd1595030e55c91af157628246b486430f1500fe00080070f2a1c449138fd924b601648398327018617d401f87f3073a1e8414a8955087622ec34d818502f6060493180bd14fa191c0928107018e21b431982a1081607bc61e40c78e2221bc7a681f5117a10243b588dd0c6d02f623f8a54808f21bc7a687950e22489c1a280691eee3c7c066830b008d01b61848dc2800f01b40ca81af0f2a1c4491380d91e3e0e743c382050612044c4bc800710de3d3409040a380021934140406d81462bd455f89ef00da2b7477d839d07362be2036c0a301f6028c57a8af9000219642fa800518562bdc36a806d0ae615ac8b38c3a81470c9c05189f3017a2b7c32185e3174a0e741cd8b00817b02f44f980c190b22c0205ec00107920d2470c85f5017a436c05fc7cb04a902f6000860113e629d45808cf90ffa22e4214819b241a16345f240a38f2a1c4492d8059064e3ef47ec80a304c22edc8dc8fb10069028e000879500b2030c839871124b600fc6f882650fd2489c7ec8fbd07920d242fa865924c60d0c05e8e1f04b20e744e5843b117606140c08125020a041c1d38e47014649b42b58254817b099423e911711c61b543e740a3848222946ac81e511790276001909d128e426204dc43117da29543538a7519a2328c8d985bb094d017632485e50d3e42647a680d503ad00fe3ca871124b622dc45c90d50876066c27f86070b4a1f8a007c5710ba5000e1ad80018002000c18281e3001e00fc15e82d5055e0c1c6b48c0d1cc2026c3d040338cae04ba007c00101ca000e0018ab300022a9c0e489db001e00cc11b8aa90552190c64c8a09004f398401a40139412190c64c80348007004c08980a30f4a045402e80010702096c1778003001e027401340a380260174000838104b60bbc08981cf0006003c3b28d69181a39840138787129e027408a83211cbe003c00083810006004c02e82ef04b606ec013809d0226073c7308d69181a1e1c4c1890d06a20fcc39c80b900961ea408b824d1fca0cbc34d858d0062141426a80cb171902761a8888b1486095c5928d670a3a09a2035c6490095009e00081cf001e03641098b191945004e035801300ba009c009844100020e0445d86a520da2f248d980859cc2015a035c05d010a00041c0801300d6462c836844111762cc42c887e917921a6c007890708fa0d9457080f302ee05ac164408580020e04035906d0026110445d8b310b222f241b2820e80d700040098441070222ec598859117922b8c5e7890723661aa448c8481017d004e00083810006003c56a806b046e2b2c3d28a930026290c59280ef0a3a139c53e85e30c7627440828fdb1ace3dd2035c00113c6004c1c080c115aa41b402e8acb20a6197c49c8065132e02f403582f50bca3404822919b025606aa035c001070202f455c835115aa278c02e8acb013641b400980c1001e16c427385e300d200d442d8e4d11c246fc42f847d15a61fa4079816b06a901760008381000600fe11b800e8027000456a800f0702000c19d886d067a2ae444580130f221e945498a4304ae2c941b782371ace0ec428e837b0201004e00089e3070221ac19e8ab900262b2c4e68ad520da026c43684e700d200d442d80848027000c007806f002600be0fe809c8027000456a8eab15a61fb40094027937e2b8a007c00f004e0a341578001057a0b5441981e3060a0c1c04d8e61039630343d04027804e003e000802f001e081419881c9039e06bc089830903761e645dc88df036212041778efb018e25e4051403d83620814032863d113a26d43d08cef101e01aa007c02f000200f42028381001e276c1498ab31dde2aa40e38efb20a620c201ec02f007a039c000906d007e27cc5688adf20a60d9201fd06d10661e645dc88df01d611046318b3112022f242c8805d1412026c48c83fb007d03ae5dc8799017a00044f184e7159641fc0cb40e780022c044fd8ad515c6110477d8e810346318a05fc90b059a1dc45d989b8807b00044ed8293155e2a9c5598eef1552071c5dc848120a6282401e403fa44e3f542708f70805f0004017833106121094001402f805e0a7c5598aaf000a2ac43938eef00022a9c5dc88df08fa11fc36a8aa506a222bc50d85f50cb201b41a1812f1a2a1a4c2b9927b0562)))) (q (q (q (ReplayFast.packedGroup 6 0x65402680d91a1a0ad410280070eca02ac08a811f037604840e7821719a20c848b48c19095605fc0d280870f0e1e843b88951121a10bc0448e5f0a0234dc035858918bd04860008113032a013408f8349111609943968d0d056a1d941e482ef181a0e747a6873d0f4226340908105075a15e412e884d0ae228d43cd412185de096c0dd8205224a0b847ae8edc823f17d406340578422015a01ac5e3006904760c3816081031fa404041198002222c461410193ce04ca04dcba119b900c68308554804f00041e48349028204840a84011800e004411b803101363dbc0808007002208dc018809b099a3dbc72186a9004e1ab436a869b0f521c9408c811d08e2222c1624119800e004411b80310232133404d8f6f1c861aa401388b90eee047c3a6815f0f4a2a4a08ec0010fd20a5c3ae85150a1608d4116816300f1046600080110176001a04dc007002208dc018809b0bd613340808133116e1fa468284f90232139c2d081108137001c0098010804f001c0088237158a0444013401380021ea4392888b018e195c12e822d20ae371428840118022004c01881011245004600980310136004427381110862477204dc013000e02ac201811d19ba026c018811f116e22e40c380270e9a10e4549813b1595009e0188ab9157646bc64c80268137026c562411f89ce1d34088411d800e02ac0098031202e1374266809b0ffa48dc2c5409b80622be456a8139013502ae00083cb006d004e01880ab0ada00040038031013e100c491869b0156028c12e87310c9a08043b287bd023a337445c842916ae004c014811f0ef209bc2998535112618aa08fc0010692222c4158c5710ba06dc78040138026216470f411d800e02ac3de803112461a6c051825d0e62222c3b287e9023a047c4e981230051047e70f87fd0a4104760008349079a498c1d483ad10f6381a04fc00106920f2c3d883951aee12bc12b8037013e3eac6b68469062614e41c240ab8062001c2fa80ab12461a6c0638df123ba354c326862109f204b464082d6818f047c00040ab80020d241e587b1072a4acc2578037071608bc189818d035100c600380ab046e00c406387e9099a22dc34f81328157001c06381550e5a00c43f4828f080622dc34f8cdd026604740944031818e001c092800102aa02ac3d4834905221fa444583c914ae00c409e8a6d058a374445c8429080e09cc20c80510bb215e2092c001000e099409287a9069204f600083c900ff01fc66c41258002031c1918265000e1cb409287e911160f2414788b70d3622e4214813d0256338432b83911d2a06fc20c85710af104f600083c90692099409e8388824b00040638007046e17d40aa811f84ca1822063c007023e04940ad837b13a6031c09985e50d3e07143b0860c826704cc55d40c78002001c1e481430002001c092815b023e0dec1e4834913a637c40e291dd030e10a40638403015210e40ae815f8872061c0af8161905e32546e983f70925057e570813b1539057657c8ae323722c1c0968e631e9a0d142e040c78f62031a0adc001024a001c11b8df1023e0f2409588b70d36028a0accabb202e342a0a7c0010cae08945f441258002001c08f83c902520dec4e98141024a050e3d485fb1a0904963de80070eca04940f8414180020f241a4888b04ca048488b857900721a1c1c3825d004b005c32b804303860092094c001000e1cb41478051079208dc02ac64d025204ac05191f521661b14047861f08c60df429385470df61bf402a412b91162342094c0010c9a08dc1e483490062028c8fa808f0c3e149c2a5411f8002001c1ef810d11160d2435c8d5502a20474094812b1be2047c45b869f0152279c099c85915c504ae00087a91a0a33fc3ae411f8002001c1ef834902a237c445b869b023d04a604c80071116045c62b90ed099a04840618125824622dc34f88591575048e42c901682430994416411d80020f7c1a481510a52222c6aa810d046e29c41f3842908c6023430d91dc802337c400841198c1a40f2008c8b91aa6004445b41118c862aea087c00121660c5c03c40119172061c26680110e9a10e4565839d0bc61e2c2bf88450536124a008cab91576004455f410185ea1a7c08e40a980022b0c5488abf0f4602a2063c09f0001030e2668ae3176e02d2060c00115761a7c84e8ef3208902f600083cb06a502be0918000810317940d3407b800203dc1cc91f48027191c53d4007815e030c009800713e603045604007802602bc0038739010201ec23f8bb913f602f203dc9df158a1e645dc8153038e120403d40819572278c42c8ad4802702bc003801313e62b0456891db16023eb41d58adf0bc6190c52a8ba5006a02041cd4013815e001c39c80c7099a040400980bd1f622b545dc90531f5a042e606882080272ae48d78ac51202004a080cd87190503ee0c48708817b11fc05e40af815e01b405780d9035e001c18481130f32031c46f8bb90daa1214177825b174a26ac4bc895701f603c40fd40fb8e3206445ce40f180020994062911d14da0df42038677031608b442a40c78756001a057c0af018e001c07884cd10b22c040a78ae281e300041e483491c3229b441f80010a3201dc4098a5103ed032e3368075019502be000800707920eac057807500e6077c232867706da101c7388a290f1a03b432b80cd819a) (ReplayFast.packedGroup 6 0x2c7c0004093812600020efc8770001076e51d800083af295c00041d5a4c200020e8c34d0001072e536800083932d4c00041c396be00020e0c407000106fe17e8000824f000c09341b984e200020a5c14b000106de1ba8000836b483400041ad96ae00020d4c3830001069e2bc8000834b29bc00040ed81da0002047c08f0001068e1f3800081d303a400041a1a12a0002048c0910001067e27a8000833b0f6c000419984aa00020cbcbf10001064e001859c83232d3c000418fa1ae00020c6c59b000105a60b480008317466400041858006112a0c0c77d000105fe805800082f742c4000417786fa00020b7d13b0001058e88e800082c344fc000415f945200020aec00311f9056e73c800082b32cdc00041559cf600020a2c76f0001050e7eb800082833864000413d9882000209ccb93000104ce66c8000825b2e240004125924e0002091c3c9000103de07b800082430d24000411d87120002088c391000104361c5800082170d2c00040e38006038a084c4590001040622d800081ff114400040f986fe000206cc2350001033e1168000819b08cc00040cb844a0002063c3dd000103061e5800081530f3400040a787c6000203fc001079a01fa04fcadf15fe178c5d2822a812f025c003409b800219642fa9262812f00041f38b5705be116c0874073a3222b3c57a8af7088601ca04ac0010b6203dc2fa865524c6189c35986b50a1201e4805822902da166a03dc001044a0d5a039d2270e9d0046000801110ee001a01dc09b13f500e626680b4806f000405388b8800f01ec003803b006e00e4039805501ae048c2f184cd0b2901ee01b803b000e2ae41e18a9080e70484565405595aa0f0c54f40398002001c01d803708f22d5c1f382df0352064c18980f704020ecc32a8cf30c5614f438640378002001c01c803700aa0ecc119834912fe09c43938e47148e31aa01bc001000e00ec01c8047227e44ec0e084990602095c08683b3006e452c265820d126a0a2a02ac0010446001c01d8039013e011e17c83c504b100e601d80ef000214bc01c827b000100ee00080070766011c01d8055012a01ec514809700e604a426688590cae031c0928fad0fda368408e8d00814b1e6489c40738002025401d8007008e029404b83b300aa28a403d8129099a3eb47d8905310b201cc065810b1919029654a83c714fd01ce000865714da447403981df0cee101c3c680cd01d9025e0038a7b078e2a4204ac00100aa00ec00383b30692021c03a80950376029444581511aaa078404b825b01321b6462440a5812a0154043832b0db2023204ac00100aa021c1a48047000e0ecc04a81510bb61ea429485150211026633686910ac611c204bd1ad202a051204ac00100aa021c01d8349000e0ecc04a84cd011a2164060408d8bbe023204ac055010e00ec2ef811713f62b8c5db80b5011b032c336833717c6180a043c001069229b40398ea080bb09944544055800200ec0238007076601540948087011a0d24445837b00ba04ac32b80a900f612d426685a901f20e741cd407b95120f1c54f405d82b204046858a7517be1ff402e80b480ab000402a800707660d240a885a9008e033c3b281170076025406c81bb0226096c177807b1a1a0e7401386d91385009e01382650ae2037c1918289012e1e6a04ac00100aa001c1d9834902a216a408b803b014a133404c81590266025405a40998002015400383b3069202640a840a980020d2400383b3018e02a207ccae305ba03e434d8342813302640f0865b0bba03fa07cc403152a2b743fe8ae113da46fc136821a81bf21341328571146902960008055000e0ecc1a48151007617740888bb70c8216a404c81e101fe190c4f3809581f2343406f839b0f422b7404a80a481ff0114382869b038a22dc3f4802680ab00ec01cc32704c213343218038807700040238007076600ec02883491c32015453680010d8a193411b85df0a82028c6618e09045a130c90640558002011c003803b00a20ecc02a808c817f000407f83491c32193405181f70d8a118c1be85271bee1bec37e818e811b04a490883c709a500ee02380070766000407b80af0caa29c401d83e7063e4474231808d05b20ea460986b4814b29d445b80f90d4618f2023c0a50002001c1d98349008e08cc05f812d035e0bec0cc847d12fe3e3c138412d8002011c738911d0852145462280ea817f0c0c023c3270492004412c80bf04c2192402c80398bc600e40d781950e22011a01cd07f049201645e7839d07362c0401c8af88063000413283430ae219dc336803108d502fe000800706920ecc1358e19017d0296000913f08fa1dd412b80a4825304541e381bc824b278454e41238c86139c090c3c31529043654183c5159d041654283c515a1035e0e783c30229021e54c83c7150501ae00086590bea193405186210c4a144c8e240458d221b4a01cca75052900460868000800f00e4003804500220dac000888b046e021a01cc001000e01143d480110226222c1a4801303f60b1418788df0daa374c23e821717ae00e41e4813d04ba3ccc6e8823505720d8a022c06b0022001c022836b0002222c043c25b01ae301203dc195022607ec17183191ba60ff443740458002001c445806b0022044c68481fb01560dac602847d17ae00e4082807b008a41a2035c0110226)) (q (ReplayFast.packedGroup 6 0x4240fb403984220a5201bc01b000e00c6457802d81fe034c67a81b48047179434f800707e600dc45d860d088a110c0169099116e163c032865f132e24e40d584d90105006e0118263006201546f891910036072402482f923ba22dc59f844508861a9c0c981eb0b4a21ba00dc055232237c4018802304c6004445c8059038a00e40c3804d0d3e1a9c2218065132e01cc00d874509fe1d1c265855b03d2064a00dc03100aa37c4008802306f622e41318059007201340e286a700e6006c6b4809e80ab008c008837b04c2017434f805480bb098483f85e300b2001c1f988b711760cd40ae82cf1ad22e9448b80351802088a02ac00700f6195c060869b00421b540978cc1092a094c6c04039802229fc5658add00722b7a018c023000e126c1d28031009b46446f8800707e622e402c81c50d521a9c0264031800e012c457801100460dec1d280c70936042c01b814f025e01143dd8031091e01f201bc69f006e22da026c18524b60b0457a8af7223e081a025c8af091a0ac40e140378bca1a7c00383f311761834167802d0b1e0272011c023000e042c0259191018200dc024404b804622dc34d800700f6028a024caf915ea001457b402380461ff457a8df1000e4b1c61585f50daa19640978021019602da023c1970091008e1318011000e0fcc0118a8913f62c0457c8e1f00ce00e61e2801a804737c43f482630022001c5808af90046011c4fd801b15a9008e2fa88af021603fc06381db0332065c02482090d6a07f402e8d99004614347054011800e042c01c811300220ad405087a5043a0452008c0390022001c034804b03f2055c02682c706120c3c44581fb031e204c073404d83ca012e0548039000e042c02586d9009a06ec471832b08fa222c71e8cc0809b00e40ca80690226068c02a820d05c62cfa025c039032a01a40898011039e045c04a82ef04b62e940268e611ad21e1c486894f00fe035c08a82c7064209f40258e5e80ff02a4003810b04c601ec03f888b04ae063c7fd80e10a8901fe0348039061206bc0f685f303ce091a034c0a90072001c0858069015e01fc12d86d90656238c445814880ff00e403480af0376055c00381f90152044c00881cf021616c403f81151cc22f3c6b4873d133e025c445821a812f00e42be81130022073c184834e80ff0794034407588fa0582034c039044201540dd8195022600440e78205022e01a406b811506423984177825b179e35a43c38771121a02246c687430096051a034c039044201540dd8195022600440e7820504c60bbc12d8bcf1ad239843c38771129e02246c6873b01de21bc18481af050e07b202ac007115e02a4008810b01ee06b4080809500aa04f478b82c280ab001c085814a8073001c01c888b031e025c0fa806900aa01fc0fc80751a161b6446f89ed16ea039a03fc055012e030c0348d0b099a2b74053800380062a52034c055012e17ac00380391116063c0fa80690fda1fa408b807f013607e40738ae1203a1b6434f860f11c6330487d8483090202c2073c8af00e2315c6d980168137001c01c888b031e025c0fa8055044219ec4578c570db20d1a03fc06910060154008800707e60bd45658127117501a602a80970185015601c8007021616c405380550f2201fc2014055800e16c401c810b015207d4445818f00aa04cc0fc8657019e05ec12e912d023a04c4208809880ab001c01c888b031e03cc0748055014e026c26686430bc622e45e7903b20a601a407386430022178c0349053117240ec5e7800707e62a4c0c2831d1f1a219c41d8a6681d30154053809b00222b2c4f38a9515ba22dc45c831b11d6066a02ac0a70136004408b8ad515c62a7c02a89fb176e22dc74088b90d52110c5e780350cbe245c6b48315043d029e01c80a7002211d201cc09701d2076407480391a15072656f800515c103a600380e903f219b402f801104020cdc46f865b0bbe3c92074c09704c2133407480390022025c1308643117240ec2f184cd15aa2c0457c8bcf00d2110c4e540e98022414c01c8643117240ec2f18bdb179e01a4073ce61113d028607382488073072401c800703f215f407480c30fda20140ec869f018617ac00888bb21f613340508c05122e139a0ecc2d30187045c06140e9800e00e40fc87e90022042c33682010cb614542ef82130b4e1c0c32b85670d1203a421b41c9815e00e611281c904421fa4003810b00721b6407b88df10560764054813c844b004404d82610c8613342f18bdb179e28246b48223100a39843c5422395f22c0440489ca843f24fc94641c9800e042c0a5867b04421fa40e480398cf6045c36c864300721ff44a141c9814e001c321821f0d3619b43dd8caf02b603440e4421f80f6195c457812f00423fec2fc82b10d1221cc3f240e783ca029605280e6810b0844042421d814e024a10dc1330cae033c12e811d0416103c1d440f38fd203cc110418f892e063a071c10b0b6217d444240a1822e183c0c180650c7e265c495864b01c5025604a8006804316c4010400380060282000c7af000102ee05d80008407080c00042179106000210ac6ff0001084e7008000841f22b40004209910200020ffce71000107f6458800083f31fec00041f58d7200020f9c5bd000107760ee800082af055c00041ef897200020f2c52f00010126024800083c3) (ReplayFast.packedGroup 6 0x15e00380ff0022222c09181590382057c1b48b9a80ab042c2a480ff1116048c2458159038206d40118b9b0d0e033c8988419056e132420e81b302e1014e00580350006013e003810b0b621c9444581330cae033c12e820b055a1ea45fc404d990a0612025c01702b900d6001800b0f7a00440ce8765006a00fc02581f1000e0fcc0a98049159642740938d0a809300444e98d730091012e01c800a80933264042403f800e00de45781330cae09740c540358016001c45780548057002c11b8002803f0044287801e8017002c01a81030c02001c6469187179e3a0436c85b1004200b401b802b122e3264583403b82b622bc0858048806b000c01d800b0c86040c00383f3006e00d4781869f213a342c84c8c051f3e0b3c0c1858f122e061201bcad1160228245e78e811ad2398464c8e72806b00dc4808a09000e22bc32181030006042c01a805f0576110c0ad8079117205947f38d24806f190c081800707e60a9456a88e120fe3a0406a400b801600dc00183370849002e001803b000e22bc3de8011021600fc5718adf14fe2b2c5dc800b08fa017c0ad804999ca107c0b291f6807f000c01d87bd0022001c024803f150a002c026403f800600ec02487bd0022001c480804b13a601346b9804f007e015a027c01100162a22026c5f5115e017c32c815b00b9012e0018011001a387a024c003000e042c5688ad5054a2ee49638c0d11be11f40d885f501661964097403b800e04e400d403783922b8a016cad115a6001456a402b9812282438c8ec7244e120c3b887a10ff222dc45c86a7096d008e03b80d902a9008600380ff002228340e0401f8022274c00383f30d3e179484e80b5116e3e7c30a858f02b9006e003804b115e03fc00881b50246122c2098797070e0e9a00bc5e50c921312001c003032a001c1f9801b039e005c0fd8c0902260b2c187823f06323a1c64a9253003d005e0018017037600440de801b039e19240ca82050226398401082110bca43ec4d28771098a1af2010c003002206f40ca80170376192400d81cf078a008c0898e61040a008408a8321179e35a43b88029011234dc82186bc8053073481d84ac80431cb400388af00ea012447088e30cae20ac36a80210f7604241558a350d020682011c113039e08140d7832b06121c445088c33244e0bec02d802b039a037409b401b8006065400383f3003607ec08982cb047e0c647438c951ba60bcc15f801f83d2265200dc01b000e005c457800701fe0054026401d8e5a012c457810b00b2083c0978cf70f76037c247401b8936000c0ca81af0e22001c1f9832b06120bec3b581b10b6e2d1c24f40178036000c0898017003a07ec110830f1ba601d4163401d8072006e00b80030612080446f86d50c9a1b6400880070bea196400e92450c49005e00b8003022600a40ca8007006e06dc0fd820d1269005e001806d0006001c2d8802d01fe17d432c8061003a16c40ed81b702da083427982cb0096005a001c01f0076013c01181c500361a7c001401b8036008c0e291dd0852001c2d8869b0022222c02a820100c621fc32b825d00ca0e1c34281891442014c38386750b8a378a032c5b102160a72031c0070b620154445869b0022042c00e8061070e018c022825f092a0ec2031c18904021a3c02987070b2616fc2a187810aed01862d8810b196601143494053840203ea026c011000e104c069812320c233d40884023809e004400f837b00761ef4026802300072b740018ae2809b001c00d804d117210a4029405d86861aec097404d800e22bc00d87e901e601c40b5849719ca34b42148657009a22ea02cc0ff115e195c1598f2d11461a345a5848e80ab001c07f80111116048c91d404f808e006a026c69b025d0126396810b019609445a240478022001c08580c1111605bc0b080bd070e125c82f84190156477421481110302085200fc01b009a007c014c88b009d007e0268049008e37c400d8765000e0fcc45b91dd0d4a1a8c01d801f0886181c008808502e6387c014404f8022001c07f8123036a122c5cd8cf50e7d01360238df100360044003810b0182222c0b78161017a125c82f808f1ff20432024c047000e37c400d8d2b0061011e00d8039800e042c457872d0022222c0f982b304ba04ac09f814d01f2160a01bc72d115e042c07f80c703b606640488047042e07cc36281ef03fa18742b480f50f0613da00fca93159e007c56940318bea16c4445811903a20754397816d03a5007e03181848037001c1f9801b1be2464402491dd116e061c02c925b0e8a290431e81850c0e263c19b9187191a007c837848309022dec0278b06803f00e40b98afe8037006c00882590f7a00dc17c800b8c8e1b6c2f5800707e6301483486d91b522e9424081071206002c47c89570aba0184351811a8037004400d803104c2013423c82f900220964323801b20fe016400f8b011536326409d401f8c8e41fc480801f063600d2026c031002209643238007009603fc02e869b025e195c4518f2d08fa1a340bc4031800e006c018805905f201345808a9b15ea1ff46068fce809b006c0088259000e00c417c8d690bea016423c8659025e0ac417388af1df61dc400f90730636013430384451175007e77d8a9915f23c7419081c7003d01362fa8601000e042c839831b0f8a05d452a847d083e))) (q (q (ReplayFast.packedGroup 5 0x22341db803a8033000c1f2400d8022000c146800d002f000c1224001800600440be8003002e09141d58123003e006407f85b102b2008c00081c08033000c00280070022091400c801705ca0a3400d851713521c6414289151919007e00182450036077c04680868037048c1d58139019a07940c881b9029e05dc0af90610cda0dda00bc003048a03140b181bf075603c40e5808702ee005c07280510eaa075c37886f30a9d00660028003048a0eac3f4868b018a005e0b182650e4e048c0e081cb010e05dc06d815f201215cc076401180060b52005c88b0bea16c408f80e303a200c40ea872f0d6a1acc0b6818d00f100262d78304800f000c183400583c6000e003801100061e44002800902260ad43d2819d0e4a04540a180cd025a005c2d1817f09f2142c0dd815b01a20064148820312b616c2004c00500061e44008800b033a1c94004801b0d3e020445b401b8016001401f804e8013006c00481350005006e00b800b8012100c00140098012002a00cc007019a00140cf812d0b4605fc085809300061e4411381a8802f08dc002400b808e0012004c0bb000b000c00281af0f32044a002c0050006002c05282db0012427421481fe8013001400180a5000e002433680168013001c004801782b607fa004c0070b62000c3c8851503c214c4075887f0e5205b42cc8008801700140018791034a0292002c2490007005c0088005037a002c0dd8649040a000c05d8057022a04a40e781131cc20c8400d81fb061e374c64a8fd524a600641fd80290c79006e08981cf000e0fcc05c8036802f00140d78011037a002c0dd80030e72001c1f9801b039e2404089830906560bec23e801f03f60bac174871924a616dc476895512ae0bc474f87d1007a137c00b8c7c803f001c963805f0075006e008800701fe048c0ac80210382057c74a887108322e6a005c003046e001408981af258e0eac001400580060044003810b00160ecc00d80050126015c23c40058036002c0018011003e041423c800500061c9c0dc4005899600b400283c51511007e1d9801102be001c08580ff027204340ac80211d2a21c420c81dc8037002c1d980030022001c085801f0036024c23c803900a9006e0058003002200ac005801f0006001c09c801b107d007e0018007006a01bc00f403580060044015c30308f1007e00385b10766004407f8139024a122c20980d300360e1c385808a8017000c008800b033a00d4029802b0022274c00f8d730022274c0248b0702e608643fc8242803f007c0a9800707e6012c6d08d01105e061c026401f803e2b8a025c011000e0fcc5838a8715c2054c84e804b1a15) (ReplayFast.packedGroup 4 0x3c6848010800f000c1428013057a004400280070159004e0018009050a28cc03586ea801f002400182e4801b002400280030d15002600180050026003c15e80090fd2342a004c001001e004c00688af001215ec34b8001001a01c444588af00121ea468280fd0a2a142c24b815b02cd004e000800d006e0022007c001046e0022006c003050a000c00080090e5a1ea400986d919a20c1409181451e2e0004445878506ce14a42938043034d00260018011000a002415e800d0192099a004c001001a00bc004400d8006002400b8305001a000c0008495076e0114294884d0bba003a006c0030022001400683110642100c13380191056364200cc001007619b4085872d13e228041588032802f000400e8009800600440028009057a099c00c80c9002d00660088003000a0a1413391e90609005e00082650e5a04844458123004e445c0a881a70d0e04ac1c380248013000c14280170012000400681210246050400c812b00a204f405f808e8033068c0d682df021d005e08f8000801b02ac000c0030022005c0008305051a20cc006801919460a1400d8c650621006e0018005057a0304066819102d207943db814502aa0344830887310f21c9c1bd8ffb07f2426404c401980060014008828d1066005c00087e90d1600646e1800300be)) (q (ReplayFast.packedGroup 2 0x16c42bd8657019e097410582ad17f21e440058cb90609002e000888b02460102002c00900060044002800b060a099c51980130622100c1908d90802700240008003146631ac0b0400b8022003c68480011116048c003804104ba122c0ac80ff002a002c2d880d3082608f467a816d11ae3a540884007800e) (ReplayFast.packedGroup 0 0x3c0088d09001200040018011001a001405d83110e4a001c44581211466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472484 : (runProg 6 (evenMask 217) (s2472484,get4 s2472484 0) p2472484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h58 h59 h61 h63 h64 h91 h100 h107 h112 h120 h122 h127 h188 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472484 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2766,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z828 65),Z3934,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1442,Z2117⟩,⟨⟨(R u7 Z295 7),(R u121 Z2943 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z4023,Z984,Z984⟩,(R u63 Z1543 63),Z2311⟩,⟨⟨Z472,Z3324,Z472,Z472⟩,⟨(R u71 Z1144 71),(R Z4154 u120 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1710,(R u112 Z2478 112)⟩,⟨⟨(R u6 Z648 6),Z3633,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1307,(R u6 Z1912 6),Z2632⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2801 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z871,Z3954,Z871,Z871⟩,Z1477,(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3102 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z4045,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1592,Z2336⟩,⟨⟨Z538,Z3385,Z538,Z538⟩,Z1181,(R u43 Z1763 43),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z691 7),Z3727,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1366 91),(R u70 Z1949 70),Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2819,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3976,Z898,Z898⟩,Z1494,Z2223⟩,⟨⟨(R u65 Z396 65),Z3186,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4084,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1628,Z2363⟩,⟨⟨Z574,Z3475,Z574,Z574⟩,(R u57 Z1226 57),(R u100 Z1841 100),Z2554⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1392,(R u71 Z1991 71),Z2704⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2882 u184 184),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z4002,Z947,Z947⟩,Z1517,Z2276⟩,⟨⟨Z440,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z440,Z440⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1656 1),(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨Z612,Z3546,Z612,Z612⟩,Z1272,Z1879,(R Z2592 u122 122)⟩,⟨⟨(R u112 Z784 112),Z3912,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1414,Z2064,Z2749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2771,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3940,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1452 u61 61) u157 157),Z2130⟩,⟨⟨(R u71 Z301 71),(R u121 (R u91 Z3029 91) 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,(R Z4028 u120 120),Z992,Z992⟩,(R Z1555 u27 27),Z2317⟩,⟨⟨(R u43 Z481 43),Z3351,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1152 71),Z4159,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1721 100),(R u112 Z2485 112)⟩,⟨⟨(R u70 Z661 70),Z3644,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1317 u122 122),(R u6 Z1920 6),Z2643⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2805 u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3962,Z876,Z876⟩,Z1481,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3137 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,(R (R Z1610 u64 64) u160 160),Z2348⟩,⟨⟨(R Z552 u140 140),Z3413,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1189,(R u100 Z1778 100),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1370 91),Z1958,(R u100 Z2676 100)⟩⟩,⟨⟨⟨Z141,(R u63 Z2824 63),Z141,Z141⟩,⟨(R Z922 u27 27),Z3982,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1500,Z2239⟩,⟨⟨(R u65 Z405 65),Z3198,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1634,(R u112 Z2368 112)⟩,⟨⟨Z578,Z3495,Z578,Z578⟩,(R u121 (R u91 Z1246 91) 121),(R u100 Z1848 100),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z739,Z3898,Z739,Z739⟩,(R u91 Z1402 91),(R u71 Z1999 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2926 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z4006,Z957,Z957⟩,Z1522,Z2287⟩,⟨⟨Z450,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z450,Z450⟩,⟨(R u7 Z1113 7),Z4133,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1675 65),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z619,Z3560,Z619,Z619⟩,Z1281,Z1884,Z2606⟩,⟨⟨(R u1 Z798 1),Z3918,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1418,(R u57 Z2074 57),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3944,Z849,Z849⟩,Z1457,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z3083,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,(R u91 Z1565 91),Z2324⟩,⟨⟨(R u91 Z506 91),Z3372,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,Z1727,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1321 u122 122),(R u6 Z1925 6),Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2810,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3968,Z884,Z884⟩,Z1485,(R u43 Z2183 43)⟩,⟨⟨(R u1 Z370 1),(R u121 Z3150 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4058,Z1045,Z1045⟩,Z1616,(R Z2355 u48 48)⟩,⟨⟨Z556,Z3427,Z556,Z556⟩,Z1200,(R u100 Z1827 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z706 7),Z3811,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1374 91),(R u7 Z1971 7),(R u100 Z2683 100)⟩⟩,⟨⟨⟨Z188,(R (R Z2853 u120 120) u127 127),Z188,Z188⟩,⟨Z928,Z3988,Z928,Z928⟩,Z1508,(R u112 Z2262 112)⟩,⟨⟨Z421,(R Z3205 u122 122),Z421,Z421⟩,⟨(R u70 Z1086 70),Z4096,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,Z2374⟩,⟨⟨Z590,Z3505,Z590,Z590⟩,(R u121 (R u91 Z1255 91) 121),Z1852,Z2573⟩,⟨⟨(R Z763 u48 48),Z3902,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u91 Z1406 91),(R u71 Z2004 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2935 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z964,Z4010,Z964,Z964⟩,Z1528,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z457,(R u112 Z3309 112),Z457,Z457⟩,⟨(R u7 Z1122 7),Z4137,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1682 65),(R u112 Z2467 112)⟩,⟨⟨(R Z628 u69 69),Z3603,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1292 u58 58) u154 154),Z1892,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z806 1),Z3926,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1427,(R u57 Z2081 57),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2788,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3948,Z860,Z860⟩,Z1468,Z2150⟩,⟨⟨(R u71 Z313 71),Z3097,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,(R Z1584 u127 127),Z2328⟩,⟨⟨Z529,Z3378,Z529,Z529⟩,Z1172,Z1736,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1356 91),(R u70 Z1941 70),Z2652⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z2814 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,(R Z3972 u120 120),Z894,Z894⟩,Z1490,(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4077,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1623,(R u112 Z2359 112)⟩,⟨⟨Z563,Z3446,Z563,Z563⟩,(R Z1215 u120 120),(R u100 Z1834 100),Z2541⟩,⟨⟨(R u71 Z721 71),Z3824,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1388,(R u7 Z1977 7),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2862,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z935 91),Z3994,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1512,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨Z431,(R Z3209 u122 122),Z431,Z431⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨(R Z604 u5 5),Z3521,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u121 Z1261 121),Z1869,Z2586⟩,⟨⟨(R u112 Z775 112),Z3906,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u91 Z1410 91),(R u100 Z2038 100),Z2738⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2939 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z975 u148 148),Z4016,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1532,Z2306⟩,⟨⟨Z466,Z3319,Z466,Z466⟩,⟨(R u7 Z1129 7),(R Z4149 u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,(R u112 Z2474 112)⟩,⟨⟨(R u6 Z641 6),Z3610,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1296,(R Z1902 u69 69),Z2626⟩,⟨⟨(R Z814 u145 145),Z3930,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1431,(R u121 Z2100 121),Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3935,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1445,Z2122⟩,⟨⟨(R u7 Z296 7),(R u121 Z2944 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z4025,Z986,Z986⟩,(R u63 Z1544 63),Z2313⟩,⟨⟨Z473,Z3325,Z473,Z473⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1715 u36 36),(R u112 Z2482 112)⟩,⟨⟨(R u6 Z650 6),Z3635,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1309,(R u6 Z1914 6),Z2637⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2802 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3957,Z872,Z872⟩,Z1478,Z2165⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3103,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4046,Z1032,Z1032⟩,Z1595,Z2337⟩,⟨⟨Z540,Z3386,Z540,Z540⟩,Z1184,(R Z1769 u36 36),Z2511⟩,⟨⟨(R u7 Z694 7),Z3742,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1367 91),(R u70 Z1950 70),Z2662⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 Z2820 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3979,Z902,Z902⟩,Z1496,(R u43 Z2226 43)⟩,⟨⟨(R u65 Z399 65),Z3187,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4085,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1629,Z2365⟩,⟨⟨Z575,Z3488,Z575,Z575⟩,(R u57 Z1234 57),(R u100 Z1842 100),Z2560⟩,⟨⟨(R u71 Z730 71),Z3895,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1393,(R u71 Z1993 71),Z2707⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2883 u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4003,Z951,Z951⟩,Z1518,Z2278⟩,⟨⟨Z442,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z442,Z442⟩,⟨(R u70 Z1103 70),(R Z4119 u120 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1661 u161 161),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨Z613,Z3547,Z613,Z613⟩,Z1274,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z786,Z3913,Z786,Z786⟩,Z1415,(R u57 (R u43 Z2067 43) 57),Z2750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3941,Z840,Z840⟩,(R (R Z1453 u61 61) u157 157),Z2135⟩,⟨⟨(R u71 Z302 71),(R u121 (R u91 Z3040 91) 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4029,Z998,Z998⟩,(R u91 Z1561 91),Z2318⟩,⟨⟨(R Z495 u27 27),Z3352,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1722 100),(R u112 Z2486 112)⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1318 u122 122),(R u6 Z1921 6),Z2644⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3965,Z878,Z878⟩,Z1482,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3138 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4054,Z1039,Z1039⟩,(R (R Z1612 u64 64) u160 160),(R Z2351 u48 48)⟩,⟨⟨(R Z553 u140 140),Z3415,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1190,Z1784,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1371 91),(R u7 Z1965 7),Z2677⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2829,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z924 u27 27),Z3983,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1502,(R (R Z2249 u36 36) u48 48)⟩,⟨⟨(R u65 Z409 65),Z3199,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1074 6),Z4091,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1635,(R u112 Z2369 112)⟩,⟨⟨Z579,Z3498,Z579,Z579⟩,(R u121 Z1249 121),(R u100 Z1849 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z745,Z3899,Z745,Z745⟩,(R u91 Z1403 91),(R u71 Z2000 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2927 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,(R Z4007 u120 120),Z958,Z958⟩,Z1523,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z451,(R u112 Z3302 112),Z451,Z451⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1676 65),(R u112 Z2462 112)⟩,⟨⟨Z622,Z3598,Z622,Z622⟩,Z1286,Z1886,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u1 Z800 1),Z3921,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1419,(R u57 (R u43 Z2076 43) 57),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2785,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3945,Z854,Z854⟩,Z1459,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),Z3085,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4035,Z1002,Z1002⟩,(R u91 Z1566 91),Z2325⟩,⟨⟨(R u91 Z512 91),Z3373,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1163,(R u100 Z1730 100),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1353 91),(R u70 Z1935 70),Z2648⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2811 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3969,Z886,Z886⟩,Z1486,(R u43 Z2185 43)⟩,⟨⟨(R u1 Z373 1),Z3158,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,(R Z4059 u120 120),Z1048,Z1048⟩,Z1617,(R u112 Z2356 112)⟩,⟨⟨Z557,Z3441,Z557,Z557⟩,(R Z1212 u120 120),(R u100 Z1828 100),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1375,(R u7 Z1973 7),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z2854 u120 120) u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z929 91),Z3989,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1509,(R u100 Z2263 100)⟩,⟨⟨Z424,(R Z3206 u122 122),Z424,Z424⟩,⟨(R u70 Z1089 70),Z4097,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,Z2380⟩,⟨⟨Z599,Z3506,Z599,Z599⟩,(R u121 (R u91 Z1257 91) 121),Z1860,Z2579⟩,⟨⟨(R u112 Z769 112),Z3903,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u91 Z1407 91),Z2005,Z2729⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2936 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z972 u148 148),Z4011,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1529,Z2303⟩,⟨⟨Z459,(R (R Z3312 u120 120) u127 127),Z459,Z459⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1684 65),(R u112 Z2469 112)⟩,⟨⟨(R Z631 u69 69),Z3606,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1293 u58 58) u154 154),Z1895,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z808 1),Z3927,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1428,(R u57 Z2083 57),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2796,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3951,Z863,Z863⟩,Z1471,Z2152⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3099 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z4042,Z1019,Z1019⟩,Z1587,Z2329⟩,⟨⟨Z533,Z3380,Z533,Z533⟩,Z1174,Z1744,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1358 91),(R u70 Z1944 70),Z2654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2815 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3973,Z895,Z895⟩,Z1491,(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4079,Z1057,Z1057⟩,Z1625,Z2360⟩,⟨⟨Z564,Z3469,Z564,Z564⟩,Z1216,(R u100 Z1837 100),Z2547⟩,⟨⟨(R u71 Z723 71),Z3825,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1389,(R u7 Z1978 7),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2863,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3997,Z937,Z937⟩,Z1513,(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨Z433,(R Z3210 u122 122),Z433,Z433⟩,⟨(R u70 Z1097 70),Z4114,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1649 1),(R u43 Z2395 43)⟩,⟨⟨Z607,Z3522,Z607,Z607⟩,Z1269,(R Z1874 u5 5),(R Z2588 u122 122)⟩,⟨⟨Z777,Z3907,Z777,Z777⟩,(R u91 Z1411 91),(R u112 Z2039 112),Z2745⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2940 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z976 u148 148),Z4018,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1533,Z2307⟩,⟨⟨Z468,Z3320,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1698,(R u112 Z2475 112)⟩,⟨⟨(R u6 Z642 6),Z3611,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1297,(R Z1904 u69 69),Z2627⟩,⟨⟨(R u65 Z821 65),(R Z3931 u120 120),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1436,(R u121 Z2107 121),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2768,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z832 65),Z3936,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1450 u61 61) u157 157),Z2124⟩,⟨⟨(R u7 Z297 7),(R (R u121 Z2945 121) u122 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z4026,Z990,Z990⟩,(R u63 Z1549 63),Z2315⟩,⟨⟨Z474,Z3327,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1716 u36 36),(R u112 Z2483 112)⟩,⟨⟨(R u6 Z651 6),Z3637,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1312,(R u6 Z1915 6),Z2641⟩⟩,⟨⟨⟨Z35,(R Z2803 u120 120),Z35,Z35⟩,⟨Z873,Z3958,Z873,Z873⟩,Z1479,(R Z2166 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,Z1601,Z2339⟩,⟨⟨(R Z550 u140 140),Z3388,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1186,(R u100 Z1773 100),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z695 7),Z3743,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1368 91),(R u70 Z1951 70),Z2665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 Z2821 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3980,Z905,Z905⟩,Z1497,(R u43 Z2227 43)⟩,⟨⟨(R u65 Z402 65),Z3192,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),(R Z4086 u120 120),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1632,(R u112 Z2366 112)⟩,⟨⟨Z576,Z3489,Z576,Z576⟩,(R u57 Z1235 57),(R u100 Z1846 100),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1394,(R u71 Z1994 71),Z2712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2884 u64 64) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4004,Z952,Z952⟩,Z1519,Z2280⟩,⟨⟨Z443,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z443,Z443⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,(R u65 Z1670 65),(R u112 Z2410 112)⟩,⟨⟨Z616,Z3550,Z616,Z616⟩,Z1275,Z1881,Z2594⟩,⟨⟨Z792,Z3914,Z792,Z792⟩,Z1416,(R u57 Z2070 57),Z2751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2777,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3942,Z845,Z845⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4030,Z999,Z999⟩,Z1562,Z2320⟩,⟨⟨Z501,Z3353,Z501,Z501⟩,⟨(R u71 Z1155 71),(R Z4162 u120 120),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1724,(R u112 Z2487 112)⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1319 u122 122),(R u6 Z1923 6),Z2645⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2807,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3966,Z880,Z880⟩,Z1483,(R u43 Z2177 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3148 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,(R (R Z1613 u64 64) u160 160),(R Z2352 u48 48)⟩,⟨⟨Z554,Z3417,Z554,Z554⟩,Z1191,(R Z1798 u107 107),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z703 7),Z3767,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1372 91),(R u7 Z1967 7),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2844,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z925,Z3984,Z925,Z925⟩,Z1505,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨(R u65 Z412 65),Z3200,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1076 6),Z4093,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1636,(R u112 Z2371 112)⟩,⟨⟨Z580,Z3500,Z580,Z580⟩,(R u121 Z1251 121),(R u100 Z1850 100),Z2568⟩,⟨⟨Z751,Z3900,Z751,Z751⟩,(R u91 Z1404 91),(R u71 Z2002 71),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2928 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z962,(R Z4008 u120 120),Z962,Z962⟩,Z1525,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z453,Z3303,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4135,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),(R u112 Z2464 112)⟩,⟨⟨Z625,Z3599,Z625,Z625⟩,(R Z1290 u154 154),Z1889,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3922,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1420,(R u57 (R u43 Z2078 43) 57),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3946,Z856,Z856⟩,Z1460,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z3095,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4037,Z1003,Z1003⟩,(R u91 Z1571 91),Z2326⟩,⟨⟨(R Z522 u107 107),Z3375,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1168,(R u100 Z1731 100),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z674 70),Z3668,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1354 91),(R u70 Z1938 70),Z2649⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2812,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3970,Z889,Z889⟩,Z1487,(R u43 Z2188 43)⟩,⟨⟨(R u1 Z376 1),Z3178,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1619,(R u112 Z2357 112)⟩,⟨⟨Z559,Z3443,Z559,Z559⟩,(R Z1213 u120 120),(R u100 Z1831 100),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1386,(R u7 Z1974 7),Z2688⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z2856 u120 120) u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3990,Z931,Z931⟩,Z1510,(R u100 Z2264 100)⟩,⟨⟨Z425,(R Z3207 u122 122),Z425,Z425⟩,⟨(R u70 Z1091 70),(R Z4098 u120 120),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2382⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 (R u91 Z1258 91) 121),Z1863,Z2580⟩,⟨⟨Z771,Z3904,Z771,Z771⟩,(R u91 Z1408 91),Z2011,Z2730⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2937 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z973 u148 148),Z4012,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1530,Z2304⟩,⟨⟨Z460,Z3317,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4147,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1685 65),(R u112 Z2471 112)⟩,⟨⟨Z633,Z3608,Z633,Z633⟩,(R (R Z1294 u58 58) u154 154),(R Z1900 u69 69),Z2624⟩,⟨⟨(R u1 Z809 1),Z3928,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1429,(R u121 Z2096 121),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3952,Z866,Z866⟩,Z1475,Z2158⟩,⟨⟨Z315,(R Z3100 u122 122),Z315,Z315⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1589,Z2334⟩,⟨⟨Z534,Z3382,Z534,Z534⟩,Z1176,Z1746,(R u57 Z2503 57)⟩,⟨⟨Z682,Z3691,Z682,Z682⟩,(R u91 Z1360 91),(R u70 Z1946 70),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2817 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3974,Z896,Z896⟩,Z1492,(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z4081,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1626,Z2361⟩,⟨⟨Z565,Z3470,Z565,Z565⟩,(R u57 Z1223 57),(R u100 Z1838 100),Z2548⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1390,(R Z1979 u167 167),Z2700⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z2880 u64 64) u184 184),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z939 91),Z3998,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1514,(R u112 Z2268 112)⟩,⟨⟨Z434,(R u63 Z3231 63),Z434,Z434⟩,⟨(R u70 Z1099 70),Z4116,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1650 1),(R u63 Z2396 63)⟩,⟨⟨Z609,Z3524,Z609,Z609⟩,Z1270,(R Z1875 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u112 Z778 112),Z3908,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1412,(R u112 (R u100 Z2042 100) 112),Z2747⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2941 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z977 u148 148),Z4019,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1534,Z2309⟩,⟨⟨Z469,Z3321,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,(R u112 Z2476 112)⟩,⟨⟨(R u6 Z644 6),Z3613,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1301,Z1905,Z2629⟩,⟨⟨(R u65 Z824 65),(R Z3932 u120 120),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1439,(R u121 Z2109 121),Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2770,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z834 65),Z3939,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1451 u61 61) u157 157),Z2126⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z3027 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z991,Z4027,Z991,Z991⟩,(R u63 Z1550 63),Z2316⟩,⟨⟨(R u43 Z478 43),Z3328,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1150 71),(R Z4158 u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1720 100),(R u112 Z2484 112)⟩,⟨⟨(R u6 Z653 6),Z3641,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1316,(R u6 Z1918 6),Z2642⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2804,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3961,Z875,Z875⟩,Z1480,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3136 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4050,Z1035,Z1035⟩,(R (R Z1609 u64 64) u160 160),Z2346⟩,⟨⟨(R Z551 u140 140),Z3390,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1187,(R u100 Z1775 100),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1369 91),Z1952,Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 Z2823 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u27 27),Z3981,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1499,(R u43 Z2233 43)⟩,⟨⟨(R u65 Z403 65),Z3193,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1633,(R u112 Z2367 112)⟩,⟨⟨Z577,Z3491,Z577,Z577⟩,(R Z1237 u27 27),(R u100 Z1847 100),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,Z1395,(R u71 Z1997 71),Z2719⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z2885 u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z4005,Z954,Z954⟩,Z1520,Z2283⟩,⟨⟨Z448,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z448,Z448⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R u65 Z1673 65),(R u112 Z2412 112)⟩,⟨⟨Z618,Z3555,Z618,Z618⟩,Z1277,Z1883,Z2601⟩,⟨⟨(R u1 Z795 1),Z3917,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1417,(R u57 Z2072 57),Z2752⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3943,Z847,Z847⟩,Z1456,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z3072,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,Z1563,Z2323⟩,⟨⟨(R u91 Z503 91),Z3359,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1156 71),(R Z4163 u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1725,Z2488⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1320 u122 122),(R u6 Z1924 6),Z2646⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2808 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3967,Z882,Z882⟩,Z1484,(R u43 Z2181 43)⟩,⟨⟨Z368,(R u121 Z3149 121),Z368,Z368⟩,⟨Z1043,Z4057,Z1043,Z1043⟩,Z1614,(R Z2353 u48 48)⟩,⟨⟨Z555,Z3424,Z555,Z555⟩,Z1194,(R u100 Z1826 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z704 7),Z3774,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1373 91),(R u7 Z1968 7),Z2682⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2845,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u91 Z926 91),Z3987,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1506,(R u112 Z2261 112)⟩,⟨⟨Z417,Z3204,Z417,Z417⟩,⟨(R u6 Z1077 6),Z4095,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,Z2372⟩,⟨⟨Z586,Z3501,Z586,Z586⟩,(R u121 Z1252 121),(R u100 Z1851 100),Z2570⟩,⟨⟨(R Z761 u48 48),Z3901,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u91 Z1405 91),(R u71 Z2003 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z4009,Z963,Z963⟩,Z1526,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z454,(R u112 Z3306 112),Z454,Z454⟩,⟨(R u7 Z1120 7),(R Z4136 u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1681 65),(R u112 Z2466 112)⟩,⟨⟨(R Z627 u69 69),Z3602,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1291 u58 58) u154 154),Z1890,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z804 1),Z3925,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1421,(R u57 (R u43 Z2080 43) 57),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3947,Z858,Z858⟩,Z1462,Z2145⟩,⟨⟨(R u71 Z312 71),Z3096,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,(R u91 Z1572 91),Z2327⟩,⟨⟨Z527,Z3376,Z527,Z527⟩,Z1170,(R u100 Z1733 100),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1355 91),(R u70 Z1940 70),Z2651⟩⟩,⟨⟨⟨Z88,Z2813,Z88,Z88⟩,⟨Z892,(R Z3971 u120 120),Z892,Z892⟩,Z1488,(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4061,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1620,(R u112 Z2358 112)⟩,⟨⟨Z560,Z3445,Z560,Z560⟩,(R Z1214 u120 120),(R u100 Z1833 100),Z2537⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1387,(R u7 Z1976 7),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2857 u120 120) u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z933 91),Z3993,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1511,Z2265⟩,⟨⟨Z428,Z3208,Z428,Z428⟩,⟨(R u70 Z1093 70),Z4099,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),(R u43 Z2393 43)⟩,⟨⟨(R Z602 u5 5),Z3519,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1260 121),Z1866,Z2583⟩,⟨⟨(R u112 Z772 112),Z3905,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u91 Z1409 91),(R (R Z2033 u36 36) u48 48),Z2736⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2938 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z974 u148 148),Z4015,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1531,Z2305⟩,⟨⟨Z463,Z3318,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1687,(R u112 Z2473 112)⟩,⟨⟨(R u6 Z638 6),Z3609,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1295 u58 58) u154 154),(R Z1901 u69 69),Z2625⟩,⟨⟨(R u1 Z811 1),Z3929,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1430,(R u121 Z2098 121),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2800 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3953,Z868,Z868⟩,Z1476,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3101 u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),(R Z4044 u120 120),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1590,Z2335⟩,⟨⟨Z537,Z3384,Z537,Z537⟩,Z1178,(R u43 Z1760 43),(R u57 Z2505 57)⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,(R u91 Z1365 91),(R u70 Z1947 70),Z2658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2818,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3975,Z897,Z897⟩,Z1493,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1627,Z2362⟩,⟨⟨Z567,Z3472,Z567,Z567⟩,(R u57 Z1225 57),(R u100 Z1839 100),Z2551⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1391,(R u71 Z1988 71),Z2703⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2881 u64 64) u184 184),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),Z4001,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1516,(R u100 Z2269 100)⟩,⟨⟨Z437,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z437,Z437⟩,⟨(R u70 Z1100 70),Z4117,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),(R u63 Z2398 63)⟩,⟨⟨Z610,Z3545,Z610,Z610⟩,Z1271,(R Z1876 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R u112 Z781 112),Z3911,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1413,(R u112 (R u100 Z2048 100) 112),Z2748⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2942 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4021,Z981,Z981⟩,(R u63 Z1538 63),Z2310⟩,⟨⟨Z471,Z3322,Z471,Z471⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,(R u112 Z2477 112)⟩,⟨⟨(R u6 Z647 6),Z3632,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1306,(R u6 Z1909 6),Z2630⟩,⟨⟨(R u65 Z826 65),Z3933,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1440,(R Z2112 u107 107),Z2765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472484 ok2472484)
