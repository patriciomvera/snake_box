import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2156231 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 125359358771296) (lf 128104984289445) (lf 128104984289445)) (lf 128106595131529) (lf 132506789388457)) (node (node (lf 927837191354318982) (lf 11275378728) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 114912858317001) (lf 69826438324327)) (node (node (lf 119307280490633) (lf 10201735192) (lf 119307280490633) (lf 119307280490633)) (lf 106115557187741) (lf 136904298930329) (lf 141303956185305)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 13624729795) (lf 1153045214564909216) (lf 3211529))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 129204361715875) (lf 136355146301546) (lf 129204361715875) (lf 129204361715875)) (lf 120410416439491) (lf 13355938164705535279146)) (node (node (lf 10403111059) (lf 15033475168) (lf 10403111059) (lf 10403111059)) (lf 99517816152213) (lf 14698569923) (lf 140203773485263)) (node (node (lf 120409073901723) (lf 1786001) (lf 120409073901723) (lf 120409073901723)) (lf 4362592315) (lf 53332555767885) (lf 1933500)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (lf 117111747289283) (lf 195720318328868) (lf 3195157))) (node (node (node (lf 6198790635083801870468) (lf 3309935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 15906480331) (lf 62129722712165)) (node (node (lf 99516339626131) (lf 10201653272) (lf 99516339626131) (lf 99516339626131)) (lf 335897) (lf 188022797295686) (lf 1657386792527724592)) (node (node (lf 12684861589) (lf 98966247473176) (lf 12684861589) (lf 12684861589)) (lf 864796144299262110) (lf 123710025195679) (lf 17249067257)) (node (node (lf 125905424130211) (lf 14631370824) (lf 125905424130211) (lf 125905424130211)) (lf 56630687883331) (lf 196819964190790) (lf 3522869))) (node (node (node (lf 1679517) (lf 3162491) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 16040730831) (lf 16175177957)) (node (node (lf 5838659603) (lf 1785991) (lf 5838659603) (lf 5838659603)) (lf 105016045559963) (lf 136903762043093) (lf 1859795)) (node (node (lf 12819095707) (lf 116559507521576) (lf 12819095707) (lf 12819095707)) (lf 141300197728433) (lf 9371950412022486253726) (lf 141303956119745)) (node (node (lf 56628003266595) (lf 139652204838996) (lf 56628003266595) (lf 56628003266595)) (lf 8486466157489772093574) (lf 8781695141208057757862) (lf 3375433)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957412) (lf 136354475212896) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 7969930299079227113608) (lf 136905372803273)) (node (node (lf 401425) (lf 12483338298) (lf 401425) (lf 401425)) (lf 8855301943827497320592) (lf 132506252353737) (lf 110621361574202983892762670)) (node (node (lf 972861642219094152) (lf 12080783412) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685107381) (lf 9150593986187843240088) (lf 136905708339416)) (node (node (lf 7084274890716363292816) (lf 131953475846196) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 15235375299) (lf 15772459235) (lf 3244301))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 139654620758136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 981897982156300482) (lf 130307900334283)) (node (node (lf 14161240211) (lf 15436128358) (lf 14161240211) (lf 14161240211)) (lf 99517749035156) (lf 186923151433748) (lf 9372026984762366017742)) (node (node (lf 981886983818403986) (lf 15302008932) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341807) (lf 1826911) (lf 1720444884026638398)) (node (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (lf 125907840344261) (lf 128108474425541) (lf 3277089))) (node (node (node (lf 368657) (lf 3441009) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 1062963875027697860) (lf 59930565189677)) (node (node (lf 117108525703317) (lf 12080701492) (lf 117108525703317) (lf 117108525703317)) (lf 4362510361) (lf 122610110881991) (lf 141303419347177)) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (lf 1144019871287591070) (lf 122610245099727) (lf 141304358969585)) (node (node (lf 99517413531813) (lf 128656283091016) (lf 99517413531813) (lf 99517413531813)) (lf 113812943986883) (lf 131407277777123) (lf 3309885))) (node (node (node (lf 385041) (lf 3342715) (lf 385041) (lf 385041)) (lf 16040452263) (lf 14966972615) (lf 15906676941)) (node (node (lf 118208171548823) (lf 15301927012) (lf 118208171548823) (lf 118208171548823)) (lf 105015911276699) (lf 123709622509721) (lf 17114800375)) (node (node (lf 14966841503) (lf 125355600674856) (lf 14966841503) (lf 14966841503)) (lf 1153027620231151792) (lf 1585320401457348688) (lf 3195139)) (node (node (lf 127004935774371) (lf 126458199326806) (lf 127004935774371) (lf 127004935774371)) (lf 12101424440460528091144) (lf 132506789404901) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 1044931881915941000) (lf 131956697071716) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8560262142083443753096) (lf 9150666052579048063176)) (node (node (lf 1450129) (lf 13422862408) (lf 1450129) (lf 1450129)) (lf 12148170899) (lf 8855446076609906933904) (lf 132507192090799)) (node (node (lf 32437539397651) (lf 12886089792) (lf 32437539397651) (lf 32437539397651)) (lf 106115557138589) (lf 122610245066907) (lf 1040443)) (node (node (lf 8265006124671490523280) (lf 109963645616186) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 55530505183301) (lf 15504007363) (lf 3162383))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 5167996997) (lf 131407411765419)) (node (node (lf 46732801122323) (lf 16643981317) (lf 46732801122323) (lf 46732801122323)) (lf 170428463366166) (lf 119311307415701) (lf 9372026984762097385646)) (node (node (lf 4093911069) (lf 15704662122) (lf 4093911069) (lf 4093911069)) (lf 8523341855) (lf 69825498701903) (lf 141304358887647)) (node (node (lf 55528357404707) (lf 125357211287616) (lf 55528357404707) (lf 55528357404707)) (lf 8412634141899923931268) (lf 128108474179749) (lf 3326245))) (node (node (node (lf 630829) (lf 3252619) (lf 630829) (lf 630829)) (lf 7449485359) (lf 5302214727) (lf 16175177963)) (node (node (lf 7822122132367603810436) (lf 12886007872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120606745) (lf 9076798002144061571270) (lf 9445818464107210014896)) (node (node (lf 6375596055) (lf 128653061865496) (lf 6375596055) (lf 6375596055)) (lf 35738356162593) (lf 140202699612319) (lf 17249018097)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127007486189767) (lf 131407277777095) (lf 3195205))) (node (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 1712209) (lf 62129856929895)) (node (node (lf 963857191810515078) (lf 15704580202) (lf 963857191810515078) (lf 963857191810515078)) (lf 855787295844221082) (lf 123709622493385) (lf 17114783959)) (node (node (lf 53328528793625) (lf 136350717116456) (lf 53328528793625) (lf 53328528793625)) (lf 1153027620096835744) (lf 141302345490649) (lf 3350935)) (node (node (lf 1035923583082487942) (lf 139652339056726) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 128106595147973) (lf 136905372803303) (lf 3440975)))) (node (node (node (node (lf 73733) (lf 3375457) (lf 73733) (lf 73733)) (node (lf 129204361732267) (lf 131956831289446) (lf 129204361732267) (lf 129204361732267)) (lf 120410416455883) (lf 9150666052579047833768)) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14295916691) (lf 140203907735727)) (node (node (lf 120407194837147) (lf 14228267092) (lf 120407194837147) (lf 120407194837147)) (lf 12685058221) (lf 122060489244826) (lf 2097388)) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (lf 97926681079912863791333380) (lf 8634112179769926238370) (lf 3293455))) (node (node (node (lf 1122313) (lf 3391851) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 83417800140907063963435012) (lf 1187847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 991285) (lf 972894631594852500) (lf 62129856946225)) (node (node (lf 10537361557) (lf 16644186232) (lf 10537361557) (lf 10537361557)) (lf 140200686117039) (lf 12913288357382309134366) (lf 1153061708850118878)) (node (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 1044961022799544484) (lf 3178801))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 100949364644900102929465414) (lf 130307900350669)) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (lf 8120508441) (lf 9076798002144061472918) (lf 9445818463007429755056)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (lf 141300197744829) (lf 8265145767599913156766) (lf 17248952513)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 127008023109831) (lf 128108608413863) (lf 3162439))) (node (node (node (lf 1695879) (lf 1187845) (lf 1695879) (lf 1695879)) (lf 62126769446953) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 119307817394327) (lf 16644104312) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 119311307448473) (lf 3080313)) (node (node (lf 53330676293657) (lf 109963242962996) (lf 53330676293657) (lf 53330676293657)) (lf 13356277955) (lf 141302345490593) (lf 3514795)) (node (node (lf 26940786663433) (lf 15705260138) (lf 26940786663433) (lf 26940786663433)) (lf 119310502125705) (lf 136904835915945) (lf 3391829))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447385737) (lf 126458870415456) (lf 128104447385737) (lf 128104447385737)) (lf 128107668971721) (lf 136904835899593)) (node (node (lf 1187857) (lf 12080021509) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 123709085556937) (lf 61030076833839)) (node (node (lf 720660063086346376) (lf 11274616849) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953559227) (lf 136903761928345) (lf 1153058410315186392)) (node (node (lf 106113677893785) (lf 125356405981236) (lf 106113677893785) (lf 106113677893785)) (lf 14161600707) (lf 1153045214564843680) (lf 3227913))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 139653681234026) (lf 129205167055019) (lf 129205167055019)) (lf 129206509461699) (lf 131407546245347)) (node (node (lf 12013723795) (lf 15301640197) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 14698569875) (lf 140203773485231)) (node (node (lf 120409073868947) (lf 15033171985) (lf 120409073868947) (lf 120409073868947)) (lf 8523358271) (lf 53332555767837) (lf 17181802684)) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (lf 125907840311491) (lf 195719848296484) (lf 3277083))) (node (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992677) (lf 14027432133) (lf 62129722712141)) (node (node (lf 117108525670547) (lf 11274616839) (lf 117108525670547) (lf 117108525670547)) (lf 991273) (lf 188022797295638) (lf 132507192107241)) (node (node (lf 846764701413228692) (lf 102264782405656) (lf 846764701413228692) (lf 846764701413228692)) (lf 1144019871287689390) (lf 140202833862871) (lf 17249067249)) (node (node (lf 99517413499043) (lf 123158724870216) (lf 99517413499043) (lf 99517413499043)) (lf 56630687948871) (lf 196819964190758) (lf 3359031))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 13893198023) (lf 132507057823949)) (node (node (lf 5838725143) (lf 15033171975) (lf 5838725143) (lf 5838725143)) (lf 103916399648939) (lf 119311441764505) (lf 1859763)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 141300197728417) (lf 1843297) (lf 9482770504547611443392)) (node (node (lf 6912532515) (lf 14631485526) (lf 6912532515) (lf 6912532515)) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 139653010145376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8560226109437932765320) (lf 136905372803241)) (node (node (lf 663569) (lf 12885426181) (lf 663569) (lf 663569)) (lf 8855301943827363070096) (lf 8265082710607389065360) (lf 132507192090855)) (node (node (lf 972865490711134344) (lf 12482723857) (lf 972865490711134344) (lf 972865490711134344)) (lf 12685107373) (lf 9150593986187843141784) (lf 1153058410315186392)) (node (node (lf 8264866511433774596240) (lf 136351522422836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8338874188302428700867) (lf 15369789635) (lf 3260685))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 1053955576194228418) (lf 130307900137643)) (node (node (lf 7748434236364146507923) (lf 15704342533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 186922681532436) (lf 9372026984762366017710)) (node (node (lf 981886983952621714) (lf 15435874321) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341791) (lf 53332690001999) (lf 141304358953199)) (node (node (lf 8338730055520019054755) (lf 117660629778496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125908377215173) (lf 130307497681093) (lf 3522851))) (node (node (node (lf 630801) (lf 3457393) (lf 630801) (lf 630801)) (lf 1433647) (lf 1695823) (lf 62129722662989)) (node (node (lf 117110136316053) (lf 12482723847) (lf 117110136316053) (lf 117110136316053)) (lf 8120705077) (lf 122610110881943) (lf 132507057856721)) (node (node (lf 6375612447) (lf 14630977560) (lf 6375612447) (lf 6375612447)) (lf 1144019321196232862) (lf 140202699612375) (lf 141304358969569)) (node (node (lf 125905692598437) (lf 131954818023496) (lf 125905692598437) (lf 125905692598437)) (lf 118210990497987) (lf 128108608643271) (lf 3350935))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (lf 16040583343) (lf 16040714439) (lf 15906676909)) (node (node (lf 711652314142883974) (lf 15435874311) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015911211163) (lf 136903762043081) (lf 16712130791)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620231151776) (lf 1585320401457348640) (lf 3219847)) (node (node (lf 127005338443943) (lf 128657222615126) (lf 127005338443943) (lf 127005338443943)) (lf 1477220814650114056) (lf 136904835916005) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (lf 1663051) (lf 9150666052579048063144)) (node (node (lf 1712273) (lf 14227767301) (lf 1712273) (lf 1712273)) (lf 12550824099) (lf 14430150867) (lf 140203907735783)) (node (node (lf 32437673615379) (lf 13422362641) (lf 32437673615379) (lf 32437673615379)) (lf 12953559221) (lf 122610245001371) (lf 876603)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (lf 55531042054213) (lf 15504007331) (lf 3211535))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 5436448837) (lf 129207851638955)) (node (node (lf 46731190542357) (lf 16644087928) (lf 46731190542357) (lf 46731190542357)) (lf 532533) (lf 118761551708356) (lf 9372022478413690945710)) (node (node (lf 6241394717) (lf 16107044881) (lf 6241394717) (lf 6241394717)) (lf 106115691405487) (lf 69825498701855) (lf 141304358887615)) (node (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (lf 8412670170696942895236) (lf 130307497435301) (lf 3162411))) (node (node (node (lf 9887797121271134814212) (lf 3375481) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3154468903) (lf 6375989323) (lf 132507057873101)) (node (node (lf 7822230218758660702340) (lf 13422362631) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362412057) (lf 8191327264458147414166) (lf 8892402629997261095088)) (node (node (lf 6375858207) (lf 131951596797976) (lf 6375858207) (lf 6375858207)) (lf 4362477601) (lf 140202699579599) (lf 17249018081)) (node (node (lf 8412490009117514285188) (lf 14631469140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023060679) (lf 131407277777063) (lf 3227973))) (node (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 53331750412361) (lf 69826572574827)) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 136904298930389) (lf 16577781975)) (node (node (lf 53330676293663) (lf 139649252048936) (lf 53330676293663) (lf 53330676293663)) (lf 1597507) (lf 123710025179297) (lf 3416479)) (node (node (lf 1035923583015338118) (lf 15034171488) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 119311039013063) (lf 132506789404873) (lf 3178833)))) (node (node (node (node (lf 172037) (lf 3408225) (lf 172037) (lf 172037)) (node (lf 129204227498147) (lf 136354877866086) (lf 129204227498147) (lf 129204227498147)) (lf 120410282221763) (lf 9150666052578913616040)) (node (node (lf 10403094675) (lf 1785861) (lf 10403094675) (lf 10403094675)) (lf 1387141674136010772) (lf 14698602707) (lf 140203773485287)) (node (node (lf 120407060603027) (lf 14362001425) (lf 120407060603027) (lf 120407060603027)) (lf 12685058205) (lf 122060489179290) (lf 17181802684)) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (lf 112713432342723) (lf 1876069) (lf 3326223))) (node (node (node (lf 40134926082057) (lf 3506539) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 86321931657363) (lf 1105937) (lf 86321931657363) (lf 86321931657363)) (lf 532521) (lf 117112082825364) (lf 1657386792662171728)) (node (node (lf 12684861595) (lf 17046683665) (lf 12684861595) (lf 12684861595)) (lf 140200686117023) (lf 123710025195735) (lf 1153061708850118846)) (node (node (lf 88253503491431971867082756) (lf 139650862661696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 47834058006599) (lf 1062975421309026468) (lf 3211569))) (node (node (node (lf 1286277) (lf 3473785) (lf 1286277) (lf 1286277)) (lf 11879702695) (lf 14027448523) (lf 130307900350637)) (node (node (lf 5838675991) (lf 14362001415) (lf 5838675991) (lf 5838675991)) (lf 1531963) (lf 9076798001593970114710) (lf 2023651)) (node (node (lf 12819112095) (lf 102265856147496) (lf 12819112095) (lf 12819112095)) (lf 106115691323553) (lf 9371954918371161194654) (lf 17248821441)) (node (node (lf 56627600613411) (lf 128657088397396) (lf 56627600613411) (lf 56627600613411)) (lf 7896134315035445444742) (lf 131407143526599) (lf 3211591))) (node (node (node (lf 1433759) (lf 1089553) (lf 1433759) (lf 1433759)) (lf 91880723694654925561987088) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 119307280507017) (lf 17046683655) (lf 119307280507017) (lf 119307280507017)) (lf 11658630518499585654812) (lf 136903762026649) (lf 141303956300009)) (node (node (lf 87045020344130017658339344) (lf 116560312827956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 13624713411) (lf 141302345441489) (lf 3547567)) (node (node (lf 97318121824421) (lf 16107913328) (lf 97318121824421) (lf 97318121824421)) (lf 128107132035269) (lf 128108608430249) (lf 3424597))))) (node (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 128657893703776) (lf 128104984289417) (lf 128104984289417)) (lf 128107132035209) (lf 136904835899561)) (node (node (lf 139273) (lf 12080685108) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 7969714099905612644488) (lf 11275477032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665325) (lf 9150593986187843240136) (lf 140754200477928)) (node (node (lf 123705863938201) (lf 126455917625396) (lf 123705863938201) (lf 123705863938201)) (lf 15235342531) (lf 1153045214162190496) (lf 3178765))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 14161207443) (lf 15301910628) (lf 14161207443) (lf 14161207443)) (lf 103366241173668) (lf 1744981) (lf 140203773452495)) (node (node (lf 837756402579759250) (lf 15033573472) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956079) (lf 1567305453124812828) (lf 2089087)) (node (node (lf 15235080355) (lf 139650460008506) (lf 15235080355) (lf 15235080355)) (lf 125908377182403) (lf 1603340847750348836) (lf 3522847))) (node (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 15906513101) (lf 62129722712109)) (node (node (lf 117110136283283) (lf 11275395112) (lf 117110136283283) (lf 117110136283283)) (lf 991257) (lf 188022327394326) (lf 141303419363561)) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (lf 1144019871287689374) (lf 140202833862863) (lf 17249067233)) (node (node (lf 125905692565667) (lf 125357748158536) (lf 125905692565667) (lf 125905692565667)) (lf 98530627489893313900199942) (lf 196819494158374) (lf 3359035))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 14966972619) (lf 16175177933)) (node (node (lf 87421443301523) (lf 15033491552) (lf 87421443301523) (lf 87421443301523)) (lf 103916399648923) (lf 123709622509769) (lf 1728691)) (node (node (lf 12819095703) (lf 14631108648) (lf 12819095703) (lf 12819095703)) (lf 141300197630113) (lf 53332690051153) (lf 3162371)) (node (node (lf 6912598055) (lf 123159664394326) (lf 6912598055) (lf 6912598055)) (lf 1646665) (lf 9076870068535266164902) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 126459138850916) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 1187977) (lf 12885991488) (lf 1187977) (lf 1187977)) (lf 12550840499) (lf 8855378520966094717072) (lf 140203907735787)) (node (node (lf 972865490711117960) (lf 12483436602) (lf 972865490711117960) (lf 972865490711117960)) (lf 12685107357) (lf 9150593986187708924056) (lf 140754200363224)) (node (node (lf 8265006124671624773776) (lf 139650057355316) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1613893) (lf 15369789603) (lf 3293453))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (lf 1053944578930204834) (lf 1053962173398221003) (lf 131407411962059)) (node (node (lf 1220629) (lf 15704563818) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 1531274456545656852) (lf 8855513644349823500462)) (node (node (lf 1286173) (lf 15436226662) (lf 1286173) (lf 1286173)) (lf 8523341883) (lf 69825498701911) (lf 141304358953183)) (node (node (lf 1351717) (lf 14631305280) (lf 1351717) (lf 1351717)) (lf 125908377247941) (lf 130307766132933) (lf 3195173))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (lf 3288719399) (lf 5436465223) (lf 62129722662957)) (node (node (lf 117110136348821) (lf 12483354682) (lf 117110136348821) (lf 117110136348821)) (lf 3557105689) (lf 118211661586583) (lf 141303419347153)) (node (node (lf 4228112411) (lf 125354526933016) (lf 4228112411) (lf 4228112411)) (lf 1581121) (lf 122610245099679) (lf 141304358969537)) (node (node (lf 125906229469349) (lf 136352864600136) (lf 125906229469349) (lf 125906229469349)) (lf 127007083520195) (lf 128108608643239) (lf 3522881))) (node (node (node (lf 9961593105864873607174) (lf 3359103) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 16040845519) (lf 8855504637150434525356)) (node (node (lf 963853893275631750) (lf 15436144742) (lf 963853893275631750) (lf 963853893275631750)) (lf 102816351084699) (lf 119311441666201) (lf 16712130775)) (node (node (lf 1318945) (lf 128654135607336) (lf 1318945) (lf 1318945)) (lf 9445602264933595480224) (lf 1585320401457250336) (lf 3227907)) (node (node (lf 127005338427555) (lf 131955757547606) (lf 127005338427555) (lf 127005338427555)) (lf 1477224663142154248) (lf 128108608659657) (lf 3195211)))) (node (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 139653278580836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1486230763086635074) (lf 8855486620552901755048)) (node (node (lf 1204243) (lf 14228168788) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 14698586323) (lf 132507192058031)) (node (node (lf 1270046982769180699) (lf 13422960712) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 12953559213) (lf 120410684874907) (lf 207816154234938)) (node (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (lf 55531042086981) (lf 15772442819) (lf 3244303))) (node (node (node (lf 1368199) (lf 3506535) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 46732801155093) (lf 17046683653) (lf 46732801155093) (lf 46732801155093)) (lf 434217) (lf 972894631594852500) (lf 1974385)) (node (node (lf 6241361941) (lf 16107315312) (lf 6241361941) (lf 6241361941)) (lf 106115691405471) (lf 69825364418639) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 128655746220096) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172895966150788) (lf 1062977070778040516) (lf 3195179))) (node (node (node (lf 1286289) (lf 3408249) (lf 1286289) (lf 1286289)) (lf 4228243499) (lf 6375989319) (lf 132507057873069)) (node (node (lf 7822230220957683957892) (lf 13422878792) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120705065) (lf 9076798002144061571222) (lf 9445818464107209818288)) (node (node (lf 86441664369572614550798358) (lf 136349643374616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779502624) (lf 140202699579551) (lf 17249018049)) (node (node (lf 8412526040113556504708) (lf 123159530176596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 127007486173379) (lf 135805324288199) (lf 3293509))) (node (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 62128917192783) (lf 62129856929871)) (node (node (lf 88520954929301) (lf 16107233392) (lf 88520954929301) (lf 88520954929301)) (lf 846779546229620890) (lf 123709622493337) (lf 1144050661371723990)) (node (node (lf 53328528777241) (lf 102266661453876) (lf 53328528777241) (lf 53328528777241)) (lf 4765294659) (lf 141302345490641) (lf 3449251)) (node (node (lf 1384489) (lf 15302606948) (lf 1384489) (lf 1384489)) (lf 128107132035271) (lf 132506789404841) (lf 3342673)))) (node (node (node (node (lf 303109) (lf 3440993) (lf 303109) (lf 303109)) (node (lf 129205167038635) (lf 139653412798566) (lf 129205167038635) (lf 129205167038635)) (lf 129206375243971) (lf 1925227)) (node (node (lf 12013707411) (lf 1785989) (lf 12013707411) (lf 12013707411)) (lf 103915996995749) (lf 14430134467) (lf 131407411994831)) (node (node (lf 120409073885339) (lf 14362484822) (lf 120409073885339) (lf 120409073885339)) (lf 7084401006900703232156) (lf 120410617757850) (lf 2097340)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (lf 117111478853827) (lf 59930162274341) (lf 3391763))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 99516071190675) (lf 1187975) (lf 99516071190675) (lf 99516071190675)) (lf 532505) (lf 118761551593620) (lf 1657386792662171696)) (node (node (lf 10805813397) (lf 17046839422) (lf 10805813397) (lf 10805813397)) (lf 140200551866543) (lf 123710025195727) (lf 1153061708849987774)) (node (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 56630151028807) (lf 1062977070777794724) (lf 3309873))) (node (node (node (lf 1417349) (lf 3506553) (lf 1417349) (lf 1417349)) (lf 12819243183) (lf 14027448519) (lf 15906726093)) (node (node (lf 2080563219) (lf 14362402902) (lf 2080563219) (lf 2080563219)) (lf 11584834534455803985946) (lf 123709622509781) (lf 2023635)) (node (node (lf 14966595743) (lf 105564391079976) (lf 14966595743) (lf 14966595743)) (lf 141300197744817) (lf 9371954918371161129118) (lf 141303956250849)) (node (node (lf 56628003282983) (lf 131955623329876) (lf 56628003282983) (lf 56628003282983)) (lf 8486430125394151096454) (lf 9076870068535266394310) (lf 3227975))) (node (node (node (lf 1695903) (lf 1187973) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 62128917192777) (lf 69826572574799)) (node (node (lf 88520954912905) (lf 17046757502) (lf 88520954912905) (lf 88520954912905)) (lf 106115557187765) (lf 136904298930377) (lf 141303956299993)) (node (node (lf 106113677910173) (lf 117659824472116) (lf 106113677910173) (lf 106113677910173)) (lf 14161584323) (lf 1153045214564909264) (lf 3383707)) (node (node (lf 128104447402149) (lf 16644784248) (lf 128104447402149) (lf 128104447402149)) (lf 128107668906181) (lf 136905372803301) (lf 3473749))))) (node (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 131956428636256) (lf 792726454291169416) (lf 792726454291169416)) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 270353) (lf 12482723845) (lf 270353) (lf 270353)) (lf 132504104607913) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 972865490711134356) (lf 12080021521) (lf 972865490711134356) (lf 972865490711134356)) (lf 103916399665309) (lf 8265118743802991411352) (lf 140754200477912)) (node (node (lf 123708011454617) (lf 128654940913716) (lf 123708011454617) (lf 123708011454617)) (lf 14161633475) (lf 15504023779) (lf 3195149))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (node (lf 837765199746654370) (lf 139654083887216) (lf 837765199746654370) (lf 837765199746654370)) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 12013756563) (lf 15435874309) (lf 12013756563) (lf 12013756563)) (lf 103366241173652) (lf 186923151433796) (lf 140203773452463)) (node (node (lf 981871590655615122) (lf 15301640209) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956063) (lf 1567303803253391388) (lf 8523735135)) (node (node (lf 12013887651) (lf 109964048269376) (lf 12013887651) (lf 12013887651)) (lf 117111747322053) (lf 130307766132963) (lf 3211553))) (node (node (node (lf 237585) (lf 3408241) (lf 237585) (lf 237585)) (lf 15906349229) (lf 15906480325) (lf 59930565189709)) (node (node (lf 99516339658901) (lf 12080021511) (lf 99516339658901) (lf 99516339658901)) (lf 4362510377) (lf 1540282755446259734) (lf 132507192074449)) (node (node (lf 2214846487) (lf 109961363914776) (lf 2214846487) (lf 2214846487)) (lf 9371810785588751483038) (lf 140202833862815) (lf 17249067201)) (node (node (lf 125906229436579) (lf 126457259802696) (lf 125906229436579) (lf 125906229436579)) (lf 98531217785703672605851654) (lf 1612349146650951718) (lf 3391803))) (node (node (node (lf 253969) (lf 3309947) (lf 253969) (lf 253969)) (lf 12819226791) (lf 16040714443) (lf 16175177901)) (node (node (lf 118207768879251) (lf 15301640199) (lf 118207768879251) (lf 118207768879251)) (lf 103916399583387) (lf 136904298930391) (lf 135255098540210)) (node (node (lf 14966579351) (lf 123156577386536) (lf 14966579351) (lf 14966579351)) (lf 869299194305052832) (lf 53332555735073) (lf 3187075)) (node (node (lf 96218610196643) (lf 125358687682646) (lf 96218610196643) (lf 96218610196643)) (lf 1477224663142154308) (lf 9076870067985174806694) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957384) (lf 128658162139236) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 1319057) (lf 13422362629) (lf 1319057) (lf 1319057)) (lf 12148170915) (lf 8855446076609906966672) (lf 132507192090831)) (node (node (lf 1269787) (lf 12885426193) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 122610245066955) (lf 1040491)) (node (node (lf 8265006124671624741008) (lf 105565599039546) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 55531042021443) (lf 15772475619) (lf 3326221))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (lf 3288703013) (lf 1679437) (lf 131407411962027)) (node (node (lf 46731190509587) (lf 16107217008) (lf 46731190509587) (lf 46731190509587)) (lf 319511) (lf 119311307530389) (lf 9372026984762365821102)) (node (node (lf 2214830101) (lf 15704342545) (lf 2214830101) (lf 2214830101)) (lf 8523341871) (lf 53332690001951) (lf 141304358953151)) (node (node (lf 55528088969251) (lf 123158187999296) (lf 55528088969251) (lf 55528088969251)) (lf 7822338331541218279556) (lf 130307766132901) (lf 3227941))) (node (node (node (lf 630813) (lf 3506545) (lf 630813) (lf 630813)) (lf 4228259887) (lf 6376005711) (lf 13429734148749316948012)) (node (node (lf 6641530511650192507012) (lf 12885426183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120606761) (lf 122609976533143) (lf 141303419314385)) (node (node (lf 4228112407) (lf 126454038577176) (lf 4228112407) (lf 4228112407)) (lf 4362592305) (lf 140202699612367) (lf 141304358772929)) (node (node (lf 125906229502117) (lf 139651399532616) (lf 125906229502117) (lf 125906229502117)) (lf 118211393167559) (lf 135805726957799) (lf 3547567))) (node (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 963857191877664902) (lf 15704342535) (lf 963857191877664902) (lf 963857191877664902)) (lf 855787295844221098) (lf 136903762043033) (lf 17114783975)) (node (node (lf 53328528793629) (lf 131952670539816) (lf 53328528793629) (lf 53328528793629)) (lf 1153027620231053472) (lf 1585320401323032608) (lf 3326211)) (node (node (lf 783718705347707014) (lf 136353804124246) (lf 783718705347707014) (lf 783718705347707014)) (lf 1477224663142137864) (lf 128108608659625) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082665643) (lf 128658296356966) (lf 102816082665643) (lf 102816082665643)) (lf 113813212455107) (lf 9150634525732254580904)) (node (node (lf 1234000593027235859) (lf 14362001413) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 837768498751226002) (lf 14295916739) (lf 140203907735759)) (node (node (lf 87421711769747) (lf 14227767313) (lf 87421711769747) (lf 87421711769747)) (lf 12953559197) (lf 122060489244874) (lf 17248919741)) (node (node (lf 1306066984232058915) (lf 14631256122) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 97926090784102505085681668) (lf 15772442787) (lf 3260687))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 6241755205) (lf 1071986469458690218)) (node (node (lf 46732801187861) (lf 17046741118) (lf 46732801187861) (lf 46732801187861)) (lf 434201) (lf 118761551708308) (lf 62129856946257)) (node (node (lf 10805813403) (lf 16643981329) (lf 10805813403) (lf 10805813403)) (lf 140200686117051) (lf 69825364418591) (lf 140203773386943)) (node (node (lf 55528894308389) (lf 131954281152576) (lf 55528894308389) (lf 55528894308389)) (lf 8412670172896167501956) (lf 1062977070778040484) (lf 3309867))) (node (node (node (lf 1417361) (lf 3424633) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 7449862223) (lf 15906726117)) (node (node (lf 7822230220957885309060) (lf 14227767303) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8120705049) (lf 9076770979996205891734) (lf 9445818464106941382832)) (node (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (lf 106115691421857) (lf 9371954918371161194702) (lf 17248952545)) (node (node (lf 8412526040113757855876) (lf 125358553464916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 127008023044291) (lf 135805324288167) (lf 3342661))) (node (node (node (lf 1433735) (lf 1106053) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 53331750395977) (lf 62129856929839)) (node (node (lf 119307280507029) (lf 16643981319) (lf 119307280507029) (lf 119307280507029)) (lf 855786745484361882) (lf 136903762026697) (lf 2039929)) (node (node (lf 53330676293661) (lf 105565196386356) (lf 53330676293661) (lf 53330676293661)) (lf 5033730115) (lf 123710025113761) (lf 3482023)) (node (node (lf 26940786663461) (lf 15436824678) (lf 26940786663461) (lf 26940786663461)) (lf 128107668906183) (lf 136904835915977) (lf 3375445)))) (node (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (node (lf 102816082649251) (lf 131957099724906) (lf 102816082649251) (lf 102816082649251)) (lf 129207314784459) (lf 7449976939)) (node (node (lf 14161191059) (lf 15033171973) (lf 14161191059) (lf 14161191059)) (lf 103915996995733) (lf 14430134419) (lf 131407411994799)) (node (node (lf 120407194820755) (lf 1785873) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 999919527894007962) (lf 17181802684)) (node (node (lf 15235063971) (lf 128655343566906) (lf 15235063971) (lf 15235063971)) (lf 125907571876035) (lf 195720318328900) (lf 3522835))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 13758980293) (lf 1941613)) (node (node (lf 117108257235091) (lf 10200743943) (lf 117108257235091) (lf 117108257235091)) (lf 991297) (lf 1761367) (lf 1657386792661942320)) (node (node (lf 12684894365) (lf 92369177608216) (lf 12684894365) (lf 12684894365)) (lf 140200551866527) (lf 140202833862875) (lf 1148553160883421374)) (node (node (lf 99517145063587) (lf 117661166649416) (lf 99517145063587) (lf 99517145063587)) (lf 56630687899719) (lf 1892455) (lf 3391797))) (node (node (node (lf 1417373) (lf 3539321) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 14966989007) (lf 15906726061)) (node (node (lf 47830836371475) (lf 1785863) (lf 47830836371475) (lf 47830836371475)) (lf 105016045559979) (lf 119311441764553) (lf 2023603)) (node (node (lf 10671579287) (lf 109962437656616) (lf 10671579287) (lf 10671579287)) (lf 141300197744801) (lf 9371954918370892693662) (lf 141303956250817)) (node (node (lf 6912548903) (lf 136353669906516) (lf 6912548903) (lf 6912548903)) (lf 8486466154191170060422) (lf 9076870068535266394278) (lf 3342663))) (node (node (node (lf 1695919) (lf 10201636888) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 101553310987325458780586000) (lf 69826572574767)) (node (node (lf 119307817394325) (lf 10200743953) (lf 119307817394325) (lf 119307817394325)) (lf 106115557187757) (lf 123709622395033) (lf 136905775456473)) (node (node (lf 106113677910169) (lf 14631206964) (lf 106113677910169) (lf 106113677910169)) (lf 15235326147) (lf 1013431976446263456) (lf 3178761)) (node (node (lf 97318121808009) (lf 17047437438) (lf 97318121808009) (lf 97318121808009)) (lf 119310502109321) (lf 132506789388489) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p2156231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14b449e86ef0122023410382110ba61cfc18f82b0975b16744968825175a17ec48a8b8d123213d45d7c2c512012eb60d68091011a08425d5c0db09892ea64988b9595622e825c9c931172a24d4320867117252e9e59683e6972720940d68091011a167c5c989390df2214c3be882d0b862e960ec820697270e342df8b93122a0e4c48c84e109e624744928ba3877e11f45cfc6bb108a292e4378a4a9727024c048808d00e601c445e84eb0c1e082c5c9840a972b24c45cf8b9497431c3c49e4b9f8e1e1d0c49e4b9d8c7e1c625cdc0b509552e560d68b9517332e5c49c4a4f949e20b25cbc091011e0afc15c8911155e24225cac091011a182c1084b9383e600541f14ab1812602443a18ab0972319045c647858f0a014a5c7c1b715552e1e2948b8686db0cdc1b64b8d8726167a5c5c39317132d742cf4b878a2e24823b3cad30b3d1d963b38764970b0efc2604b838db224d2573c49b15cd1fae43187ea97030dec21f83b48ccf1d643334b7f814603aa3ffc3170ffd2df622284430b692dee34a8b7983da177a5bbc6690e312dd639c873d06762a625b9c6950dad2dc6019803709b623725b6c7190cd219ac5b64b6f8b0e16e2333c7190cce19945b6c06516d70c5c38e4b6993e213844f04b678936145a5b2c18702152d8e18982a696c30f442ee4add89c62b725afc39f0b712d7654086f896b70a0c1084b59837e2d5e0f3820c8ff312ac3fc8ad18ee6215437c47e78fce2b442554b5590e22d4e57a86f896a321343f34b4f959a21525a6c3030e392d2e33c8b3a96930c2438e4b478efa200c260480790b2201a5a2c86f10052d0e23e87fb0eea15a25a0caad10452cfe27780cb167b124c25b4b3b877e170259cc4950dcd2cde2c486e6966b195c599c3030e412cc600f801916491e6e14682fd05491dc603687710f352cbe23e856c965b20b443787e09657048c28f4b07960e12b2594c7f910d6206a593c37907b92c9623e83ee964714a42b64b2186121c8258fc12305ed2c76189871c96372b4c5554b19803e00742d14b17875616d257ec66515f92c5633c85c096270efc2e24b118cf2170a587c553161b1a9439c4b0b87a6177256bc73b15ae1cf2584c26701012c1e3fd856f0eeb1dd440e4b058be21c0a581c3b90b811efe43587be95cb0c4c5724b018fc62bfe435882495fb199c0324aa58dda2a9257dcaad10312be6304870295ef0e9c2594af58eea215a579c60f0e112bc614682f095df109c28e4aed86120bc2575c2a30b752ba600f801b09552b9e2a484250a3d2b963a3871c95c719ac0324ae18bf21c1256fc4e10e0d2b7624984d695b7153426d4ad9892a14623e0c77b0f812b5e2aa869901011ffe18a80648ef31de43ff4ad58eaa1c1a569c4ab10522b4642687fc959f1f8c566c86b0ff12b2e0e68208959321bc4364ac78b822b1655688529587215c42c88489583152c26d4abf8fce213442d47c58efa1f1255ec7470e312aee1e98ab28fd31de43f44ab98786130422b85c0956f0f4c2f147dd90a21f7255ac3c309812ace24984df09ad2ac634986d6955f0c4c1b84aad90de20b2555c3930b452aa6374874b154f14043834aa58926138426a4aa38b7216dc22383ae953311ac54c4aa18d4e11ac0404a9f844a18f254ec1e90bf2178a54dc6eb0dcd2a661358080952f1ba43a487389523164c00b4a5d888208ec0324a5394ba28143878a0b1522294a54ac2bf135d2a4e10f82f695230c244c08303151f0acc4d74a8d85c21c72545c4410e312a2637282e50a312a1e10b82f2950b16343734a838d2e1d0c39c4a81904a21ac42a4a7f81c603845334a6b909a20ca533c1e303ca28f651e800294c71bc419f85550e7d297652e8a630446089449288e51142299c4f98427084a29ac00b808102460a5453ec2f102d2146253dc1230a3129e619a82f094bb298c11288e51142297453589f294ef1ddc4144a718726129a52eca630446249447288a114e227cc0908123023a020452e8a4914eb18d4236851694e71bbc2c786e694df16ec2da860503a1296600181b914b129ae25184a1002d298e5318a6b0dc229bc538c51d13e529be5318a6b0dc6299c17a4a6d861a2922535ca63124a239445089f314d6109c53382f505260a5400b4a67861a299a535c63b14920c3417a8a658dca1472531c9251142298c09d8a6714922992534c6370c7a091c220806494c7298c45088e514d20a4c00b89f3124a228408e8a4914bd29a645088e514ba2494177816114d218dc31e844114d6005c4f9811d084a0194040824504ce06aa535c42713e529a60b0892511ca2284135808108ce29944f9811d1491299e49288a113e60c2c20f806494cb2394450863b0b2a165c00b8a63824627ca3c9c7930f0f014c3b5c76b0f0d298633885c28ecb1d940014a5f8b2a109c31d4a5d8b2a165c00b4a5b80062966029876510c61e1252bc86f0f85295637487410e71294e38e87470e8226bc15f8a0894a31ba43a0873a949f1df4526c8530df1292e41685c09493197c32e8064948f10942a78516948b0a3417e82f094870f4c2684a41879228fe210838a947b01b43b488650f2528ee3c9806c94730dfc1bd8634946f07a42f14a35819612e2519ca2d145e0b0c15f81cd12b928c615e8910945f0a94516c2b9057e25da515c023013604e4092806f00c9) (ReplayFast.packedGroup 6 0x32ee389899096e31bb46588ca70e9212fc2a5849b0e7a1ce45b88699010232e60b08518996f198438c4b09806a2c2265ac69919670cf439d4cb18aa62a0a57cc6ed09d62be2657c8e1010132b636886d70cca122a655c49309c212da653c7490dda02440498bdf1956329c39d86d70c16241465682b5121132b6038806f188a0d02653c7490dda329a655c7490e3a0c0c184891105662422654c74317be329e3618704994b1c4c4f54ca391f20202650c16509b5327e37486f113dd327600a8c5c870f146428d83870855326e09d851c993327e438989968f23218c3c84c97877e2d0264ac37b0855324e4fe84f713812d062e08b410b3d3246011814115f9323e011802709752e5e3a38b96959f0e4c1f38acf094d32362968c18991709e43604c3b812602341dc83bf187532260ef85c6990f0d0439f4bab906621344048baa990332044864bc390fa22f45e147fb90b21fea413c859104d32163a08ba099072c042cf4c818e2224f263fc70f126131f63a6870698f718cc28f47e590b21f9263cc68117a931de388890c955f024404782bf057224444848759155d31d631982f698e719e4339892d0b1e24c2638c06f00aa31be0538124957f2afc1f34c6d8de6004c1eb80eb09b531ae33786ba98d30e4c2564c6790fa22f45e186e690af0b1442b4c65962a24b2631c47d02f215ba61fc7430d2630fa630c4c10b82317e535880898bb0a5c3734b058dd62c1262dc9050c1e103a62cc84d1095315e1df8c5588fa0f9a5a7c6f9169e129a629c6f109a1314614886e6989f198404980910ea217f436c4c4d89261342625c587039a17bc2dc4c498de21ce2623c9310f8630da622c091011e2aba568cad11261310e2f785b48f2b1e540364c41958e1be261fc6ef0e71207e410881e987b01bc45e80cb018a03aa61dc409122930e61c6859e95a32b4461bc6410b4130d6047808d09f630ba619c1ad0b411dde40487771066171256fc6ed15bd21b6436886f90de2112618c6b10c6930be065810c985b24c4615c6710b812fe61dc8bf8985303141554c2781962402612cc050dcd308e0db85a098430e342044c1f89de1c1a60ecb551831306e0e6821098330c8c3944c178c7e167a60acc110eea1be2609c4eb0e11304623e8568981f21c4606c8591061302e2c78634981304bc2b5480383c6170a3bec3bf08fa1304401877d103215a2603c05710fa06740e84c058022004c2cc4c03870a0dfc2054c018126023403988bd00b221f41f183b508152a4645e887d0b222a4242bc10b12011dd63ba885697ff2d144294bf580aa21f404f80d497731df440184c297070c241a04ab18126024434686d58ca21b523e6c9310f862e0c3e685a110461df44168be30dd220a42cd80930122023402c887d0e922ac436b892d0cde17041dc83bf122a13dc281840b123224041da837d016a0dfc4848bb90dcd1f3632087cd12692fc613c86bc970724c45c18ba0975b14fc2c14b838e021f0c5c18b9d0b412e0e411877d170618242f8891517e224b25c1c7010b36016402b8bac9053166c02c805717ea20a43808609175920a65f1874117c62fd427b89190f8624c42cd80930122023402c80571706168441188290efa1ddc41687fd09560e3420583b90e3219b455886d7125a2fe633785c097eb2fd448a4bf785ca04925fac9310f862fd448c859b00b2015c5fb866d17262e825fbc4f3124a13ec48087c317ee24f42968bf90b422ff6411877d10062fee06d84c297f324c4049809100e601c431f87cd0e0217c435986d497ef1f0c37487490e0a17c44968bf10efa208c2d0863f17bd2fc61df87490dd2200c41684c10b8214a433787388f9b1d445c147738f8624c405687cd12022fc448c87730a0624545fac39316352fce5ae8aaa8ee724e449887c30ee52fc627d89390ee71be442a8773104a168431f8641126a2fbe5ef8ba097d32d742d047cd8f9a2f8c5f3893917d22fb63a38beb85ae24425f4c7cd0e392f9e3a0871c97cb05e45974be3974224c25f0c7c30b412b063788ac097bf1d0c38c4bdd971a0e4c56947cd81e62f723bdc77b0f992f76498807300b2015443e8713121a248418480d7019e12bc009809b17b710ac28e4bd990da1df441185a097a71acc36b4bb78d0217023e1c931035a1f0c3b9882f15a224e45e98905036e2edc4844bd786120aaa5eac1df0b852f4e048808d040e08440ec860b0bf224d4530892c97a324945e7c47d0d752f3623e86c095a32b443e14bcb8d02170a5e4c7570e312f1e31f8720978b0b0c49c4bc3851e0a4400b46478c8e0e542cf4bc18be21d443824bbf815a0aa25c1c093012218fc3208b82977b17c45584bbb8ea21c623e1c7c3120a06dc48481ad12622ede5dc82a506122eda5dcc28d176f1c4c4864b938e821c623e1c1ad012202345c9892d0f8624e42fc8210975b19b438c4b9589d6138448a839312311f0e5c9892d0f8624c44128bad17622e5449a4bb58126024431f87590db12ec6320859e975b17d42cf864112691f0e5c98bad0f851da64328768975b16744968825035a024404682110bf624545c6891909c62eba3e1cbad125a06b4048808d174a247437c88530efa200c3e186f7035a0244047808d1762036406d89010572084408189090bf6032c2824bb382ee1e4e3c9806c9763247449284c30a52)) (q (ReplayFast.packedGroup 6 0x7b42f34655844a195431b4d1d8caa18d268dc07f08ca346631e887d044d345e23484650715345603a80790ab1338e01b803309ad03be0b380ee98db117c1f14a2b88d20f8247ec163024923e6039806f0abd23d63b9892891e3167c3f848ed88da1ac4474c07b0abd239601280230551156e2cb828f0dcd155e2ad807d0aad238603c80750abd237636286c90c69236624b85950dcd23560b380f091a316442ee48cd851e1b9c0cf82a491930a9c156828f03a501160468044918b0aec15e893e918312542c483a5084e12ec31a887d0a3a196451548bd800a001c14b48bb81b6252a450c01105222282457c061024922a601280230559229601b80350bcd21ee0cd887a9143031444ec2a9054e090c0e9489989ee22562fb87089123109c1c5487d8c6a08ec31e487b846e074243bc49d18d9005e457801690d722644354869912a21a2433c88d10cd2196450886490c722cc4314861916e2182428c8ad10a120fe448883e90432214410481790fe205a405c8a910151fc645287f08fdb22043f647cf91121f3a3e5c89d0f9502e637580b8810321f404047c790fa1f1a3dac87b0f6900c6010803084b30094671423584b208d2022c02100890106010804080870084021403d810a00a401e408190ee0202007c00f0101003600680808017002c040401791ea005a435c8dd002d21a646c801690cf234400b486591ca005a431c8f9002d218647e801690a323c400b483f91aa005a410c8c9002d205e4608016901723b400b47f191d2005a3f6c8c5002d1f3e46680168f97238400b47c7917a005a3dac8bb002d01de03b801680eb01d400b4037806e005a01ac035002d00c6018801680f301e400b40338066005a029c7cb00a5000e3e580028f631f2c3d8406d902e01b23c5c83f0f151dbe41f876e8edb21443b647af90a21eba3c1c8510f051ece43287ec8f5b21943da47ab90ca1eb23d0c8650f411c5643187148f4b218c3d9409790d6025a3cfc86b0f8d065e3e7819682ab1f3c0aa478f8f9e1e3a3cec82110151c5643087148f3321a438a479790ce1c5222cc7f108b1065e3d5819682ab1e940aa40978f3a025a3c7c79f012d01b63cc806c8f171e5c03640538f1e014a3c4c78900a51dbe3c5805280071dbc001476d8eda000a54fc597153d29fe0158a7e94cf00b45334c25814e3092636c00f18d92dd601b8b7499ef162467b4b7b8ce22cea576c28d15d92a862c98b7a953b00dc550417b810e05ea13dc08904f506ee00e81ba878b00bc1e243c7805e0f1a1ccc01f07310e5e00f839688ff022c23f40b98b262a7201ec0190079006e00d80b899d3180c6094ce3846e338a622c75519d108d6048823496ff1d54622448b8126122a593c037164d2ac63a18ab0957700cc5bf44918de62aea1f1c09309210f8601b83e287b700dc1ed43df806e0f7a1eec03707c10ece01b83dc804f009c1d9404580620112247c093091d1236049848c819f008c06740d38046034a068c02301a1035601180d4851702441454189811e06220c7c08f031d010601880408323023c0c840438062010a0c5c08f03152a6601b8a9881d700cc07540ef806603ba076c03301d907c601a81f083df00d40f740f1806603c21d7c027075d035e01180d68513024414441d7804a075a0c6c08f031907ce01a81f2876b009c1da43b1804e0ec21dbc027076d075601281d483a700940e941d1804a0742663c08f198d33960118ce4992b10fc64a4b81804e2e02689c6050e1134460df81c9045108d611a82889a1f00fc0854d0d884a145a685c4810811342621285490a2d341e3b08b4c9a0b10942c7869d0c69340e32b87209a0300fc0864b0b8de62c2a67fc62b0a3933f614a82f0907321ac41c4cfb826e0daa570c6eb15c133e6374873a99ef196431a843f0b6933d60b182f08cab194c32a806499e70874177471f94921c7a3c8c79100d933c611d822899df11c42b6478d80a6205c3c6485996a62122418c3bf10b220c42e04ced8eaa2d3260fc6ed183d1da63b480028fab205c3ea476b84f6014c3b587ba8fa721443e947d190ca1f42675c60f0a061c32674c3030e3d339e307870499b7183c66d4ce5813604e406a4ce383360752670c03f0205337e0d181a105dd337601f85030215336e281870899b31a6c39f4bb997721be2667cccf12f5335e38789da8e171bb430784eb0e15335611282ee99a71b742694cd1851a0bba609c6ed1825333e15c89de909b1bb4384484b839a1e6a412c679104920ce1e584d0904b1be442a885b10d62134412884b1066168435e85c3035a2e92666c54b0e7d2e961378ba49997126c3734cc98dda3302663c157026e062a662c6bd035a09bc1034cc38c0a1c12437c6bb105b21bc4164cc18c1e304a65fc52d09852ee65dc885299630ea42da4a6985ee0bbc09d8a688eff01b43c8877e984b02a46124cad8f721f6643187d89953018402f866c994f125438e8ad9068b145c123813b151601921a1c34500f60d0a5c1c06100c60c72562cac50b892dc615482a502820342551caa3004e16e2245c44509152b5e5b888e115ad2be61898b8295af1bb46588ca70e922b5c3768cb10e922be46538ca90d3209746248543195a182c5b8896519520ce43a486ed05760b0438384ef128932f6305870499531bb46538749196202042aa8ca90e71) (q (ReplayFast.packedGroup 6 0x1c0048e6b10420adc43f80810e8e39a44408ae10042009419c81f306b6081a723c7470de2391a737c05d0012001c0028a551cdd39ce36e87389ce30f0c2e0488981c6130a02ec05d0012001c00288891cdf399c43148e5910a016c4724e438e8e1cf2456c4950f95222619d8009000e0014374874d1c85020601180210205017602e82650d46222202ec05d000e02043508229111322b402d8889066e39b618182ee9cd7016c011802506260aaa733c05b0572399a734c05b056a399e47288849ccb145c3e548898e2622225bac74716e9398e33e85350e5139862198435094d397e27684d491530b8c113405b8012001c002805b1152218a72ec53f0e7938e63ad871c91530afc15c8867110a38e44544e5b8e8e219a0a8c78702a228ea72cc62b05e5395e12b82330f25395611186369c87390c39e4e5382ea15ba728c5451505393e0b281029c7f1d8438348b79c7e22da726c7e507dd392e106821104b60a22708c27903be38442e14e49973a167a723c73b0aaa154c19c80809c8b160c380857e9c8715443e54e418bee0f6a02dc05b0eaa38e438e405b80b622dc0048007000a390444688209c830a3471fc71111112236159888c95531a7468c48bd88ca147202dc7410e3a002400380051c72223402d828d0566208202dce390dbe016c0048007000a2aa445e88169c7b05841a04e3b851a1f3a71cc007000a38de1898303052d22f645e88a906260af44464b3d832206242b9815b0e792aa63a08707004600840028aa9167a13bc46a8e35820638ce0ae818c967b295439e826b068205940ad810289bb137459e4e318372168232dc65b0cb20192717c0cb054d1dde3bb84c4965b2cb41f64a3d87820f0c51e4e2d86320c6c0324e2b991e1c74714c71906160c3422380649c4f047428e4e2586f20f82244c4890b09388e178823905ed094e0ab857e832b094c0ca82149c432bc417a826319e1387e0e685b69c3b19cc2cf8e1b97e2386657f88469c2f05740c44e1594a62662709c925001a002c4324a59836629626b5c58f1ad5384641686bc9c1f1d3460f4e0d82be03aa705c5910b262142704c607007e103268cc6e31a31381e1d38ddc9c0b003400780329c07135c2348b269b3f022c0428d9e9c031d5c38e4dff848e0c726fec3f106f20ec261bc38108c60f6a3f9c1b7186d11fe3f9847e9bf7316435d4089811602226fcc08f0126160a571c66915c537de04780930b0937d6017802b098937ce29d85808feb11fc02987f49be30e543258ca69b5f161c6d74def859e0b1c4dc4d879b0e365a6f6c64d0d79076e0ed85c29bd70dec6f4c43f0761378e28c8db10975361e38889731b0e378c3aa8d849bcf1e0c3c44de588fa0efc2608dcd9b9a0f9a6f1c71112e60b3c5144de188f610e435d4ddf8e26288a6eec49309be12ca6edc495096d376624a8d9c9baf10ec35d4dd580ca374e21f851c9ba316dc2dd8603075d373e24984951a69022604486be9a5f022c6974dcd968a1f826e5c4c710122d446a74dc989de213244ac6eb1129371e23e86790d75225628188949b8b11f435f4a4389d6290a6e1c6eb113137061dc838a9b7f23f428e4dbd89ee36723d4c7a90a2d36ee43d863a9b73148c6dbc0b7095136d623e8c11026615b223cc4790c861aea6d9c5970dcd1ea60b1851c82f705ec3c587a89b6304e404d80ce9a9f00bc0148d4f11a536be2f68b0a9b5b20f451d4dab8cae16ea6d4c1f90b8d369e484800b001e00344104da5892612e26d1c00d0fd9368600688628f4f1e9c51d817b08e711cc2b64d9f87de244a6cec3ab0965366e1d284b29b3302c414d4d879b0e365e388898c99371c6438e849519360d126cac6eb0bcd364e1ca87929b23262433c89849b1f0e4c1f54d8d8e22282a6c5c5890b6d36260d082269b0f1c443898a2312e624f445b8d451b0b0b1c4dd4d7b8a0635ea6c1c393095512b63c88a3b0f0a20f41ca84ac9b030e4c2d24d4d89d635326bfc679136535f64da8673136d35ee30187029af3165c10d86369aef003c00580349aeb162432d85ba9ae700ec1f74d718c9611ec35d4d6d8cae31fa653c1b70b49326e18b87ff1516111c28e8d6d09750d1638e8719068a1462647c71d0e32091c24a8c8f194e326c32b866900ca04ec0a0851d097635be2328c9499371c7438c8247092a323c6538c9b02820194545851d1adb026c47e4c9b848e125464784b7097613dc22383b100ca0dec64d4d6b8d16177241ec5230a421e1a23bc52108ed193e3278053107935a623e86730d75359e27086ed0e05359649588eb0f25358e57a86f913f911de23b85689ac316e42da824503a1357e13c86be9abb287c23e89c89ab7195c38c4d59877e31826abc46b07b535562c385eb0dd617726a9c5870b6935363758d4c9aa313ec3834d4f88fa0fb26a6c5f70e0532be04580870ad924864908cae9a970e6400187d69a931ba439e4d478e2227fa6a2c7190e3a0c5c5244d4395160e2c22387189a8305ec3b787a89a7f14841ca84a69a7b34ec16a82cb12b134ee4ae82cf12ed34e616182b912b134de38889969a6b27fc4f9852d13c534ce10c86389a63117c234840e94d308945344d2f88f611d43c94d2d8986036c4a84d2b819a0c441534d29858a0b0c49f4d2782c6049a692c15d0315348e1d685ba9a43099413481aa9a3f) (ReplayFast.packedGroup 6 0x1e5a2bac54b12411586049808f1759137600286e5006e00c43e38bc90c7e13743f8857518d62b7427b88630ac2005c37c885515fe30e425d840b19221b3438e4561800a13743f8803718d615d456e84f710c62f2431f80311baa1be442a8aff1872102c222856095bb001401a80370dbe1b8c63585e3101615d441f8add0e3a38ec4318e9109f613cc3a887550e8221ac40b8865002e219c43083bf08fa05e42968b1515f615b271dc0050dca2f2426e8e65097600d463587f10c7e00c437c885515fe16840d68e3b019a2084611820d0fd938ee0028035006e1b7c3718c6b0bc6202c2ba8add0e3a13743f886f910b6316441f8bc90c7e1f1c57e8a49002e214474f86710ae2396c35d4add800a1b945e484dd1cca12ec41f8035006e1b7c3718c6b0bc6202c2ba80330f8e38ec0a0829f002e2924067885115ba13ec43588631bf7293c5bd4c6b8aea13745e486e518d613dc27d87011cca3a4c38e4c6b800a15d426e8bc90dca1f1c635871d1bf60ff425d8c910282292474b4dfb98d61c742ba84dd179218fc37287c71c7637ec43284f51cca3a4e25d81411d29399622383b09c771b943328c91076212ea6fdc005107e218c36f86e3006a00dc00b861108fa179c37c866f1b7b37ec42d4c6b800a218c2ba84dd0fe22f2431f86df0dc600d401980370d921be400b885b1d3e31642b888651b7a21ac559883f0c2211f463585e69b7b00142ba886309ba1fc45e486c91d3e15c436f86e3097e23843988747114a219c30884f91d2515d600284dd0fe22f2437287c7096e12cc1c68447076215d457e8a49002e3a5c428871d1b7a218c5ae8bb09b7b001403a803300621d543a08753031a218408587111c76033a2bac00517921b94259844709ba0ec41c684b70fe218fc01b80310192050440b871d0ac2103c2cf8a7710b61be443187550c1e219c16987ec8ac3001426e87f1179201e4366848f0ea615d474f886289bb00145e486e500f2195c334842b09ba15847324be58ce2356226ec0050dca13744318dbd107e3a444358bc90cae214433080170f8e2b8c33586df0dc600d401b8077006213cc432847d17ca12ec1c685ad0bc6202c68ac3bf174e30aa5f2c6e3096203340a0871d0eaa1c04144820f1ac1137600280791792195c334842b0f8e2b8c36f86e5006600dc750856109ba2acc1d584f10976345409c851c8ac3001403c8bc90cae19a421587c715c61b7c372807519c612dc09c81410a3a1c7468a87450ac11376002883f1792198400b865710a218fc36f86e50dc600d401b86f910b631645358be5097616b42f1880b16f619c443586bb09ba396e23e886497cb00145e486690cc2005c37c885d103e3a8437b80790cae10ac3e38ae30dca01d409c80c90282147438e857110ca142c2ae8be51cb53a860028bc90cd201e432b842b0dca399274fc0050dca2f2431f80790f8e1f2c28c8517088210ac524813909762d7461c4e9d888210aa74dc4f9019d3756002859b0d6a2f24372803500ee00c43e3871d048e3a5c0128d45149220840ea88671c6e05046ea84bb059e0ff410587ec9d2f091c372866d19520e9c25984bb09f23a5614f80ce9d23001436f86e51d292f265e487ca915308e44544e37847e0a226eac6e51d3612da5e4c0050e321c8471b886700ea3a445e487530ae2218c74d8dda9793001403a87211d221c6471b886717921b943e38e970e82218c74d84bb1baa0a5c716831b087e36fa6eac0050dca0c2c172830d1ba93a6e14f8e998596208274bc0050dbe1b9403a80790ec6157c74ac4e119c52f2600286df00ea00cc01b80790f8e199c5e488670e321c845ef875110c61f2c748855f15ba3a4e16b88169d231b9428c8a891d1f04ec0924be5800a1b7c3728033006e136c56e8ab30a52205c5f2883e9d1b08dc1134e87963a1d1c430831318671c8429b8025800a3a1c32b8c3310c61f1c524831b0c7e1c74012886705ae0a9c0638816804b1d1c0124e8b8b1e1bbc2f34e87800a30cc43187c714920c6c14687cf0e3a3a1c38888609d0f1d1c15f8866986700143e38a4906362f9c00287c714920c6c32b863f00ea01dc4308025069230cc153813915da3a1a619c861051a3a1a012c31b10c230cc01288629d130a341a54c338df2215457f8e870fe230cc3cd4e81800a3a02743c7110f9d14de3878850864f14dc19387289d0b14b42b44e838e8a1c6252cc395071e2962740c75b1a89296e0da81af14b52b4e05a8ad29cff163c34f8e549cfb1a6c39d4b8f8e861cea456c8ad0dcd2b4e1c98ad3171d39ee31f85a09cf3153426a4e778766136a677ccef081139d6279874b0e0d39be3a1873c9cd71d543824e698d42153c39f4e678e7e1b1439e4e47905a1afa6d5c50f085123962c48daa800b00144724da58876129a684c2791b8933e619e82ee97ff02c43c748b789361462459c4e31b4922362678408910b379c01e488184460cf417b45358a6a0eec260487f8ede203c292443582b203c202dc5f90e110016002888c804714ac2394005800a0c0c01188b3004b1d5438e4023800a016c01180250572221417e82aa872307bc2f3437788c6179a1adc391086a0f9a040cbff0989017624a84ba804329fc261400989363422002c005116d001e1bb8414800b01743a38e67116633e4737800500ba391c46a8e671166)))) (q (q (ReplayFast.packedGroup 6 0x318449e86d90a5a1d744924c47812602446324bd3905224d4049809117a6311c632c6510da5311e4148935012602443118c3b8ea21b625e9cba9105224d4049809100e201cc3a88ad717a52ea641489350b1e17c45d44c0198020e142054b238c5a145a414c82912121ad42cd86db00e201bc02b805916fe2c8c38c871d0cda188c1848c3b127a0d0439d4c3b90522424591871d172b0c2463b4b23964624745ca892d0b362264049808d00b21c043a98741124a24f4639852d1d7e21c46068b1516760ee448a84f71dd6102a5cac6b50b36015c02c8c8496471ad42cd889900ae016427584e109ce245448c8925164624b42c789310cda190476f8c73172624f2591c89909d62454273892508fa138448c84ef120220a44848b951056207c61d8eef1dbe19bc33c8b1d127a2444624817916452e5644c8b95105224242cf8c3b8c7e1c64390874106123202414c59b113202440468057053220a4623858f0b2e30ec0ea8b950b3e168c31f81b7120a1c6438082109877247449688290532166c02c85951876245476c83bf18ca015c02a87190e421d4c3a08755124a24f418e8c73162a14b46078ee898cb0a6444c86e100e201bc039863f0c52167c1c9891909f612ec6d88d769877166c44c84f71802183c3808905173a308a414c59b1132016461d8c5b1232319448a84eb0a06247448080b51052163c2ca8c010c1e0b344824c6580b222642cd8c3b18b6246441587e90d6a015c1c98c65120213bc280891d124a11f41f383bf125a32162c78be30cda2e4a632c0591132166c61d8c5b12320e4c41587791735316e37084f71db212ea61dc82b0fd21de44118aad0532166c44c805700aa23d42c78597125a075461d891518b6138427d84f3123a240449283bf08fa17141f681d9007635144824c5b80aa0a6461d8915015a360c48c4c3b8a0613dc06b48998dc21b6c02c8c3b123212cc1bf8ee30762226402c86e118762464259837f1dc60ec44948c65126a12dc1c68ed501260234038806f00e624b464285970f8e03146d38741127a2e1c75f8871104e30342d18b15036e316a642ced5190a24c262dc3b918b531963a88ed498773b5461d8751126930ee77189291daa30ec63289151de6249476f8c731dd93bce76a8ee3125230ec63289150726167c4118ac90126023c2bf874b0a523bc675f893c9ddf3bbc3a989249ddf3b7c33c8eec98cb01642528ee31dd63b546328eed8e8224f2632cb8718ca29ac4398ebe9dd70dfc1da4c658126023420884090b960ee46324ebf98e61c3c49887111dd224325c3c6e10db601c4037807300b214a475f891d09a213545c38385124210ac28c859701421f1a61dcee31252129476a86e100e201bc03980590c8224c43aa87410b1e165c2ca8911127a24b43e383b518e630ec58a8a6b10e61c444868ee90a5229ec4904ee98b2e16543e386e30dc201c403780730e520c7c490812318ea147261dc6e10db60ee461d891d09ae039c773c2bd12012e1e3708b869dcb048c28e4ee39daa1d0449e8c7f8b1231fa770c27908fa1afc4248c0d17a93b7e23e83931dbb1aec76dce190b3d3b661bf83b086db0244047836c9dab1b6c383454389e613f42a18919122a0efc76a4ed795ae247462787cd12513b561c984c10b3e2bfc4024df986fe39922b0c5611241150e48e85431bf13b4e1a482ee9da3146449040a5814a03c2767c08f011a01bc7614ecd8bde3b2e1618904865f0cbc33f87288a6b2d1429a4ec79d8e036442b4ec985ce1c8242bc08f011a215a2f2c6db0bc93b1e37c8853168a3afc2614ec5897e023c046806f058a2404761c10b021a02640784ec1968a2e1275fc52d124a023c29480930afd3af628b89209d77032c25b4eb9881e38942084eb7862e2922668c30919a139f63778e7c9bd328e46f44c79934a31e44cf4eb580260342759c2250c753ab615482a502823ab2758c28d054a0c1e182830700c93abe147858d05520a942db85b90282111c756c24700c93aae36d86369d53088c177826b0c6d3a9e1808ea5823a050a750c4931d413a8e251854d023e1462750c4e109653a7e1468e2e9d2f04dc0934e958e3a1c641868adc9d27292418d871c9d2317d473ac1eb0bbd396e19d873c8b4b1d1c35383390e75007e00f801d0b4938ee06280cd024d22f624a88bd15b12ca605b8e2b165212a2716c901001a003c005881688f711ec2908e849c5705dc291856a9c5305040674e058ce2261a6d5c959057625da5e8c1d90c0a24a42fc892d0c1e245430589350dfe2f44305805700b2181433685f90dfe01c40398a5503e600540d18597034218f46d586e69bab1b843148d778a3a24825e8c63f0cde170c4178c0d15fe21242cf8393123239d45e84d458122023410345618e8a158268ec2770f25338e1ba84c0800b00147154c9b800a38a2635c0051c5930e60028e0495c70014571465b800a196a38fc0050e3d0d160028344979300146bb4bad800a326a5b8c0051a891956002865494d300145344077800a01da470c00511c12db60028d1c80eb001403a4033800a00ca03cc00500f100d6002803495fb00146714037800a00da452c00511492bee0028b7095bb001457e4a6f800a2db23ffc0050ffd199e002866694bb001452e4a6d800a29ba032c00500c929260028a488f2f001453646cd80da) (ReplayFast.packedGroup 6 0x24545c6863f0e323a0c3ab8c5a835f1acc494862312721b4c48c807100de01cc37c885515fe06bc48a8b8d0c7e1c841aa84e98572369a1adcbdf12790d56311893906262f120d7c62312721b4c35981af02a201647758093011a10242678856835f054437086db09a213541c281af0dc201c4037807300b21f1c2cb8ad6835f1b84038806f00e62ea20a9c52902a21acc4948623127216fc36989190dc21b6c03986f910aa2bfc0a9891515562e3431f871904ae13440d784e90eb62fac4804257870a0eca0d7c1510b7e1b4c35989290c4601cc3e1850d0b2e165447a87c682a71acc494862312721b4c48c86f910b629ac42a8aff012202341f286b7035a054c2cf838f06b60d5412b81af120a1b5410343558cde1b4c48c85290db601c40378073170e300449e87390e7e1d1c3a189350ce224c42cb834111321f1a12bc85b14d60f941ad84570a52054425f86b312521b8445c808300e201bc43c807309da13943e18901124a165c2ca87c7012a1da43b687db078a171412b879506aa248422ac6290a2d0d6e2948151097e1acc49486e10db622e443c85c10b860ee422a83c5032613443ed87c30ed2165c2ca80950f8d054e31189390df2216c535852902a21b8436d81530b820ee426884ed175d054e35986b71252167431189390da6246437c8855159a369422b863f0c4624e437c885f0ef6217440f885b14d614a40a884bf0dc21b6c45c808302a617141dc84d109da13941ad8901124a204c1aa8a3b0d0e14e235bc3e50d6624a431189390da6246437c885d103e216c535852902a212fc37086db15022fa41ca838f0d6e17142e183b908aa0f14268835b0fb51ade3598623127224a45f4863f0da62464540838f072a0f9437c885f0ef6217440f885b14d614a40a884bf0dc21b6c45c808302a617041dc8455078a13443ee84ed09ca2404492835503ca1e521aac7190c4624e42998bed1279054e12b86b702a6052c1aa893d170e14cc272892486ab18fc39082f90e322f7c3a3893512221ae41aa46b788ae12fc45c808314761e2c40a835b170e14e21adc63f0e32188c49c84ed09ca2404492835b126a1d645f5435b8da624643598929010621e435b864d107a394c3c341518d6624a431189390da6246445c808310f2247437c885510b6214c57f8acd16a229ac5a28ab90ee624545558b8d07260efc5c28233094e12ac2e085c5098a0d6c09a825702a11dce03985bf12121acc494862312721b4c48e86f910a62d1442a8aff00b23bac3708093011a01c403784090ee603642618529152224d456885970b2a2f4a548c6b31252188c49c86f910aa2bfc5488ab38e3218fc3288be095231d0c3ab893d0a5a2492484c38507c11dce31189390df2215457f862312721acc494808f011a2abc16282bf057224d4480891112122b440818b970626165c2ca80bd186624f236ac5bf00e206940f946d38c4624e4370807100de01cc3b9837f0da612dc54885970f8e02fc06286d512012a4649886d300b21acc3b98ed9071a24a4049808d16462474548840f07720f4c4968ab3126a19c43208b4095671acc4948623127201643b98ed90da6024c046840f07a624b41dc838d156620bc57f859f176a2f1615f89109567024c0488bb70b8224f433787430dad2a46591891d0dc21acc36984b700b21dcc76c837f0c4624e436d83f11566026454887c7033e06945e2860d120a0b3c16c8c2712112f1635986230122023410386129647188c49c8ec50da71acc3b9838d0c4624e449486d30f862a0637c8a810b451b4e311893900b21acc3b98ed909be2474278892507fa0e3449486e101260244038806f00e61be442a885315fe2b242cf863f178a24f42af852d1d7e24d44908b230da52f1635989290c4624e43b9838d0df2215457f859f0c7e1c6402c8ed909f22fb448047738d661b8425d892909661dcc2cb85950f8e02fc4808623127201cc038806f018a1b561688da68d67016403985890b1610ac370807100de3af42c489310b0e24b431189390daa247435985a717de24d45e28dfb120a181c48a46b38b0e1b5448e85290c4624e449685891262020c43c86b3126a19c4632c6f910b6214c6308a6b168a00861e083c30042170a36ac5290daa21c42c3858900e201bc0398c730d663192639c5290daa21c4038806f00e6169c5f78c65926a3afc2ba893c98b73bc449a46d98e8e15d462446b38126024403880730cc21b4c36c87430d652fbe2c48bef1261311e0ed8764978b188c5e24c3b82460bd2600c38d012602342c58385125210241c9891497a71f1c5d4c0a11da12b5e2158ebc91eb1b8436d84ed01ce39da44cc9210dc229ea414c1f3040d1f3605f850a8dab188c5a989388d1b14a475e46238d1a24f431189290db61d0438c85a70e091a363118c7f1251188e44c807100de01cc02c859b105224d43118c5b11ea165c2ca87c7018a369c36a868d0c160ad448246d580e601c4037862300b222642cd8c5b11ea165c2ca87c701363752346c093012230ea311cba9105224d42cd88990126023402c8eeb0c46245427586091801188e41489351132188c3e6891d126220a449a8ad71741188e41489350c462264380809301221b5441489350c46226438086c30e31188e5d4892d105224d444c809301222f4c48e87cd077e311c337868d0c46)) (q (ReplayFast.packedGroup 6 0x1c402b86570c6e340c2dd819b0606089a5fac0a5125219bc0a8805700aa244413c89050bde24b433c8671127a24c437886570c6e340c2dd8c2703360c741718bd286db1d1c181836c97a730043734bc7814a24a43028091011a306a5ccc93900e601c403780a51252312c2744b8b852a14e2558c1cd054928c637786e6923307bc3bdc1a30dcd12be2f586eb0e110d4e3bd8708853f1ba43a68d50814b0d4c49e8b990e820d4c49e8b990dd202945588ed70e0d02965cc8353127a0a7c37481510dce24d448c80a5095e1c1a052c353127a2e6414f86e902a21b9c5188901011e02340378707020613bc0524919853e0d4c49e8b990dd22f1c5188901012624940418879186a1c1c57289190a06244448a839308fa2e2c15481ad1b0220ac57f87790fd2211c25383ef19162f342908523007a09dc6f34b8b812624945cc8a3112020d4c49e86e90e0e140c48a847d186a24641c98ae512221c6438e8bc7015a0a8c2558b8b0ffa241462c8c8a978f18fc38c8b9906a63bb214fcbd317ea0a7c5e38353127a2e643748c7718ff1d043834c7797a62fd40568a3112022e6461a89190a062f7448a4bf5946224045cc8bd30522023c046806f0206043427780f097a70d4c49e8b990b3601c4037805700e6369c3a08719056a24145e98b8a895f12bc5fa4c738336074a5ccc353127a2e643a38773122131c637c885515fe0c2473d872096072c0c204477f8efe00f262dc4f9096d30f605682ac9583126c5604c33959a129a616c90912412fb627c80cb1a012f46038806f00e613a2518cbed146224e25c5c6e901220234382870717a2081a518c353127a1d0438e8a3100e201bc03983131715309e0a8807100ae01cc02c87210c6e18d41848227002a156c24d84288d1b13041c183810d19300624f849d0f8d2ff63a3834097df1d043824bed86a624f416b8b9712212fae0c985a097c317dc3a0870296830ae449c4353968224e4039807100de0d4c2744bd3833a07525e2c3130e412ef63208bb5835a2fa21a9c35312220c4c3928091011e0d9c5da82a5035a2f1c5a08be912712ed6038806f1d111f563ea87bc975f14b45fd4ba995fe167a5c5c2b71b4d2e1e00980ce968f303c3944b4186a624443aa8091011e0dc4591c30318ed2be61ca8b4e88e714c42394ad783ae06aa568c49b12412ace0cc81d286a70d4c557c2bb12092a46326878495030c2453dc6510e41242625184a10f8d23d6108820f0332075244cc3810765215e24f86e686a71dcc1a989350e1e24c440ac7511027194438c43538646024c4928091011a0d4c40982bf12721bb4375891d125a14b43948871181a2cec588891503b2183c10748138cf224b4375877286a70d4c3b9c2bf12710d4e35a8093124a1c942cd81510122023c046807100ae01cc409891906a60af448084ef021a1dcc3848af30bf2245449686b10cf23b7c31f8641126218dc39082a30612362410343539dce166c40989190126249448e852d03ea0c8c041887901e63b3c281891508fa0e4c40a87f7103221143f084a70ada0fbc1a9803d0c9a20a641e8780902b024c492852d02a22b245a28729170a1304337892d077217e42ee48138fb6204c15e890109f63b3a409c091011a01c402b80591d42124c2708cab076200541bc84d7187a1c240ea85f910511f6e27b8af28f870a34373478b8de224723bdc6ed1d9d1dce047808d00aa1b56086810b01320352369c2731a391ae61df8b470fc11ade1a481a105ed1ace25086e68c47128c53d454382a21464373828d18e114e614987c6889f113c22b86ba835f0b2c6d3409381261d4c0d7893886ab109c28b40939bee1c64049893906aa24f4162890109fe13d448a89190df218fc42a8aff171a35b449440938e3218fc049808f0b0614a46fb84e709e613f4280891d122a240429c871d0c4624b45c2880914d61acc2a189288d670efc6278657185a24d2311c6e90c461acc2ba89288d672ef4038806f00ae01642cd866d15f239f2311c919122a18fc038806f00e6369c05a857517ba24a22bac5eb0e0914e66fb84f31232139c48e8501120213f448a87190c7e024c04785830a5214e4494856187262ff42cf4539927a245448e8c4f0cae24d449886730a72356449686eb0e0914e62f58d5912590d56038806f00e615820d7c75b178905461aa862312721b4c48c86b3125206bc48a8151125a163c498864117150d4e1a98bcc835f06bc0a8892d00b21acc3698eeb0126023420885cb081106be0d78355926a188c5578938835f0544496858f0d6624a43e189310c4624e40a9c64117d10546311893902a624f41aa863f0e321d1c48886b7035e188c49c86b312521be442a8aff02a624f41aa863f17be24d456885970b2a1f1c0a885bf00e201bc039857511e90d5635989290c4624e43698919035e1be442a8aff02a22e3448a84ed12022fac0a9893d0c462e5c49c41538d6624a43118939035e1be44298ac910aa2bfc0a98ebf126a0d54488875915650d5631189390da624640d786f910a62b240a98ebf06aa249442e881f02a238ac29c891509da1ade16b89008a730d5449286b31252188c49c86d3123206bc37c885d103e215457f8153010621e45558b8d08ee1f0c119861d0c9d0d5635989290c4624e43698919035e1be44298ac910aa2bfc0a9815109ca) (q (ReplayFast.packedGroup 6 0x219a039cb6100e300ec005800f001a2292037c03b1611015e0068bc8807701cc038806f00ae369c2a180a5125200ec48a808d1272180c2818352811b01cc038806f00ae13a202cc52b0981015e02b89391d9600ec48a80a51252024404681cd0c0e084202bc90d178e2aba02ac011038e2bea01dc03b0cc20d6c01d866100aa2e54390405580e201bc0398da7014a24a401d8c4f168100ee0528929007601641d281af06da023c1f2809302a2015c02a87210e321d8c1be86eb0bd616dc0fc86e718ce067418e82950f8d07e624981f886fb01640d7893d0126249449a847d00760e34496867906fa124c29c891c86fb24d40d7893d125a19e403983e500762c9c049808f014a24a41b680590e321d8c39083a5124a11f41c68539123a13841be8caa8a730efc1f38a4b0fc10df60a8805700aa1bb426b86e718ce026429c831c853f0a4c3734059807601641f283af06f60df40098093035e0db40a8807100de01cc4908721053e1b9c34686ed11f2145a346c1af06da024c0478c26853f01bc02a8bf714c906be1b681af172624e20d7c1af0126249449a836d053e24c43d3892d0d1a11f401d838d07ca05440388059075e1be400a837d06f6216c31d8b5111520f9c37383bf0f151a361b68720835f0db414f89310f4e24b449a8093124a11f401d838d014a24a40a883a5035e1a3448e8819877e2afc37c41af80e6023c488807100de2f0c0d747a780760f940a8807100ae01cc02c869b147218d431b83af085212543d38a72853f0db4390893506da2e4c49c80a51252023c488815100e201bc039829f125a0b5448285ef1c3e13a23b9c17317650a7e0498925014a24a4047891108fa00ec1c6815100ae01543388d15123a1bc437c885b18b229ac6af85c303b21dcc1d2868d17860a7a3b9c90500760f94048808d00b20ebc1be8bf5040d0db604789110ee620643a0836c90330294494803b0b5a0db43748704853f2e2c18e408f853e0db404747a7834e1f1c14a8226811f023c36cc7550e310db66408be2853f023c01d81510dd20a7c009801506fa1b9c572836d052d0a7e047803b00b20f941d786e9014a24a43a68cc3120a0a7c600468d8de2124c373408f92722e5c49e808f127a2c8c390408f8126249431f8661190224d4498847d0df219cc6de403b8076029449481510b6a18fc3308c81126a24c404789390d1a24b436c8c4b0df2241442d8c5918691b660478bd112711a360a880a5125200ec2da8661126a023c49c8093124a11f464089310c7e19c40a4c8590d75023e0a880a5125200ec2da8c811262023c48e8ba10dda2fba047c03b014a24a40a8808f125a16d4640893102921bac5f78ba08a870adc48044398e82330a0a4c093124a05440528929007616d4330893508fa3204498808f125a12fc1f281491742054405289290b721bbc0fc84bb0dce0a840ce8b991ac107e60a880730932125c1ed87c70332178a0a4c0930cc224d449c863f097e0544038806f00e6141437c8ec710b6214c49e8c59168a1bbc35d866f0bba0ee434683da811f00ec0528929012624940a885b50c7e198464089351262020e23e867110de2dea01dc0a51252054436c891d149a24e42fe86050bd624d4482892d077e020c49e86e90076023c2dd81c703f20524260427185421b9a0a4c0a51252020c49e86e900e201bc02b807310122d145358b7b029224c4113828d185a2cda0fcc07100de01cc29489211212150a047c093124a24d423e863f190224c45bd8b7f181a24444248c8a8077293449c86d9123a029449485fd126a181448285eb125a020c49e83bf02a201c4039803b0b76320449886ad0ce229542948c608077029449485fd126a181448285eb125a0efc0a885af10f600ec5568b7b126218dc3378c888077024c49280a5125217ac49683bf0bfa24d43028905010624f4374807300e201bc60385af00ae0744008887b08fa0544047808d00aa1f841f6803b1202052441a879d098a036449086e7092a03540814149812624941df847d0fc20fb4422815116f624c431b866f1b521afa041c3bf0126249423e88b9010621e429686791496206442287e11b6a15b435f86bb07da0f9c138827904ea10e401d81f90f0e171c3d38a6b029221cc3944a4d814a24a47668a4c986b024c492847d191635a44888ae51279293636c891d014a24a40a8892d186a24d463b8a4d155a2dec49885bb1903029432b892898ef30d405289290dee0f9430c81cd17a130d605289290c023b2a5e9cec110a51b6605289290db224d42fe86011d9624e25a9c011019d1986052866112511b66052892900e201bc03986d9127218144828b5310922f4c15a8da697a72414049892508fa2f4c600c2c112012f4e37680a512520544047808d09de04345bf8911191618fc2dd81c705422f4a5a9c6d91272029449485eb125a18144828c0d03be0aec16089111202383c588893c921b2dfc48846d996a6024c37b86b50db218fc4868c01184f1d8c38c4c018db218fc052892902a201c403780730de21c842dd8bf51802071c2744bf582a201c403780730dce0a74274490d8db218fc35a80a5125201c40398abd17ea340c613831306061ac448685ef1b0d2fd655e8be28db32124049892508fa01c403780730d761b043378bf5184e24c433986d91279309e052892902a2) (ReplayFast.packedGroup 6 0x75a78ec1f103553c6e1b686a908dd3c6678b85b10b1a3bfc1498015075e3bec21f836d0a361aa417585d303553c5e2d8858d052601fc00a849b0dce145c28c86f308320bac1d781ab0c0e07c278ac9ef0a5a2822789c96f144a0b3c4c44f119de622f2787ca211e1b1c3c5144ef59dfe3bd429e8f0b8e421c6418187629e1314b45004f079de61472782c6f50dcd3c0e66b89e09e03279c4f68bb113d53bfe2a78ef59dea3bf6779851a9673005430880270dde164c59c4efb8b6216341498015075e10fc221851b08de0bac1ef85d903553be642a86f9056e255277bca2d13152c363778b0c9deb10646d04ef385c21c82778c30d00c93bbe1468db09ddb1bcc26b4ee980ca107c5b64a5b860e296a773c26706910d560af80a101e10cae250835486530ca41958a3a9dc7073415642578dc2161c26b84d508d2095a748c00d1d212f5e1468bd69db3125445e8c950a39385e70b82aa9daf125438e87190cae2b8c09d8141117a147464a84ba9dab0e6c205843d07153b46032830f19a524e60df89389d9f1b8c15441ef8b0e17742f385ef03dd3b362c385ef03822a8a6d4cda909c63aea765c1c9055922160bb817911093b1e3c0803c9167032c4594ec58bce17842c3861a9d83161c2f785de9d7f2e042054eb78aaa3ada75ec7431ba93ade2a980569b47161c6d14e1b8fe6190470d4eb38242023a5c7c699171d3ac62b884b29d5f09fc1034ead87ae00da74ac7dd0f113a4e3ff87229d23002c00788609d1b1a7c34e891c8f5f1ebc3c44e8b884e2e2a744c00f001600344354e81990a01c42e586e109b508f6107820d047a0a2273dc065075a12ca729c5930b2200ca57dcafb01a2017c0e9445d88ba0f6a70ec0450a0a04223b4c5410ed1385e148828f10c106a631c86350352089a040c0810df1334e06382a689b3334c26c430f86220c3c0324e0d9c1a1462707c49515b2383628b811d083e0192705c4a10946202a702c7050e0e140c30a4c4d8dda13846264cf3861633ca6fcc2c5057e25126fbc5851c2e15f26f6c6eb0bee39aa6f3c1bf0549375638e87190ccb19946354d578bbe355c2f1404180821022110c221001937360d0822b00fe34846dec5e70bbe17b41ed4d238d4e1cea180c30106320c6c691430186022b8c3904da9892612544f14da585ea058409343018dca033415542ff86020bfc0324da38bda01ca6d0c7211b130c346c1c30b00c935de38e8719061a2b8a691c6e100ca2b8c6914d6d8e8633d26b4c75719e902a627c84b3074e12dc2f280a9019225d4094812511fa0d1403e8517192a2924390831512ee0afc4c587411b2d35964c3870f131902a60548d1e966f0bac59b4d458d1e1a440054d1f817e316a01dc03b1d6d347601d8eac9a3700ec7584cf580763a52651c03b1d5d2dd601d8b74993700ec740400580760012648c03b193531ae01d8c6a95c700ec571465b8076196a38fc03b0e3d0d1601d8344991f00ec6474bad80762eb25b8c03b16e1195601d865494d300ec5344b6d80762db2006c03b0019002e01d800a801f00ec0074c898076324256ec03b15b929be01d8a6e8fff00ec3ff46678076199a54ec03b1539297601d8a5c808300ec02040438076010a54cc03b1531019601d8064949300ec524479780761e5a642c03b00ae002c007800d006e1782640c0cb027e38bc37284b698fb162c2c6886298ef09141554c678076003c6d04c5f8076153c2a88ca298ab111c25d4c4f8076073470f85b9088e3ab2183c03b060d30e61238245055930d606388c8985b16442c987ec981f00ec2fb840b080e140c0204c078076292431b4c0189a2136c27680ea97ef00ec25080650836145a5fac03b061a0c2c1708065083e146a5f1c03b001e368a5e8c46716cd2f2604c80ea978f05a467a4bc38dbe1b8c2f188d1176709a40f74ba19b9a13125ccc4b7097613c41d84b978e52303c2e14b478cf22d1c5884b958076002c0078024971718ec31a8265044d2dfe13b8dec96c300ec006800b001e1f3a5a0c6350c72165c59bc263044d2c8e01d8e930e312c3e01d875516e1016e375805a961320d43ce852d17092afe3748c7c8f1f0efc5bd8c5f098d10a6231838108511da601d841f00ca046428c41118dd617e42ef40af8f0e1da405781110f1d2ade2fd8ab6955f1a9c39f492982be24a2532c1691971296e08e82f483c7077c0f181ba94b300fc2844a4d8d2e1ce251ec33b0672369a51cc1690b050ac619682b0927b361c4ba493983d2083249ac42707b524c61c98c96925b266c0db895a92530284092486f80761cf44378738924b0e4c62a491d8076002c61c4915931238144c2491188b610f4247490d831a063c09e803f021124262a989058d421ce2480c6a30e7523e61df839308fa37345c248b984d61ab2454c3e1113310342078443076921e612e820e90df059454c4859807e08423e3c26900af00ec02b46ab8c823872324c6491c61179601d813900c917862f285e08d531aa403f86aa8f4f007452d478b803a296234ac02f147905ee043817a8d1b229c6b2466188da346a2d5c6f1161d150e34a8e9086fb164c68f436d8b2e3aca1adc69b1d150d4e1308d8883f3118c44c41af8b5637e20a8c1a7115102960cd8e8c8127028470640918b1e382a047c03b001a002c007880a811b00ec006800b001e))))) (q (q (q (ReplayFast.packedGroup 6 0x7c61a18b410b523d140f88f61075a0d1c7a28ad91e7a3cc20f8c343168216a47a281f11f2605a4330800f1bd20ea41a3c7191e3e0d1a7c9c343168216a47a281f1065637a430383a90c063bf479e88631a063c7c7a8cc6b1a793cf62518d0d00153bf60b08075094614626f4cf971dfa0eba5a0c34303e22d047b08de90e421c647968359068f1cd41a34f2d892a145c28c8deb1e6a3cb26f4c1f106862d047b0849504d62ccc6f4841f07fa12dc79a8ad91e7a3d421abc76106ad3bae162894c96832e0479c8b331f163dd428b866108da3bac0318b409f172e04457800f0a3a0ed43708efd80c62e2a599c26b1a662d021a1c1f1166616c47c583431f261c64390830b061a0c0c032843f1dfa1cd41a445378a6e21827d2c6231eca145a7c9c07f04c609747af8c951dca147403b82e1023a0e8c7c94f1780161194772c4a31dc90d0e78b83429f47288c4e78a27143a37ec4f84fa1861e30a61488c289f3f26347cec2d112ad3e6e26d84d109de024a63cc99d18f2256a7ccc6af00e13e5e21f837b075d3e564d189498e2228a21a1c94906853e4e12480649f231c444ca4f37818202aa4a4cf3d1e6d1e3e4ed89d1137a27644a4878f13b93e3e4ca8bfb12853e364d589a713662dec4db4f8b80fa325479c4f899b0e26927c3c70f13693cde0f88f370942128c7af807506813cde28c851702c232546b9c07f06812cce5998f371ae53d9664a837b00f135ce5998f61092a1c8476c87191e6a0d646ed83fd1bd63d9428b492d925a25d2580cb011ae53e1664b8a1c9f070fc47b84f7f93361c4450a4f7186f20f6a79fc9c5141e28344f3878f12993c1e4ca899d16f62642599cb811e723cfc7838efd0e321cd4599875506912cce79f8b811e0e07c41c68f8316663bf438c87351e721d8c29e8f7f1ee13e0e79f8b811dfa1c6439a8f071e721d641a44f81968a1c3c78dc9c91e36285a1c8c5f90dd60e427bfc00f001614da7bec1df14c13c1e79f8b8103e23d7c7834f7b945a0acc4dc4f738df61b9a79fcb811e7207c47b9834b17023ce47bc88af1e7d3de62a78f778a2e3dd625084a300f122be007800b115e0ed27b9cf171ee50d5e1ab85849ee72e040f88f5f0a2e3cf41a14f7194522d747b54ddf9bbe3dbe3888f6d8e1e267a6efcddf13493dae50a8a231762289a7b4ca291ecf0ae44c64f3581363cd27b2c73506853d7e25084a300ed3d4e26b855e9e5f0fec22183b68d570fc41bc802683e31aac0f88f61001a3d7c79781f11e6f3bcc76c4f2f8d5607c47b0800d04c609ac7a9858d0b6218dc64a8ed91e5e3cda3c7c0db0f1d3d8e26483da9ec305a40b08ad89ea73d4c7afc5971e893d4e03d81f1092a00540088ed9024a3cd40308f2d076107c6355801503e23d4c2c685b11eb63d7c006812102d2146c64a841f044a0ebc31b85ed0bfe1ac27afc29304ce3d7610f81aa9eb70cf419f800c9ea707c414986ab002a0ed45c0802700c2018c1fe84011dfa05a4006806f043e3d4c3078b211e822b5a7a9c169001a0cf4199821f00de0a4c0088b2101aa3d040d581d70c1a3d4c07881091eb337e47abc9b91eab0af44aa4f53893614ec28e876305c21c8a7a1cf3b14513d063708f069e770afc4dd4dbf8e1e287a0f8c015002207c437085a9076a2e040308dbf0a2d07c63558f3b08020ff41c68f410b6217b430383a90c063d0c64a8f45001a05a47a2800d02c214640f88f519e3e0d0a7a7cd871e9b34e44d141f18dca3d14006815b02ca0cec0f881ab043601943908c6b02823d2e6d58b9b820a3be45668d3d13be2e6c4aa4f4993463d1e16889429e8b09ac13186369e873cdc7a18169001a01bc13181ab0dca3cbc28e4f438a360464006806f04c606ac37285169e831aac79d83f107fa00541da8b811e72018479b8011001a0494135851b1e82147436e849b06fa157c7a18e3f06853d0e39087190eae1d6c30981bf17053d0600881251e7f146c79ec7350e313cee00a8027075e16342d88061087e3cde79b8f3982d2058428d4f3780220034037812504c6147437281aa9e6b04e40924f33837e06aa589c9f1143a2c4c4e74f31824a3cbe09d87209e5b0ff425b4d1588fa3452795c98512fa261c5bd89788ef71bbc3bd85e68d571aac03f807d06962af41a04f278212042c09e80d49e470b244c54f1f8ffe1c8278dcb8513d53c5e39083590e313c462a7851a8d573c443554efb80fe01f41a44bb7941e279c50689c5077e2eda355c6ab00fe01f478d8efb0cce0d2277dc5ff0a9e1a5c78b8efa9e371aac00a83b51702009c03185f30c1a3c1c3708f1f00fe3c6c3904f198e1e2882355cf110d552e5e0ef8b969e133c244f34eff940614b44f44ef5944e27b42968a069797164c54d46ab9dea3bfc1498015063e1aac2c686030b6217ac1d78f19087e14a42a4836d0e420b7c0d581d91e463c9c79086790e5221c46068bcb0b8e2724794c3bf13d53c8679089f09e4f2874792c70f142d3c8e4f68a271432287c791868118c13c8e50c83bf13953c864e78a2714462f9450e4f1b85260b7c78e46ab9dea3bfc1498015063e0e341da8b81004e018c221836d07e217dc3078f1b0a523c1c3708c4516421c840eb82df035607646c28f210d562d1e3878a0e8d572d1c4d9896b0d56285a790ca19143e1a045cb4d8592e636144c64f1f9642) (ReplayFast.packedGroup 6 0x325428b86dd0dca125424d84a30e7e01d435685ed0ba60ebc0d580631b9932be005811b1ffe0192563c6f9077e2b1a59cc13b19f51ebe4ec89d1170a26f2345c6e51a423d7a2e6c0b50ff10fee657892284573e5c6f490110019058e34581630dc2125425187190e420ed40138f2f170201841fe840107f601f403d8ff7045618d42e687630d620c4c1b185fb01aa04346c386ab9e9225d22e6c3fb00f6058c3708495170208ac31d80a5094601d40d0802708021c84355868b03e23a3455e86131c6e081a2bcc7af037512463fc8135169d08ae0b184a3092a0ed401383fb00ea1b9436e86e10d16377c03d8063045601f420083fd0e422e040f88551157a146c39f8b8302ae1ab42e981ab054604346fc8fa887f7058c24a83b500c601845c084a30dc20fec31a863b04422e2a1fdc163092a2e0425183b500c2049428d83fb0a7e377a1fdcddf02c612545c084a3076a0184092851b0a52009c20083fd09361a2c1c68abd031a3ea41fd8ec301a10fee37c885510a62bfc5a28f01098603640828f8f17f62ce2129c07106fa22920b1c68b02c601f43d48c95083e37ac39087ff07fa0fec38c84910ec6150412985188923058c3d48b811bd60ff46ed807d192a107c390840118d6154428c815702be042c6d841638d161734248900d0af21c8438c8f2d193615c429e8ddb1816050420f8deb00ca31ac200823f0486058c3098fdb1fde3e2c7ca4fdb8f8e081a0b1c5790e4217342488f2d0e3215c46ed8c0b083e31ac29e81631fd6002c6d38c67059e2f8a2bcc5cd09220ed40138b8100c20ff420085170a3a302c4948719193615e40828f58915f2fec4ab44918b9a1a2c248861107fa10041f888af0e420e9c6ed87191e5a3c7c6358f350ec622f43988fef1f163f467bd898a9f173a6468f8df89d333a644334099813200ca457c3b51702018428b851d181604944948529200a043c008854f0a963e2c35186390e422af410982f9031a04147ab86f910a62d1442a879f1f1e0b7419089ab17f62512248c5cd0d1607c46828ff902c6186c79683fd07e21244746855e8b9b3f6c2e6853f0a7a14ec64a851d1816404c1da88af00c23f4409250139fc215c438c48af876a009c03080630bf631bc09280110e321c843ad889d063917367ed868b0b9a18441fe8fe1076a2e04030851d115e377a7e8c6f5184922be457812496731c4c4a848af9fa21c622e6c68b0b9a1c8438c876306263dbc7b445cd9fb61a2c0f8854f0a961bbc64a851d181617343908ddb0e322af409d83fd0e6231bc7eb83b10c362ce437381eb00c62e0c116826d04023b3a2e6cf830dde0ed401388af00c2018c2fd85a50d4e31bc145837d0b993fde2a08ff684430494110846d0a35404631a82650c753fae2c7869f1fde18dc10c8feb096d403e388899aa01b14fc7ec85170a320ff41fd8b810afe055c796500ba00e19e4804c7111341401e388899ca00708648018076a00b0ed45c0806100c614743d4892911fa00445c586db09ae23b42af82278c7201fc113500383ce06aa800c07b0d623fa27ffc6a3043218da7fec11f00e9058e2fd8d050b1e37ac1d88fd90c6a1474030869f02c63f5a746ce8d19b31bbc66c4ffb9af20192746c58f1a0a39f42a8873106b61bbc31b826100e112462c78d050de63f34248854d123a3a3431b85e704320d4a7fcc58f1a0a0ed45c080630c761ea41108b8a9fef146c2bf815702493f8e35381eb0bcd3f7e0e482a49fab3dec77b4fc39faa3b647ef84b69ea7119c64a468b9fc62f7c7a9868b1f8618340308063087e009c7ec851d18161ea43908667021e23f46ed881305f235142b881a90c7201fc109855f09c63fd43888df913453fd64d28a2913761be419088550f3e0b727a9c6e1092a204c5c088dc8d173f8c34583f107fa2f7c40987210d8a1d5c7a983a71e9f31ac7a74ff38646263a7a9c3b51702018403185170a3a1ea431a81a911fa028436d807f1ea53fc626b809915f93fbe2cb82210c6d3fb62cb821b0c753fa608c811f1fd201927f5c065044e030c03b4c0b8a2e3f7c28e468b9bd6185c3458c0a9fd335e403a4fe79e6a0aaa7f2c991132a2e144ce4fe397be377a7f0ced91bb63f7e0b18f349fbb1c444d14435821a228421a81089fb7145c7ea8b809fb337ac28b4fd7801604927eac5171e5a3f4e03e8c949fa31cb461245cd845a09b42e686e696572cac33c8673142d3f3e50c89cb167627b2595ca190d02287a1a1cb2b00f10b7e16f834313ae27745d889da86870b7c1a18b4f14422ec45124fcd8de613427e5c33d0a9e003a7e4c2b913053f1e10e863a9f8b0aec4dc4fc38c0218341d84fc193d614b45024dd3851a374a7dfcf45043a18dc31d8fbd884a1ac27ddc16512393ee623686b09f6f11f429c4fb58dce156c14880749f671d545374fb182d21bcc2a4806f001e09ac2f34faf8dbe0a3c1488afc968301f45a04f2b9e5626227d6c26b0e713eae38889e09f53268c7d3c71314413e4e3a38a6e9e8334f446289b89e7b0c3c1534b4180fe0d2a1a1c9d7169e284a16fc82b14ee1de442d86f9094e277a0f8c34303e22d042d48d0306160c3416f8065087e18ea6e9c30705552d060f88b41092a1c84185830d05c2374c0324b4183e20d0c5c08f410c760b7c39046618c1217dc35843478c6a18e437082eb0a39)) (q (ReplayFast.packedGroup 6 0x1afc4368c1897cb2854513847d0c8219c476d86be88030c2c03280f117ca009c06a84010c1e042480e870f2072261a5f2c38d1bb60e9c7148ec300724104821870f139e27c45f28a26976f279c4e28a15176e2c2450050439432287450189c708fa3e043f083eea083285c51189c913d62814595903f96122cea2d4c5a90dcd32d63748749196940e615b8950a05340a4390901902c6028c0f89039061a0c2c38c80650e821bec3808753087e3b9481ecafd11c140ee3988718a0730db42898ff898eb1b8c2898c7499ab0a4c66a503785ce18ea81ac3a91b113fe61498ff8a06735fc514503183ce09b2817c5170a3210fc08e8064a05b0c8c4da502b82420bda814c1630146407c7065027852a1b9a812c987059e25b2811c46908da179a810c70f10c1407e1858720974f1b7c149900c82c7028c7ae8495094640640b180271702183c5d3836d10420ad43f64ba782c612547ae9019004e183c5d3901d0e1e261c15a896ca03b25cc15a898c974f2e4c80c4163892a406480e84a309361b8405181f1071a17f430286031f2e407c1b68635075e20fc705886b002e1fb43378163077e219423e81df174d407e80c84950936407430186050bfa028c1c68c450e321d043a9901f1392285c4f58a23140a35745958538a03f1c3c7ca501d8bd617dc013501b8e1e261a80ccf5d01461c841818fd4a02f0ae44105015802e1fb44288867202719bc70d500d80ee01e403a8f989ba3374400b4d058dca1b84682500585a2253a800c3a91b413fe611282f69feb024c26b4f3f9e7e28427f5c28d05fa38ba7aecb21014537466fd88509a0b00340f38d049b5704842a0851a9a0b3d7400643af86da01e4110c63520221ac2051c0a31a0a0ebc38c87210eaa08845c183b10c1e31e22e7c2b512b5088605187190e021c84635843f0cc20ebc0518721063631ac21f822b06321c6468280270c1e08847b98c0b0b9e3b3a110c6e10442377a474c07f11d1089e28b851d0f5223b447e855f0022089c6124661892a302c25b42218bee18248088c310c6a2e2c31d84a30cc201f411043af9a0a028c30283af0e420eb436c8c6b18f336ac7ca87110b630acc4c743af8146180c30285eb0bfa16c42d48d051ba23e5c03086d9075e1c6411586fb0ea6332c7ca8711132226644ce8c79161226527cac9731ea30aec4dd4f4f97aa25627a4c49518163b6464a807d1e693c1e4da8e5d857625b2618d01114ea30c2682cb930145173e0cf889c84571b9428e87a918dd058e374874b1cb9043e161895a8147028c6ef80a31f2a3fac68281630bde17a405187190e423d3c2d4810f0ec63c7c1898315062e10fc1d68b8b0c6a18ec1158d870022069c2e78f0712ea03546658e1d1e91043e39082f90e321d6c08783ad1ea1043e6828f97045618ec2a082130a36043c7fa871112b60b544c74feb82c6028c3908f4f0b523fac30083af075a3e5439087ff18d635fc7fbc71112ea0b2c4c74feb8e321c847a785a90c32199c46e843f18d63faa7a7c60707523d3a7f5cd3d1f293f6e38889989faf13d475d4fb78a363edc0924fc5893614ec28b4fb78946145a7c7c9290a313e2e5148f4b858625ca56dc49b15b53c1e0b38f069e53057c26d4f1d8e22264a783c15f0a353a362a0851b02ae160a6f4c13718dd379606484b694eb109453a4d7f931a0b2c4dd4cfb9afe26da5dfc7111d210ebe7cb83af1bd218d431d901100c20044110807d0d61143e09d8c6e86430b742a090010a310b76212853d0a2d028e0b185a903e23e4c38c872117be3a0c16e80a319f62c9409d8c6f0dce1bc43968517087e31ac377838d0642143c5cdc9a10f3f1c4c50f450f8f3e288450d86710a1d1e7e37c879f10b62d445358b9b0e263c1a5cdca171392357479483e686430e341fe84010756181c1904b258a3214742a78c94864336ac09d8f3506aa06345cd40a385ba058c39087191d062f7c7c985a903e20e3452383210a5215442a5872d0e623e0c3738fef0c6a18dc746843f04720544635806500ee050409f80a3164a2efc6e6ca2d14492efe51689cd1412286c6f289ee964b0e341fe84010756181c7a5432185ba291c0b187211d062f7c7c985a903e20e3428c8cd90a2e04ec21f892900ca31ac7ff82391fae301c0ab866f06420ecc5608a2d0a1f27345048a1b13de3edc5124321871a0ff420083ab0c0e33947a542dd82c61c645ef87211f2616c42d481f1071a1b7437284950936128c16e83211d1e143c294854f0e623e0c1298b25075e2e0c5df8a21139a286c4f78be514492efe37c8853168a1ebc5df87f89a5b27a45fd894e9a4334b44f54b258c0e0ea46358d3d0f8b3f144b8479f933218c63898a048a1f1cfc7a9851a8643125436e81631f2616c42d481f11cd208ac30383210c6a143c39f432189461a2c04682bb17c50b760b18e830936125425186e50dba1c8417c8bdf1f2616c42d481f1071a01ec2a88cfb00ea38dc39f8cd90c620ebc30c8f97170618ec28d82130342043c3cf89a3139a282450d89ef144a26e423e83bf06420f9c16e87c50fc11e7e37c885510b61e7c5a88d21055202b410387f9007226f459289dc9a4326644d7832105b918c603d86e50b6216a431842318d7e08c435d46318c0e0ea478e86310436146c08c8064974f2e9c2e34cfb8aa201ec03e85b10b52) (q (ReplayFast.packedGroup 6 0x28344e286f910a62d145c28cd513cd022e04590070ca23aa43708e0b0e320894362863681171834393861d0d6a424437c885510a6217457f8b45103e2c641fd87111c2a022c4c8899307262e345f984771ca9022e30687270ca21c6439086c517ea0cac045862314d2126c4358b85107d028621d80a121223c52050c43b0a521944242860d09360cac28c8517083e10940fc88130d8a3fa45fc8c6710c6046c050806509b60864755443b875e121421d8eb321223c22759c52919ab126c66a900e887714a421d87278ca2028c24a8ad90a2e1c84195871900ba107c36285e51fd20c2c79a443b8c1a1944051843b0e4e424477f47278df2216c5358b5110aa2b3457f861d0c1a1ad458c90910c9e02143938e15167627441c98bf3171a34fc72ac4910379193e4df852d138510ee2948651093610ec56c85170966017420f84e3212a36c221dc5290df221545668aff0936187435a8b1901161c444c8899312160e4c5f98a71171a1244142c43b037b08cc327408b8ca23954706830b050a08740de9025187621a2042c08b010a246c1df83ec8ca70bfc7594487890e194a851c1e50b85428624a84b2a0b701e42154bf98b2e416c5fc800c987b06b461e4e8b802a16547454bf98d223fba5b6c595084e0e2c5fc8b6c837b06f410d8248a13f061c1b8503da07a3ebc05e82a8a13b04fc2c1509b883e0db2832ca5b083e18ea72ac595084e416c72a905094b70a3452d8064a04b092461d81ad037a2fcc41f44858cce12143e24e718a9a088c0054a698b2e0a4c53446858d0a39c2749c333066a319a30bc595084e4192242c3af204a121430b4a7b9b1229ea5f1c00b17c5121632880a3090a194484a8e931a791216328841f090a1122749c7591d253bc67598cf31de1425663587209d670bc4177811d21293aa63288e0d043a0c2c52f8c3b1016165c149905b1d523acc17a50938e22256a70ac7111c29194e32980a3212522462ca8890a133077434385c2a12f10ec2cf5095843a0192849c653211d1716017802d0b8933563288e0d043a0c2c52f8c3b0fe2165c1498cd520b6395417a8161001942463ab8812a11f107c2245025a04a1c3c6ea86c90e222c844cf508d892a13c4259508b871a305c0514c73846e31ca0bbc83d02ee15ba229c453000d41f622380a2a04b1c3c8124f8b826e06225eac05d09f236c2537c7d7072d1a064ce8681133d0ebe5ea85ad20fa29bc2c48657075e16ec83b8f89039607045c5841f1e3d29be5ea907d14de1d6c5058667144e28a450e85ad144619c484583131f16181c0e689cf054a11f437185bb0c7e05227c5cbd51f15422e5ea8f68a113031402e508785ae255a841c2cb131941f65ea8f42a0ef420c6814bd5a0ee3f742d6907d0cae16242dd907717aa07340e081cb1716107c78f8ff697ab16b483e86570b1216ec83b908517aa0c4c6814bd58cae162443d86370cde1be442d8d8714d626745ea895aa10b195c3908d3d2107090c32b8589038e31ac20f8b8aa103287c5028d5d0d7541fe79582cb1e6141f683b8ddea0f741c469450498e22412283bc3af0cd216bc68d9076a0f301f42a08386a0ef0ebc32b8f1920eb1c3c839c2b9130d134e24d853b09ca134a51ac4f9146941c606382ac946b125451a506f89b60fdc26a506d857225e282bc495019a12ea7ebc11b0a313f0624a8fd68b5b16b40514def9c1a146c372862b05e9293678b86228c03415c7bc45a98a9e29321d7c0a30b5216242dd8b210e3218048348def1a060c34032841f1dca0eba6f7c2431a0518062c486010d8a21ec31b45a99bde3c2c38c8b210eb616a26f7cb210cce18047e089711bde262a7e0c6011642199c69e4f279e4e37e27c0cf810e1e3f02835c29305ee09b4090800c98770a5461d50698942109c1c5863508d60882833c2690d6141961e5838aa0c7128428c8517023a106c0324e9b892a12ec74d84b29483290403c5061814616ea2c0c583080616025e9cbd30df1319e0058c66a0bf1b9417b4e558d22395282ec1f909b539de007891d1ced416e212868f0c69416625984bb0196142a82bc42100f14156210800ea0a72bc417a826304514146250800f0242147a827c9cf14163714513504d968e2852825c6ed09b541264cf870f1349411e0228102a08b31ac152504392c62f544f4504193aa11f44de43df8d520f7c2378e91001a023c7098e89165640fc41f503d806e00cc26c50298bd617dc1db501d85fe0bca80cc96113b6275c4d48e1b12f508e611c826c9fcf1be47f1c85515fe3dbc7b54be58a9e1544691800e950f0c2c54340a38146004c250837b06fe2f947b9c7210e3214743d48f7305ca3a3a7c6c5490a9a003a7aec46d0d5d3cc67c689b49db70adc4a94ad3939225b44c389db15a6254259ccb3911f9360e7478fe697cb028c1bd84a100262f9428e87a91e61348e3778d22988b19043398ede97cb1c841818b211fa921b639083a11b0516a65168f0e8803186c0f8c6ef1fc5069615f82c312b9058e25087a914ea404400740a382c6028c39081a5061640ba0d2c721205240640b180a31eba07c41c685291ade3b9428e87a9023a0b941738c4506161c643a086fb0e021d443a98f730b5238cc81e8bcb034a1aa42008549001a09b4137828b0c1e294c436870f143a2f944e7486d9446357450f89b51656) (ReplayFast.packedGroup 6 0x28ac4c5893711ee22c41d786130c2206140c38a09062e3c544f788250c7e29240968183111a13e44ef8c610e220f041e189a31d4e02b43b38097100a20bc261811594fe2c4204bc3950e222bfc2d081b90f161dbc07080970f4632fc08a8807029a21c4394488d830a0d1c50d8317104a29240c1865f007618fc4f783af0116184c30881871e2a289433c803f021a042c05680c902721c444ef8c6113461d9c1dc8def071a102422f81670abd20961d7808b0c2618440c38f0b1fb90c5e1d7808b0c2618440c28187007e126c276888d075e022c30884ed0936184c18b8184868f0ebc04586130c2206145158347130a3c940c38825080613e41fe84ed0df2276477f89e910aa214c5a284c301b23fdc31f8a49025a060c67080ad0ff22bfc475892b0b4203843c54825830e280c01f88251dfe27a437c885510a6217457f8b45103e422c26180d90982042c1dc816d19dd20960c3803f09362094446c65d1492060c086810b019204e4573888c904b126c18bc03f0e420c0c3ff8317083e1474605892902110d1e1d7808b0c26184401f8347160618fc4124b03960633140c25003878229fa662c7210606377a581c347075e022c3098611030a00fc581840307fa1be442d8c5914d62c440ec8cc50c7e3fde390908f0ffd331633c8cc517d12c0e1d7808b0c2618440c2818716060c0c3ff8315062e00ec20f80a308920fd424082210db61b84113851d1252135a581c347075e022c3098611007e1c8431f8b02911b123c28e8519170222326f9c12300f10d1e0458a2b057226220c3c03f0eb6061c27f85811be63fda0c2c1851e3228ac0c28346974b13e42594185875e022c3088ba5030a400c3b18fdd0f2e1c62801d0030f2e3f72801c0a31caa36247ee418581162e9482487211492197c7ee8185023a37bc0a1853d0a8202ec633822305ea1b94149851d18b7109c03b4ba5a00641b481e863f0f2e2e948034bb5892a316a5d2c3af011618443098bb50df219e401f885b18b229ac35e8ba5162140f60458c2720da400c83e863f0f2e40f283ec3af011618448018a2b014639546c48711057225d2836ca2b01163f02832c41f1b11400e045900320931d8c38e500394560ebc04586110c263f047d787210c7e400c81ed007075e022c30884ff0c2600fc581cb030df140960648dda960719e442a885b15fe316453586bb08e22c0a801c18500be13fc01f811d1bde14ec7fbc5411d852c0e33c908b16053f064db82cb13113ebe52487209e2f197c11a827d180e18ec23386b094570ebc045861314563ebc78c83131e2e06fc7e084a109463a1a7e0c3130e42197c524865d180a3f727d7ca2b1e3228ac04583af0c222c8c3b18ea91d5e3f72755cb230ec63aac7544a2b94560c4c7d78ee98e423ba47dec79b1bbd3ebe5158f8d86261c8431f8be9035a3c5e15286e51a8b0c4c15282ad051e3512774c63f1769351618987210cba292432f8c050182302c2138e86980b047467f8a5a9457022c6a283af180a022c309861114563d62759c31b05493abe03090950636017c146811d1de2296c6f78263044a14f42a08b9494573aac7548eaf18d641f4635848306123aac01f84ff08123acc224863f0e2e2ed45fc8a2b094208ac60582a89d67106420d83e09d5f1c8431f8bb5054a0a348244ea99492028c75487209d5713fc06381851a013aa65918c6b0e2e3956241908e9af335e43904e13851a0c245908d79854e031c5244c05875e022c3088613180a022c6a2c76316462d246ef4c05893614ec28c8c051f8242341f884d38126134a602cfc5170237e424d84e50a7620cc28c8fc5180a377c1848b21023a0a9422081c900c9301624d84e50a7620cc28c8fc5083e31ac60285e5054d347614a812318760bc413183351499335643e8e0e9913079c75748338dbe20cc7d74c058392126c30b8faf207a347400885971fda35e48018fbc97f3120c2be408b8cce022a5b6c7590e460dc40c18adc837b13e475d419f83a6067c0cd90648117022c5148d7f16da06f46ef4b6d8f5e022c51483091afd1ebe38e86c90e411d5e14982f48d971b2c84e8adc8e4f047428e84651d260bc2367c26305e11b1e10b82ee8ae71c74409871915ba322409d8ed900b901062b9818700811b1649484da8b9b003c70944878022034221dc1c9040d022e045843b1e31121660290268877022c6ef866719ea1b2459083478e1e0b8e4da82cb130d0a162e6803c81431c3c4e4408b811602847ee41bd8ca2028c84a8b230d9e423a050c6510146121c53d408b814212141d7808b037a403c32880a314f60184031841f211e3b941b686c70fe2165477441bd837a401c3288b21130a199c16589b2837b194405181bd0cce1c8438c805d0d9e0504847909500ca0c2c7fb41bd8c3a183435a81bd0e22221c485899113261be41c98bf310aa12445a78aff050a2e320dec651014610ec37c885510b6214c42e8aff159a29ac5a2881f07f606f43d7849b0a9a2fe41a382e30d2235147c68868868f018420f8b6d1dca21a2171c2e31de20d1c21388691e2e088c6c48c3a837b10ec70a8b190c3a1ad469f81bd0ca22c8483641bd94e22e3455585230379121e20f84490d9e1c62171c6e30c6e0b8c390443b8ca21d5c2438d890e450866185821d1f8e1b8c17a408b8142121430683af0116)))) (q (q (ReplayFast.packedGroup 6 0x28b2802c46708552bae02e905715c62bac3904ff78e263c1a7fac9b71fcb0aec4b74fbb95c61c842dd824306393e7e502817912a13c6637c885b14d641fa733c745172a399c78c86dd09461c7439e8e8f1f3e22e278cc7450689079e30b81e701163c6436e8f8b0e8e2dac39c873d1cce22e42338fb69f3f119c28d4f8d9336054c4d04f1983ce022c78c8ae51f173ccc3898f47857e26d2799c2bf131d3cb60de8df89e4b27a433889ec9e33022c1a2874714593c5665487209e131c4c4c34ea99a061464121813b00c9079e30b81e70c26022c7c985890cae16b484285ba83cf022c0f385ad0cae16246ba8f930b763a2c0e681c11a060c7409d851909463a62739c6251d052e563a283199ce60d120f3c08b1d56022c75486a30d42185c30881e70dc21b9425084a3145a2e5403a81bf1d66292415280a3212a0c6471b841f211e18ec2028353040d2e560068b950e42425418d8ee9883e3eda757d09514592f565ea90a09d53022c7548eab8e8e2dc2754c1e70dc21b9425084a3145a3a9c5248025037e3aca753d095083e18d268ec437212d079e0458a2d0a320cac5238517083e425452486290c56046408d8025001a079c68e4e9388d6119c1c580789ccf01f403d86ac9cb7024c28c4d7380fa35ca72cc99d134226444ca8dfb133d1d3e3a78e5a8ed31da428b4e55879630026bac1cb1ae933162c48cc4995f3fbc657807690fb109443e40af815e28ea6f7c3c3200502be057864d17d208bc35e4d7f837e0ab268ec28f1e6533fe141836699df01847db4cd58e8615ca669cad900ba058479a4cc58c6e02942dd4617811635b430b4c7b884a335230bc61701163ea45efc65117bd2ef63788ccc8c2f199c30b408592560214489488d801a003c3f84617811635b430b43638a960d8c44647af8f5e27125aac013085528ae1e78665890a300230bc08b0c2e18343328d3c8f330b2c4da436389361bc41b1906f0b52399c34c8fba8c2f022c3cc86f910a62d1430b888d145614a4581cb031e351ebe5068b8513cd19965ef86650f5d2c0e3898fe49457022c3cc86c2925327644e88b3b13791b0e36188918dba0d12361c7390d862f7a446c49b0a961bc41b185a91cce1a6473b854b02ca058428f86f120de417230bc6510c2d209619e8a6900ed1fd679687df892a146479a84ba8f331d0c04541638b2a109c0b146d58dc2048c63d8c3a8c2f2f7c045444d8dbe0a9a1d7c6df19a50e56086820305590d8e2a58c48830f128444840978e6a2cdc28f408b812e28a47b38097075e11340458a1514520c4c774408b889a0d3404b818714160ebc50a8a1d0116289c51488fb116a24ec308861303ea18743ef898d06c618fc524812d072a27847ce840381922ed21cac6f910aa216c42f8be915fe31640dc859f09ca0e543c380530f761e64126827b0d8234bc08980dd17fd09365358c590cf6170c12686bc86c711340c3808b0146185c04b87df131a28a47ce87df089a0ebc04586110c262dc401f80a31e3e1c84030908f06c6100c36a47df889a025c1d78a151f1a28a2058c0b10f15061e1d78097011628a43088613089a061c3ad8b1d1f3d11361d78097011628a42268d7f1452377c184828d0f47288c5138a150e4f2ef4152444d812e28a46bf83af0116184404b8a291376184c755908686432d345d64227892a1c7438c830918d6111c22081859816017204bc3af012e2d1c04b83af0116184c3088a13030a28345088679044e0c845aa8a490cbe197422687290e220c7c4cd8ef1023a1b9467f901c889b14a4784849b1c1a403a190c3af0116184c3088097142606143888f0b1335089e3b1871113361e5c7854185968e06144c1822705a22532113c1851306061c16589b0830b3aa4757900e812f0c8478c83211436022c512818512aa28ac4c5844d1412089c524865f0f4600ec04b89df1fba1254707811d1a3a1c9c28e8293084e137204bc6791fba02d4096863f126e23dc458811d1bde14a43ef89ef0ece2fec04b88048fbf126c573851d1d2639623d1c7631fba1e5e3cb871c8c2f125402e8f0b1e3e15fe20f8c0a89cb16843c5859e889b0c84515898b030a25541648c9b13710c865158321130a0614802432194560614226832089a712dc8508db11db111361d7808b0c2618441f28a2b030a134c31f81f5149204b4272857f0df219e442a885b089a2bfc62c8a6b163216842cf80890d7a1aec6f085c5162a2c440d981b9049a11d4029878906ea34bc3eb87df0eda14cc1cb83c50162025a2bfc08b075e184c0fa8a2b030a134c31f8a49025a15fc272444d8cf2215442d8aff18b229ac58c85a10b3e022435d8b15037210cc226457f85a2254a272c9891b22241c441894109ca260437c8be910aa216c57f8c5914d61af46b88b11045e2fac2bc44e599360b5c4bb444d889a1fd2269c1851456089c190d01b062f0b443878950844f028c1d7808b0c220c8418b806100c6107c72a908f0902088436d86e11e16089a18bc3af01161844515818501463c7c18b8e55184d0c5e3908d89062d0c860518185075e022c308849b06423c7c20f908f186214741fa84030db63fd2190c3af011618440c28c270146126c30b8e550a76139419085191f1615fc1fa84d28d573d1c4ba4347843a30ea18bc7110d5506161a38f19068e286c0458a250cf2) (ReplayFast.packedGroup 6 0x430c30a90db218a391c86c50db8b12195c83b85b6a1b342f44ab90c3161e2e2e15e89ba8c2b42f48618b0f218a079c7c485fd21ae18542c486571715185685e90c503ce430c58785fd21ae185450e50d78a061c2436d86dd1c8e195c2da85b707523aa286aca0d13b2280c50c8a17218e271a827c9f1143a23ec49d8a231376282c51389cf0ce20efc5bd847d1e422cb4606852b0a5e2124827827904e61dfa869c6e109422a8a723c5030e121b7428b89111c8d2ebe4c08baf12814346867872102760c72867c4410cd9433638890c0a007400c2e150cb93c2432c513493d935e26d486389a692532edc38e8719048e24a45c1893d0639432e50a89f1143a282c56789cea19326244a982cd12dd431e3208edea18b20548614cb78ea232da861d0bd1bbd43064c790bf857a250a85ec1e721771ba45f750b98e2626d264bc6ed189235242d48699192d42de65181cd0422083413f81f2a16b3f6c50550b3888216d2651c1c7194542c62818d00a15f3e5c6dd50a79c020af44a0504b8e2227c25c5c5b50b6e3e5c0e581c1171540fe645827711093a767cb8e8da022029431d4e779ae61cfa723cb81080e0e0423183e08b3b167414d4e01856633be15b8944992f1ba424d84eb1cee05840b2904b0a3d31e612180648d87026c09c80d08bfb26ec4ab82c91319079e0f38581092a323c38084b715b212cc09c80a314923d222c0c1e70b021b0c2fe874116ee1c746a48a55068a1c64250865715c6401445c813b1e212b3e1df847d159d31464ce86cb8e26285a361c1e70b0229543a08d4904d61b0c3658e47068205843a08a550e32189428d4bf9930619044c346cb8d8616040f387411a9229545b888b908ce1b2a361c1e70b021d043614ba18e0e040c28346cb8e82352438c8ca9192d16060f385810d961d4c38e8b770e32195c571893d827604fc1c3851b08b6160a365c1e70b02180c0ef86ed093640f4380834483bf3ecc2fe86050c061b2c8428cef1f1219e46c381de8d9717f42d686090df6377c32b8c508c131c745bb8c6a8b03079c5fc86090ea61c7438c86cb048e24a45c1831d0cda04ec09f851b0b0610942c0848c92531c745b587ff151611147468fb68c13079c30490af0c12126c0f386ed17f224a4275851709a20e042318c790db21d545b88e9c9253079c30486ed17f240f4277893c913f26344b982cd12ad18260f386090c1e182c83e861597424212304cbf903ce18543048cef1bbe2c3c85346158c2a41f229cc6791252227c836839308fa14e47c849238eaa2dc46ef489f913e248c4e1840513c924a64de89d113aa2c244944cef9b0e267249ecd87127a256c16689428c2b079c30a875119de3804365871899df079c30a875117f23e246c389951322266440983bf0a5a1a046304bf983ce2edc6778bf90c1e42c483e82afa07e0aba5fccbf920f942b63888a1c99df42b40f34bb78ea61c7438c8c6b088211147468cee855f0abc5db503fa15a2c8c3a98ba19efe0abe81f89f1139e27845058393077e11f44928ba10fc22ab41578b12a07f19e43888995132240fc4cc50ad9baa42b44d050b183ce42be3079086a15b375485250aba11e4252837c679134e26ac81f89ae992f3ce47db4bf983ce375430a8c97213a2fe485386ed093641bc275851709a20e042318f8f885601847c74bf98ea613f438e8bf918d542763aa8b1c9873091461c909d0549325e0f38dd5192e2c8c5878753214f429c854c95b0576263a853c32d172f259c15d89ae865b0cb415d871112e50cb64dd89ab12ba33ec196852d172d42963888a269bab1d446ea509d813a034284bc3931395421e376849b0a32145c0fc8f9aa10b4024513506984ce07ca825c1f92095391e3748d490e7235cc45c4cc5965619c451145c7892a13cc25941df932a26644ad8991131e0efc0ef847d04f2391c2e34b2d965a170202ac28f00a931462c485bb20d2073c0e38b8b084a33147af8c5100ed33163588cc4a0ff0e4c4e74c978c2a126c0f386ed09d613441e5883320de156c04c889c880b0e4c59d8c97105e193432584048ed30184031841f0ed23eda446c00b111941f68038a1c886b032c27d8434a0db1c444c84b1b87260a9c15280ad035a2c6a82ec199006940f624d903c880b2b342538405095540f626881f90a2d3ace24a83449aeb1bc46248d750e7936b65418c66880b04d443f41e783ce10147d44d7597a222e2309c47d143619c449b88f7116227bc59d83bf106a303463087e9103e2124297852b07da1afc23c8231110a09cc6d6856e880b10142d681e701163e4c4dc86130c530aec4b846138b12195c2dd8d7503823a2c4318b8b0946107c754440583ce3ea42028eab011510160f38fa903ce18a430b86110c26022c351903d0dc21b9425084a310c63f440df8eb314920a9405190951c6e107c847863b080a0684103503d83ce18a404586a30d42319c81e8b230e56156c7fec32b1ffa1462314c1e7134618a47d350498e26268a80ec4a9016302dc05847b18f6206ea666c6f11ae63332314c6170c26079c0458eab0c521b8437284a10946218c80e8ea7037e3acc524501d9d563f42314c08b0a2e107c28c8a470656185c30981e7068a18a480e8a490e2e046c431903d027235fa81ec1e71fa140767f48caf18cd18a60f3841f0c5242547e8501b9f26)) (q (ReplayFast.packedGroup 6 0x221c29c85291baa268421c89a50cf20c8c3948871100e303465f84c10786400a21ccdd51342263c29c85290872256c340899b0e821822340c7411646267c33886318c82384221cc6e9133210e437489a1132a264c4cd88f913220cb63a08ce683bf1224340863103be3632157cf7d12b9077e0ef84890d021a14318832c83bf122434086850c62365c157853911d2077c0e68ca303e6082471b8289054a09043718e1e855f122429c86810d0a18c46cb90a5055e057438886d99716255a318c6850a7214a437487410c6225f44f289ab13da2c8c30489eb13ce19c486c8641137e384467389628c631b644c08b230c611b6636c8b230c121df470288c521711df6382860f0efa26dc4d388f913611df6724877d21952016402882f108b130c409ca7f14c11b664bb89890576256415e894119d6330c4bc88f913051a163428dd51b2d1a163a48dd510263c22340c48912f63eac3748dd50e822774591860913b6275c33886410d0226a43828e110c1e2582340c9d1137a41041df8b9e891301044d18d8b091116163a3871316e22882246d061176d12260208e9686df285432b8a2286af046c0a1404196260dbc29f907d16260dbc29f853d0a8214a41ab8995132626945b084890ec23ecc58786d90cce38e44cd86810c7e091c3ff8931219e111c22280411321122612589a513260a644c787530e321c74123831d025a04fc2448991170a2024535848d16962682246c63f132632dc328899b0d0224c2244c63f0ea626944858887119613f42448585134211c433c8ddf0cae266c35d8849108a209c6068ac90b3e38c434283271b250d5e589836f0a7e14f4491848c808314f427e858506ae1c34383860f0dba010428e83e100262ce2246c7530e321c74123829917060c7409f8d251af612342c2850121b935ee3a984fd0e2226ec16389730c1e1c32692c7530e3232963288dde891313f424446d78cae2edc052863689171b5c24586d086df2c4c1b7899d215a153c2a8808f0dd216c43a683390e761a8c6284b6b8e2626722d8c2b313650dbe589836f0b612afe4d28b0f1ed90dbe49185510a9e199c2948d7b194a26544d0899916c20dbc7d98abf1336140c47c899086df1d341b78b6b03153296333854f0aa235ec3a686e90a5234948618e8906721cec3518ca4a1871d347d98abf0a06392486f90c30b99437e55f85030dd22c3c3a683390e7619bc63083bf2195430e005800f001a433447c87f092030ce44804d258e9a15442a78b6b1a4a412c1b7c74d0dd20ce439d825f06dd412e15b8e2c9af71d3437489931a620ce439d86a30c2934c6005800f2185173e3a486990e7516c62d88b130b9e3fdc29482991af6361c86e815d2096437407987111416289c4e7904f11f228540ef8e5682bb140c01f860f1a62157c0b3815d19b9437614c87110bf935ee58985cf1fee14a47008d7b056626aa86cc671218d35ee37482b3135e26dc3a090d91af6269c1df8c610ce21c6432b89b4a1b31ba44d888f9134e140c383477d970a201c40e880916a231641df88f908fa1df449385210e320fb42b6863f00322f32866c00b001e003441f4e499422272c1c98b851c922012865c7131391430e00688689fef0acc4d44b9f8ce219045cf45cf9fee173c8654e4995fe39222e7c6e92186173a7fbcff7219720546ef4ff78dd2430c3a488131fed43161638960a1871d4465e50bd888a123a851c2c912a940fe195886309463ff2589c5391346362c5894db79a7e38c43c3883d1b6d38c63268e309f8719ec8514b1385322c4a5d3c4951f85221614a8ba6810f021c4424e818de63a0261ac3111869086632f82189f630f5c7d84cc58d6a3312484c6f112112dde3ad8e3916ee1ffa214c69b0dd21d2c39c853f0b1e151439d816900de365403882630c7a3d1422084288033006481f4fc39f8612ca602cc0500c915de24a9058815306f405440418aee01025d3c6e3174d414e14690529fc33f848504885803222123bdc5930ef53a0648e8e80986b017c61a4b298a462ca2710c28d1c4129067ba8a40a0f741ec69c4fb18b223ec277ec1691df93e6e3768f9a9d9b00547664bc3802a2f0a853c54b16cd20ce3728832a10b13d48124fcb892606f2412c6a310491d3e2a3874e88770a0c21d4cc58b7e33127bdc1691f953d8e1478de69a3f126468f42578db6095a6d4c4bf1b512abe3778aae956f1bcc55b4e9d86be2c7232ac5970ca92e561a690a688a714fc5ca44318862114a74bc2991ef51a2e370868a9bd311a47b140078862001a2d2c6ef0b49143e172850e82af055c6f44de182ae3a5a6c5c71314421c447558a2883c31e1c3c28a3b03c21d92444c52f1111304e6f08398976f195c6c54b138a723f420f0c67b03c2170a343c24d09591396512893711ee284c32084e4864b0c9434387288d071a0c85146158e26276a29cc1e7218a430c30a85391826421a30acb0f0ea62edc38e8719068a2e0c52486dd027604fc381851b0b0613f4212848c8a73431486190bd0c2a2c4c0f38e57210a401c29c900e9caf162432b85b51d3a16da589d0c3218a079c86b861521862c3c8664615a17a430c86281e713e2278450e88b511f624ec5058a270c2a436c50a90d92196273c2918521077e23e41c989250a5614bc3f187e115fe2ab4555859f1626395c59d50d983ce) (q (ReplayFast.packedGroup 6 0xa9c0d681c920a62c8483186c30c7e14a4474815d01e634448278cd116560c7c3948f8110e2208c40385a10f5d0f7e37b81df016e0c243f3828d07be048c61d9053046e0a921efc6f703be02dc18487e70eca0a341ef8801854a074c1228b208f932cac39443df8dee077c184828d054a0a9c0e4860320a62c84223844102421b0c22283df0a2e1f2447043df8dee077c09084a11ebe14444a483de8fcf02dc6ea80b70fce1d0459147e78dee077c05b87e70dc216542cb876d851a0c24400834719e601dc3b648019642197460247e78eca1bdc0ef80b70fce067e112828d061233447b182f5023a29241528fbf033d1f9e37b81df0ece02da3e4cd170abd1d9e14683090ece0a923b6c07506911d9e146876703a609147df8cf28ecf0c2414681c9054e384c59086c30cba301457684a11ebe3bf41a447658dee077c08a80b68cc7198c65846818106269a301c30700ca047482945b19dca218223dcf7d105a2fc2192cf7d127d0bee2c48659083e30c215ac28d060e346c15381cf018e019208ac11504aa0c245908ae30cd219ac08e8a5b15da388410f834902d201f41c342558cae2c8206dc5bb014616da05bc6f703be02dc08a80db13e202dc37b81df04aa0a6e38789ea84ab195c68181631246362206dc0db0b62261206dc6f703be02dc06d824f8cde32dc08a8255144e2cac2c48657049d095608a866f0b3619c433c8cc506de1624127c24f0c6a18dc7cb821d044a29b206dc0b70dee077c06d8254812f18f47ba809684ab26bc08a89bb0e1e14b44da824f1ab2269a127c6570b12180c0eed0010b69036e06d81dc832f388c11440db816e1bdc0ef81150566036c4388c8d1319053e23e86d30d7d036e05b86f703be201c0a789af12ee04544dd852d197e2e1426083b901b60ad44ae40db934e180c06c80db128a32dc127414f816e053c0cb82b3131a1ad46068f4f100e26042968b8512f2180c26083b9197e03645d7824f807e140c66e8e09081e24341d4807d091d077637b8a5303bd076e1e085c0829f02dc159814e832f1bdc0ef8115016d053e65b8988829b154419f873c826306640f940218042292a08ac7411aed02de3408767016e241c4638883130a25f44bd898112ee260c4c4898d1b2214b46308115103a38ac192411587820f0c4418907022902de05b82b3136102de7fb86810ece1bdc0ef82db056626cc4d589bb135e222c467890f136e33ec29687e712ba06dc0ed881d109221c423d8729049e19340a680b70a4636e42b5880102620a6a0a6c1b70a5a31841e083c30f0e1e343c287c905f6053451d909903ba09544178837032e1efc6cc8764829b053c0a68cbf101220345358bff188d093e61186bb0d7a208c415824f04ea2d143bc8cbf1b72053c69741db8a5a31841e083c3104e1fec4038c0d1c6237c46db8db9197e42640ed87891476037c3b647e7856626cc34089b70ece26ec837870f136a1f9c67747c18a4614c60ba856a85371f0414d4115900e303408a8cbe82ef207442486bf04e60d442998531147605dc369435190e2212440e83510ad9248e20f909b124525263078e4692473b9443548f982e615b21a8c72906a21afa440c2c712e520961df89248fef2bfc5668db68fcf183c0ae90d68ecf1d9c3d6c9b10566260a3b3c6f703be1d0438c87970c7e1ba43408767122a26144be897b12ee26243d68e1112b11eb64c289151262339c4bc47678dee077c3a087190f2e18fc3408767056626cc4d589b7136a1eb44ae87f310462ab415747ad936626dc4da86711262269c3a087ac8f670b1c4b647ad8dd2339a3bbc02f005600b43bb47678e8227644ee89db0ce21eb480c88490d761d9c82047ad981a27444ed8b7b0ce226f480c876799d638020cac4750ce228ec69787ad0f6602dc5948db90ece10c43fb8621155a065453046b38d660a5409188808efb0cf419f808c8d97109c82846b38d46088c4128595084e18f2342cb3b0b8235c41e08396864b31841e1881d109221c423d8325064e1e445bf87848d031bdc0ef86098ea233d22c2c5950d6510e621c858512e910e621c85858a7214fc3a98b231bbd10e629c853f1b2d077e0ef89a3129210e40ef8585134510e60ef89a3087225222c0c1cd19460832244c65720ee418486d443983be26e4244898b13be3af421c8a09144a16040f385ad057625c430389cd18da184c5108657215516064d190db1f4d096e30989cc841b0844106825b03e510e60ef84891316277c4d18ebd141227bc509871314421a042948581137218a451289b9143610e405682bd12aa031c5248609007e27341df83930fce2492340c1df13be284c4f784891316268c75e8a251412286c47c89cd0e26288459189b9057a255415d89710d02153c2a88c5f0e621a1405e80c714923fbc0b188628d0b00fc3428d7905520c6c63581bf1c66107c7af8ce106aa1472342c6e505220a3c46a88630206109c0ab851c8d03277c50d858113720af44aa8a2511f2273421c803f018e2924304c72105461824108807b1c6d10e621c8291051e0cac431460986363ba4635443985520a9c0df831b18d640fc77441df8912077c84e89751b2e14e44ba86e90a9e15443a68a3d1b4e1cec3518f0886470af44a841df8912077c4ce90ad133a26143a08b230d95077e24481df12ea26544cc898f1216) (ReplayFast.packedGroup 6 0x15043a9871d0e320c341848d8908823b9446a80d5128e140455386db0dba350c28e82e105ce1aa429b800d04ae40c438682050211251e79f894710e2093a4a3c78f104e303479590391db62e4415b8946965302dc589c753100129b605b87531aed22e60c480b690df160c2da844100c92056031844114d9160e2dc82450b6915f603d807d0d9506263a9871d0e322d341868d89088a2a2c2c1857d1b5614040c443638e8221ba05bc0b70dda034c2a588150e920d8c64b8702902b02dc069854b0a72152c376874114aa200439e814d11722a642338a5a81a720546ef8b0f01a52b76134863c924f228c47389270f252ad601b803309b5205e3f68817059a208240acced01a51d7e3af8cbc871307cc10740d381a6375405b8ab50a72152406986ed0ea2205424d871d0e322e0c56e813b0a3a10ac009801507120a5c6654815902a034a14fc58d053d1b3e36782f4956b18240694945928a2574166897694b7126c7cd851e8b0b0a4c6d9448f8936134426a81f90b090dbe207840d0886123a069c36f1f2a0dbc0698711215124fe15d895a86df02dc3768cc106dd1ca680587111fe61ca249ec5a10b4618fc1c690aa90eb18142c0436f81a6377c06990b501a624f41b7853903ea14a443a86d8927b181472b436f81a614e46368529016e1bb42778dc90e0e344c1b78dde872b280450389c3172228121b7c0f303ea126c1b7855b127a27845058a27139e28541ca881d104e1f9484589250772135c0c380e710c10e5623e856d02da24fc5248717018e0e5249fc0a3215524f67ed88758fce401c78e90090e2219e44c8899b072611f460c83511dbe21d43f2864b0c9a207c31883ee86df243470a836f0fcf1c444c7436f9e3a401c804871106dd18c6043856c86df19e444388cb121626443f3899a82bb2644684895a81af015c11e40d382ba02dc376849b01a6121406b84eb022a02dc27584ef06de14a41278875103e2cac5a386310e1e28147cf8d5d0ad90dbe1b780b6822b04544f04631935224f44db40d782ba034c05b86ed0936035c52d85290a9a03ac26b83b9156a41343188b2b049e21c44398c0d18b217044d9893f142d2ad655a89e115e6045255acb2b049e21c460687090c1e170486a4a5b8936396c26a4a4ba03227724b0c40d06fe22624acc95105a625b206bc15d1e06057406980d7209a095c318ca1d1376289c4b98a23198a18c212bc2571f0d24fe50c896b0c822fc212bc70f1cb9035e0ae80d3016e1bb424d8dc90c1e045406b828d0612233415382a515fa031c0e48bf7164214a412b40d782ba034c05b8dc90c1e1bb406b476d8e4211246c440d7822a2cac265903d0a52035c159847a899726dc49e89b088f72fe44c442578c7e035a08aca1d142a282c51389cf21b2288a06bcb2b049e21cc62c870f2101034e12b80d30b1a162c371811502ba02dc27785370246126c3118ee50a92132c21580ab00c2035a12bc0d3022a057405b847b04ae1db4486c98d106f0acc4dd476d918a3e1a12bc6ed0b16126c2c68afd01ce33a412b447b8eda02da127c7c90e1e40b2069c0b709361bb43738295022a243412784ef01a60dbc2a6818f106e24fc525436f89d6421a127c90d016e126c37686e7052a0a4c0ae89610a52126c37686e7052a0a4c57e81150b36292c31f8959143a26ec513897306de093c23d495996563e1c7f28c1910e631645f882b312b1292e4918a3d9ee61c844b1c41b1b112586376849b15fa13444a4c3810a2d243605b849b0dda1b9c14a81150c0a1db427784eb01a62434843854d031e248c49fcae3061a3a92491c5b50e420e8c6c4490d8086181414a8293006a01dc11e476d8dda344a2c2c0930a3d057605b86ed09360574146855b0b0a1db2416c24503ad1b5612f820e8cb3111c1db415d816e057432c86e3105a048c4148ae705ea39c436a482d8b2e165441646598dda126c3738659106f0a54149882d8fda1d9e15d886682bb02dc3b3815c901b183c381415d82ba20063cb871882bb02dc0ae86ed0936200437185950b2e20342758afd024620a461d86d505e2088c2a683489053362420f8ee4901b02dc0ae88010b2a010c01385970b2a1b8c24d880d02462b9c1f1882918761b541788259046a153477382069053362438b908e901b1bb457e803500ee1c0411e48018dda126c37382930eca1c042758043041a09640ea805f0cbe3f1c78b8c07084a419c10747e7872611f476f864b0c9a05dc3fd87e507de00f441484a68ecf13bc376849b0e12183c3b28ccb0b0a165c57e80e70246135c57383b28ecb126c149829515fa196621381631c4e29220aec15d0863195c6d042fb9a2231ca110c74d169902de05b86f719da077a0cfcd210e1e22ba0aec15d0b12196420f82fb1eea08820aec659213502de37b81df016e0f7c0ae89f10536057405b86f703be375412a819f0ece1654218419f84aa37542cb819e886321ac251876c82bb02dc6ea815c882b10542188ab482bb1bdc0ef80b702ba0f7e1848be682bb05743f386f703be02dc1848f6316420f7c31f8a1d1376289c4b98cc51c210f7e3b2815d016e1bdc0ef83091ec62e5c3f3904d051a2c8431f82a5035a066c668831f17b20f7a0aec7650dee077c05b828d0612057440043df8a5a1f220aec7e70eca0f7c2cc86f703be02dc184828d054a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0e3a987028ecb01ec03a8295032d075e676860903ad1ade234846d0bb9075e06a80b70dd61adc0eb8765002a0a4c5e58ccb0a222d2c03d81691ff21abc0f68e4117fd1d9605b86eb03ae03543b284a10936403458988e08ecb02dc37581d70d6e1d9403d812100ea2bbc3578a3f147a0e4251fc6b70eca02dc37581d700ea20b451ec3810f51246651f89da8ecb02dc37586e703ae035448c8a3d162620042af87010ec928f605b80d50dd6075c3738919201a3e645d0855f1d5a3ec456b8a3d05e62e7c6c44a3d816e1bac0eb8513147a0e2c5fcc44720512e863a9871d1b12143c5cfc41b0a3924663758a69123229043a983810e3a143c28e4b4b8dd6003410f82f70d1609ac2fb83db06f92b5e13082651b2924662af8ead1481065e0cb82f68d6f035405b86eb00fe408c234846d0bba17e448c807f00fa1b947ba85110d6d03560c480d49533260c15b894c918b263415b895681ab182406a4191884a1a7454f40d599da064477d80d48d5312842518a688d1729040378a990bbd03563548191016e1bac0eb8ad7002a0a4c6658b4b121a1a2c2fc85f7008a0f6c1298d95066a04840b2815b03420bd418683091b12035428d88c515151a2e0c880b715ae2d2c48686eb0bbe01bc19a81210d15243613586ae8d1702dc0c88ad705262d2c0d082f506121a2c4864b4b85262fd4112872105ea04745244ad78dd6075c56b84a11ebe403403a8b0f06912b5e37586e705d214620ebc4a3204d064630481d681db03b40c8816a94d300d401b85e294b7145c28c812114820e0401b41d799da075a51fca05143e2e7c50748b987aa28fa442c28d15351aa631180b70dc216442c9858f0b0e1aa443085f9175d0ed61498bca84ab003c0068ab483af02dc0eb849b0c461464375825504bf16442c98ab484ab1bac37382931d5a3e6a0ebc0b703ae09542c885930c4601e212ac1d7016e1bac03f807d04be17dc03984610d3a19bc1e882550c46117403c80b9181e0ed42238b210d16289c53489ba8d171c3c4c3846f856626d212fc1d704be117603f807d0942415428b425f816e075c52d862304aa221403c802708de1174231876d0a36097c1848f631171097e03e8ca9031a339434585f90bb2011456b871d0e02043412f468b8dd614e466f87170e0911be31181d700f2095405b80b91696075c03e8623016e296c442807901e22e8405c804504aa11bc2e984670a360474672818d15ae1a2c38e4ad786160b9c56b446f83ae01f431180b700f203c45d080b9008a365466f8d89061a10640c680d508de111438c88c58e0204144628976974302dc31181d700f202e40228255004e01f437585391716177466f851b08c203c4184830d0eda33940c68717174129a64c68a2312e6386c50a4a5b8c461a741958a6900f120b62f185dd04d21aba12bc6eb0bf207ac2f141d784aa095c0eb86a9816e163c2c985910dc2188c28b8fa510c200dc4888c0e8d171c04082825e8a2b3e1c4dd41d784ae095405b86eb0c462a2428a85f714b61b94250900d03da1abc10b868b05de0c2c66881d683db177c0f681a12056321228ac0b70dd62a24311825704aa0f8c5fc86e509420f6c013900d17fe1abc35482170d1614543b68cd110592ffe3758d9504a606848154bf9808a188c05b86eb0dce0d1428c8a5b051a1c0408e835501aa042412f4bd9913e19cc864425f928e1c3c44f4257816e17e412b825f0dc216442c9858f175f188c28b8fa5006e00c4488840a84bf02dc12b85f90dd6188c5448a5b0942403405c81e90bbe1abc12f8bae92ef33bc4bb4baf8e120fe61fc820e94b71b9c28b851914b62212544ca890dca3bc432e841f0e4240dc28d4a898dce3834544865f0e41095e12a80b704ae188c430c5930b220244430801710ca21a43f88c45107d095e12b80b6973f24944e442578bf21bac31182570942145c28c8a5b87020484520c5e30f8e177212bc5f90dd60f6c05c825684ab02dc37585870bd6095424d829f0dce0a5455a8ead0bc6177452d8bc303d6119c21386ae9247128400a832b1f490ea62c383db173e2a8a12ac0b70bd6161c375825500fa01fc29c8b8b12460f446d18461175e303c31183a91482362466f4baf83d23dda5c5c46708c61772491c6230a2e128482e90d28a73177c23585e284ab02dc2f5858704aa14e42f5858703bb2e5c08e8ae303b914e632b8d03206a16d212ac0b70bd6161c3758539124609545c549238b0e188c5cb811d15c616dc2da89231ee22e7e82e85e2972f146c1c3843f21652e2e32b8bb7215e16d229cc0b70bd6161c3758ecd0c46095c831866b1245095e1ed80350bc502de29c80b70a7e095a5bfc51f02460ba456986e68a7302dc020853b04af062429c4041816e1bdc02080b71a0e02dc12b875316912d2e18488b89673106c224443980f601fc7af81c11a09095e21c80b7167202dc21c8753100233ac12b8d84967313f43a9871d061a36242418df69653162c2c68076963f29b403b4ad38b16163403c4a4194820e7c03c4a6d852a2c7a11ec23d03e6070466f8e37042110e605b86f7087201024a3cad3141d10e621c8d69016d22e614682ef18e60a92354c21720be146229bc6dd0a31085e311821f042e418c03b4439816e1bdc29b8041808210e229bc0b71a0e22e42948b291e4229b405b853d07ba) (ReplayFast.packedGroup 6 0x1dc81d8c8481af1bbc24a836311c2035c349873f067e208664285170c461d9a0ebc6ef0b22075a06bc3630dde1fb406b88e1092a2b6428b8623024241543b3842b0e8a2a2a3b3c6ef0ecd1fb624a8587053e160c37390630ef70a5453440d786c623843778111092a3acc850851900ba145c31190590e8e142c090810120aa035c3b3cb8b0b26180206bc6ef03da3214446808d1b4e035c42887ed002d1cde0bf836686c71bbc2a7855103da15dc1b186930e861d9a2bbc53f0aa2153c37781110b0e160c2dc8be5148215dc0e88cb7153a07ac760436386c61b2e3a38b4c86c74284088853f0a16125482c86ef0a9e15440f6853f0222125425d80bf02020d8c3b387370daa20821b1cc6d0dde1cc464280770b222bec2ef876d03d618fc78983631a7626e21b1c36314260b544b443638d9609e40d2897084f309e41b18849179a273416789788d9728244c082cf12cd0d8e41385a11a7206dc4c541118dd2044427b8be117f1044637481110a962a941b18c4c87233e3c28b411197f22e8437484950222163c34d86cb0722153c2a88c5b00e23dc456b8d55180a18da1c8c69b0b1e1ba466c8c2d06560f6c1ad85dd0ef6099c1c84c5b82221b2c5fc849514e61a6c2c786e90a9e154457780710976302c04e8c5a8d972fe424a8a730d36163c37485850d660a5465a88a5196e1b2a5f2c54f0aa22c7a54bc1eb0bc1221604682bd1c5920865f2873b0fe2405441047eda0261fb23b3ccb319090c161468dd3060a08dc17a411197f21ba424a87670222161c2f583a50dce3b640538a69034614e47b885e28223221424a87671bd62fe463f87a909f6010c5d083b51f4a3de40888f71152d31fe3748c7e952f12545fc83b51bd62e843748ee5152e1a9c19e807717ca1c044684c2d8d4a39da51ec59107b51d9e3b388858e82323a3b3cbf917421ba424a83b50ece161c2f584af0dce221438284fb052a358465e87490e62010c76086010aa207ac06b476799821d9c5d08bf90086153c2a8811117f22e8451e8a978aa2153c716808d05a62f8a088c6e90bf2016c38287490e62035c0f581110bc216446f4476797f21d9c3498a968ecf337c24a8bf9076a2e846748885114216443b38c2c99d31d045fc88e117421ba45d7814d1a921ce47ad8623111a003c0468be31b4e19bc4288e1b002d337e5fc8bef8dd217e45f740ed824203b2660c4fb2141325e64b8ec286df38941b74cbd892a378a65bc54f0aa2003a5fcc74117f132d624a854f0d42109463d851f0b2a37ca658c00b001e00c264bc18d027a12da646c2bb17c523660098015052e236236ac0d70f8e1b5243ccd73068201bc43c44b9817e12e2623c4fb092a3aea5fccbf9188b20046474c239bd618e4602cdeb035e18f25fccbf90a9e3aca340c9b70d0226d25fcc6e917f215cc35687390aa230140058bfe98330af44a64c0f835e028a5fcc6e917f21cec19e8c8e97f32fe4602c4fb000b00148504bf984ca09ac5fc8bff892a089c38e80051c5212ea5fcca6d191d203627b880c97b31254592805c8d0326cc4d7868113552ebe2a78b0c97431d341108bac973f19bc59d4b4b8d3e39d258fc3db1481290e3758a4292531d4c4944afb97160e045204a3f816e2fe405144c995f622721efc69f0c7900d601b803500ee29a42f0858f0d5d062605b86eb01aa06243a0814c8313035405b86eb031217c43a48cb50b521a4c64241898312088406a418981aa02dc37584c90a96153c1ef85f715de28fc0c44aef802a00341ed86a706f9062606a84c9016e0f7c2fb85f90bd6153c0c48a3d001e173402b8d31011a22348668be3002e00dc23e835b10a2292e3208b911c32322a1efc0d50992153c05b86eb03da0f7c51fc00b147b0cf4430c7411a4507b62c98293001a3d6c35381ec87bf0354264854f016e1bac1ef858714d21aa45208885001e2a741bc85df03d635821efc0d50992153c0c480b70dd60f7c3a0886112b30cf46914861801e17346988c85111a433400b8a690cde431c04843df81aa13242a780b70dd618240078a69006e00c44b0850307be412c41046098d4e01dc1e688d08993035405b88e112b2132443086090019218605b85f70bd6035443085c914a921860c48959016e035447086eb10c2003c2e680711a62223486680170cde1a6c863885092b302dc06a88e10c12002a470c33d155d1326264800d10c302dc06a86098d4a2952082c11d19ca063408244c98312035405b86eb09921b842c8858f0b0e024400b8865006e00d4434807700f222342f0866f218e2ebc41f44c994d2075c3458aaf001d075e35283d50bb9062606a853f0311035605b80d503ae16442c9858f099204840b487648993182467680b7099217dc0eb858711c22184091858f0b261b8c06a8a3d11d21b3c05b85f703ae161c43085cb0bf2163c37086eb061236247728a8b0e02135c073889f147e35f45ec8958947f292c265870f12b1238606a853d016e075c37188e10246002c36787531b1224365458ee491c3164c2c890210121132605b80d50dd6238448684690abe1324384490d816e075c2c785930b221b8c06a890d00fe01e40918a3d8692065a470c0b703ae163c2c9859101aa14ec29e88e107b6243651e806f121a178251eca3d190a178403b826114d928f67ae8265163d238605b86eb09fa)) (q (ReplayFast.packedGroup 6 0x1cb414f8599071a35bc1d28ee510a2005c432886b107e34544054599892a0174259850b019202fc57186310eda213c03b8513032d035e06b8551013a166476c84010fda1cb438c871d044e1fd66548dfe8fdb3094364ce8f1e2a23f22ccc0d70a7e152c04e8111092a10042e44577848e433a200c7471759035e088809d0a9614fc06b872d0802125482c8b4d05db28b42a140d78222027417680d70aee1b241bf8599043e06bc6688abd1fa91b2604e811105da14fc2a585510a9e125402e84b30a16040482c86110d921cec5a6866f0daa2b5a364c7470b9306742a145778aa2153c65b800d0b31150e5108a251426190412f419da0b228b206bc111013a0bb40ce873101ae1006648871c81af044404e80d705db15442a7854b1ef60cf47ad8c5f011e3a240058dd12199067606b8ed9023a35bc772838d022202742a5853f092a1b9c427886d05da32dc1d0863f0cda090413681d9033a097e4e689ef1442282451280831435067637c885510b62bfc535859f141a28445308a0e830b43340068dd081af02742a5854f07ba14fc08884950dce017485084850a16213c0648cb70716144c20d8a8700c9027604e80d7030a152c0ce8cd90b1e1bbc24a8a470a32334c0b085ad0d15067606b809d0a96061424a8542830b1a6c2c7854b11c231ec5318e8081af02740c2825f01ae1bbc2a58587092a1b9c28b85191ea6067405387df1d5a3ca206bc6ef0b0e1254373854b053e0a5455a83a501ae1fb212fc185013a097c5de86ef0b0e1254373854b0a2e14645ec8cd302c2029c74085ad0ecd097e06b8400830b061404e854b0dde125428b85191bd61f7c751815f04be2b6c26a83d7006e138c24a86e7051e32f20c2c09d030a152c377849508021a94311825f0dde146452d812103d910062a588e1092a298c4104185813a152c37784950a2e14646f580d7030a174479487f4830b152c51e40d7892a152c28c851711c2258a04ec495030a027429f8ad9148e0cac66c816107b601bc1ad409d8802061406b809d19b20cac34d858f0dde12545238cd307b616b42ee409d830a1254539869b0b1e035c377854f0aa215dc46083db04a616b404e805c8803061406b84950802150e7ec8cd319b112d619d80708803061434d858f01ae1bbc088854f0aa21dec20085430b9212d45f245c98d36163c2e4842707b60d6c03782611cfa1b2431b45c98b1e0f7c46e82631cf910062a78551030a163c34d877b01ae04442e486ef080229022e4c3db06f222e48504185830a2e845fc85870b92061406b86ef022212547c9851717c22e2c64a4bf9830a2e84088818501ae125428b8deb20b2125428b8deb0a321bbc61f8eb30e8e01743ef90d1013601f4031842b002a164462e4ad79e2634f45108a1312e226e470d898a8b9317242d686ef092a161c373818501ae044428b8519014e334c3ef873f033a01d45d08ad6833b00540ce9005088216ea5f0c4950a3241643ef81191f752f6624a851700fe01ec64a87de8b9333540c28ba10b9128f63778a3c97431d147594a3d99a61cfa2e4c111092a061428b8deb20b2146406b86ef1d6601743a387f519a6026c868807d0e7e018c2e48c9d0855061666a8184896b011424a80130b222bec4688c0b0a3a0de425a812506aa142c09b81028f9b1bbc35381eb0bbe28f42f045778dde153c2a88aef0b0e15dc1d28be4830b1f34377854f0aa22bbc0c2859117b214fc2a8854f0b9a4334642800b002e214423e8ba097b3044429f80d71fc2142c2a781850b220f6c3e686ef0aa22bbc35380770b4a178405f81eb17b201141aa811b1c6906163e685510a9e035c377849517ca290457d837903091f36088853f0dde153c2a88aef092a1f3462f8cb70b9a4334005801710a211f45d0877b181e416480b4ba788821c825d0c11118be153c2a8866f0e62052476b888c829319040a447cd8dde153c2a88aef0a7e035c0888ba10b22161c6078ba700ee1f3402e4ba18dde153c2a88aef0a7e035c08884951fc21b9c45c81f10c362b5c26e809d014e2f6256bc013074a416414b48b9892a37a41bc83810309035e37780d70b1e1a6c359877b18f6336419f80708ef71bbc2a7855100e1035e6b680d687db16441c5851d0bb20bb413640d781ae1bbc24a83ed0ef6161c14f86ef092a1b9c14a88e10a2e14643008121001e22e23bdc3ed092a3f643bd49638c46048482a88b88ef71dec1f680d7092a145c28c862311731bbc4278a310b26172482d873f08823bca427c29309b91dee1f688e1092a164445c800f0d27048428c43ed8dde12542a7855115de0fb42c386e7052a1a4c65b84dc8d271bbc1f68587092a1b9c14a81110a7e15442a78aef18da01dc1d2805d0966142c064863195c61c844b1876c87db153c06b81110c360fb47c180a3181e39940f88cb687db044429f85510a9e12541f68c5f20b213a21f6c1110dde15442a78aef0a7e12541f6807702462f643e684b287db044429f8495067a416406b861b03d61a9c0fa8c6d0a521bbc2c881f107720e0428e85a50dce1db4176863f04da09bc13e866d085e28b41b1c9cd144228245128a131372262c23e8bcd1092213c41387e5103e192431883ec81af1bbc24a80d70d260d8c7ec46938b0e0e9414f877b0dcd0d8e06b86ef0a9e15446b781ed1ee229042c881af1dca) (q (ReplayFast.packedGroup 6 0x1dec45283f11021033e067809d00461254523832b0a2e146420f8843037a415c8448065110a20843ef8075051e070c8224821822204844108c66910b01ec35981249087033c442432585720b144a040cf813a008c08884952142017427c80cf1816107c192905714924252192ceab060f28b47ab40cf819e200206bc53f1741027608883071f52008c42183ab013a0c1c19283a701ad230614882a681af3d2424a85190a2e3f4c06b48b9983226c22c1c5ed0b0e160a442c02310d712545d28cbc860f0c9404e83070046044424a883f037a3d5a183c3250046210c1d38307051a027424a883f164240bc1228a2e8d8f0cf43634865842e33e2421c09d064a008c51a883f1bf118c6338824d042a1882192c09d064a04444c5883f1d2d100619f81211c450c96318809d813a1004192809d092a008c6ce84f90222255415b898a864b0274200832490430b1471644518b0e28c2200c023092a367427c83ab211215442a78f9315d62ca44424325a0360272113c325129d0276113809c81af4254654866d18de100204ec0d7013a04440118a3512aa044457282bd1371035e06b82279ade008c1d3839d0222027451090490aa2153c77288631b12087a06bc09d0222262c01190a101ae13e43a38955059226e2003c451000d035e11387190e3a035c123866c90231bbc10d8b788f7f1bbc2ef4773801a16665b0871310a1100684a8c6b18ed027624a80230b3202742008f2c8d9310dc21985688bbf17ec0f586090b26177a31cc3cd0715166604e80230b32347c2008df88b932e0c3904599813a15442cc86c91db116767478f148b33008c02e8e9b02823c5204ec5510a9e152c2948023092a027465b800b001a3a24446801710a2190437c885510a62bfc5a288f10b3206f45fd8e2c8b330e342a8854f001632dc0118495109e017474d80610b310be6518821b8b22164c03b409d813a008c55e8b210e42362418683a71d36347c6fc41e38bf6082204ec023092a32a404e81bd15ca37e20cec67114c21af411781e2813b15442a78023013a035c2158d891dca087c03b40d7892a0e9c2208bd50a390276009839d1d35008e0118bdf0ee6044431c85c9013a035c0f38023092a067410d832b0a2e146420f8119023e019432d818510c5086e04e81110c72286c509819d00fa27345128a0908fa035c01184950a2e1ae47ec89ef20b20efc4c5821b0cde18945d18b3b105e20d43df87e900ba1c841f380ad05f2167210dc0230c72035c1958111092a146408f88630b2e145c20f811900ca086c603419d813a172406b81e7033a008a31cc6390ee7035c5d0463981ae008c04e84950c7217240f387730de2156c24a8ffd03391dfe08f851e8ee7044401180d70c72172404e81e7092a436c7ec90588d730cac28c83b302be2b02321cb3b13c918e606b8631907e28b22e4c0d70046149e70781f98cbe407a0cec4950fbe3f641d68ea9176d035e0118eab19aa04442a5853f013a153c1ee85290046035c4e68c5f1412286c4f78a250d661a8c1df847d0d720f9c1c6849500ba42840c38c0b0a16107c05f80c900ee29247fd40d78046125406b8ed70e321c74524813b028214746f5805c81af14fc63681110a9602742a8854f0a52008c30e8495094a1c9439880cf145a41641c6819d1bd6035c60586f910aa2bfc0fc89c50b3e24f431f81ad1d9e18d20fcc6f910b62d44042885d103e215457f8bd3112e236c4f289ab1d1227b44f38c11049611f42cf893d1a3a0f9c2b68233077a1dca06bc8eb125626cc4e389e914062864047824b01ad06762d690da81af11f460a86f910b6217462c8b51103e0f9c6da856d077605cc3b888111086149c3448dd6819f1cb439887350aa212543598a4d0b0a32dc26e86e71de231d432e86391d921472011c0d71742033c06b809d0222125475987430a3220fc28b89b903f220844e68a1b144a28843388a0908fa24dc47b849513de097c1df8b7b0c8a190c5968835181a1fa440f884907ce3714684838d04e6021c82c805d0ada008c6d8852f01e61dfa067ccd5019d06162c681c50b6d033e04e849501ae145c0fc85191042035c41f8111019e125406b85190a2e02740c281e7033a18c47a98c9500fa321c21f86db0dbe0bbc08d8f65145a071c82242ef95c6019439082430b6d06766f585c8830b035c7598111019e125428c8517013a188c08e812120aa213c17381850e5e0b843738721035e06720c2d05505de362420c808f030a3a22173c2e714ba1c82067c0d7019e20fe3a38eb290431bc481e84db09c6024a067ccd500fe125406b8517192a01ec28c809d00ba42843ef813901360cf410b8cd1019e138c78c48198df2216c5a8808510ba207c62c885515fe229c47589c7142e280c50c8a0d08fa190460a8db502921b042b68d1d0cea202e0b986d281af335406b47ed81960ab2318c49520b201742598c0b0a16032405f886f0b16163474c45998a9e04740a0851d0d9e32dc215421f8526003410f8f5b05dd035e2cc80d70222152c29f809d1fc23e4c2858631071a1fb44e689ef144228245128d1514351fb6088854b0a7e035c2cc8f931fc2142c318838d013a39643898a1713d627245028d5d103118c624a905900ba302c06480bf1f762b8c2c5858d0e422e0c82d459981ae14fc636854b013a044424a8ed70e6a) (ReplayFast.packedGroup 6 0x4029878d0fde1edc10a8006803300647e040d7810a27aa010c615132500662a580190a521be442d885310ba29ac5a2881f07f6035c4418915130a00844be40d78f32152c0d180190a52035c37c885d103e0fec4298b4510b629ac42a8acd15d2130426182cb006300c44d940d7804614a437c885d103e0fec4298b4510b629ac2a5889313a2035c4ec41a3859626aa09fc9b70566262206bc4c1098600c66f78a60803f054c0d986f910aa2bfc320801f0c8e19245d882db10a62d1441c8acd1bea130426180b114a636e43c5878501be1e943f584ad042a19d4003401980623ea401880190a96035a082c7131341035e29486a705c61be44298b451a7a17ec0f585e107721304042c713132900c600c80d7010a262c4dc82c7067a1a9c37789710bf6177c0f58a6d046a00c206bc33d02221bbc2a8854f0bda07b4304829508a102167e085290a961be442e881f07f61a9c00c8105010a035c171412f8bf62a5a06bc0230a52152c09785230df2214c5a2885515fe0cf435386ef0aa2153c06b81ed0c12025453682610bc20ee409f84c11e0104fe26081bc810b214c5a2885515fe279404285fb03d613041dc85e0825f26a4165897a820b008c294854b0df2217440f83fb10a62d1442a8acd067a1bbc35380190aa2153c16f810503da182404a8a6d04c217841dc813f034615ac09784c113d504be25484c1025e06f646d897d13ce1e2c0a941a391c628145008981203a054a09fc853168a13044e841058032035e2fd8d3c810b281450089810fe6259a00cc0230a9614a400c808503be1be44298b451605029e4e58b8d142102162a7854b0dde15445778f5f0d4e006405380850e6a099c06b85ef0b0e1c7476286e70a1e0f6c1c0851c81af1c743fa8718814f1a9c2a7854b0dde154457787cd014e161c2ee8f711ac1029e2a5854f0f9a154401180450a0a029c7618f40814f063409f8f14810b153c2a586ef0aa22bbc7af8019010a16b42c38fbb0dce018414b8013014e2f6a042c54f0a961bbc2a88aef1ebe1a9c00c80230c3607ac04280d703d61b9c10d85910e422e0c215851d02360c7413e823881af186c0f586a7195238cc06b826d047608b206bc61b0a0a08147618306810b1b8c2f383db0702004c28e859d045500662a580190e621a9c04240078c42001c2cf40198a960064377872d010b1c7438c830d15c60bb200cc33d0222008c2a5854f0032035c0428013024629b4772842b164a110424285bd037a21ea042c33d01ae0444042810482231b942888a931ebd02162a580d70a9e0cf439d8c6d0046154429486e31652150c37c885510b6214c42e8aff10722d445358b45103e04940428f311e563c6c3d78819034638ac0888d890e2e082c3b68b390a262a4c03b420b86fe009a088cb190c92191c3c287eb0f4a0b6c390821f0c7e01dc2cf85a1171a0dcc0d989bf139610543184105820a1474373854b052601dc20d8da10c7e0442082c54b0a9e0f740118513023a1b9c14982e500ee1c841c58ae30cb1035e00c833d0a9e152c06b801314da0f6c13085e081af153c2a5855115de3d7c00c87cd008a008c282807704362bec28e80f1020a3d0200cc0190dde1cb46bb8610803315442a7854b00322bbc14986110c3210e4542401998da008c2a585291ebe035c0518da1085e2ce403b82950dce006430c81bd83ea3c644e68a21144a28244dc861313bd068e4e889dd137a2dec4ec418f9406270c5c289e48033161c5168937139a28845128a091372284c4ef847d172219041c9882b15fe1fa440f884707de15b400c86c0824b0e544ea40d7867a1cec38b80d7024633f206bc33d0e761c5c7af802300ee049457180d70c22018c54382410d8e0edc28983ec824b18fc19e854b195204742d3851d05e60e0413085e7022328b412f40d78c7e152c0118505067a15442948ae300ca186c30890cf085e111c0fa821b05f20e2c07883ed077209bc1028f2706c5033e03d807f0dde33642c7868a8047335401140a9807e082a04ec5f30c2d00c6104825904d9008e06b809d0046033c1d380310152049400884951ffa0442092c023019e00c41d3839d013a42546358a49004a033414782a6815300c401180cf074e027424a854b0a9e15440548291018a002c3518d1f01de02ac289811b00ca34cc12382451851044606280231d5642546358d1f031e0d5c52440a98062008c06783a7073a027424a909516460094396855a80630274018802302223aac68f83068063044401180cf006206f41d3839d013a12547598519107e0494090811900ea079c0328a490b2e1c847f4823f04861cac37381a3015208247a040a9892a146474b80a8824b12540188519019e008c1d383ab071a02740888125080604ec390863f07fe262c3ef8a1287ff1be442a8aff0b3e2a62092c06503f204920dec023074e0e741d5809d092a1bbc66c858f0d36291c7b0868b1bfa094a018c1110046027406783ab0aa2153c1c684951d5600c43bd81bd096e0ffc40886a30daa323404641bd9c5222e4390863f037920461ce83ab071a28b44c58a1310c63fbc31f87df97523be23bdc111019e00c404e8eab00460eac1c680a30c7e22e40decb891ead00c6011809d073a06f42a8854f0a9613e42018a490e32028c398836f1fde00c20dec5510a9e1bbc2c7869b04a6)))) (q (q (ReplayFast.packedGroup 6 0x29ac42a8acd049608144d789ab119e222c4db89b31362130426183c3031d07560f1801b03a9082e32b848c83ab008c29480190d66152c0ef86f910ba207c1fd8853168a216c5358855159a1a8c12581d5005e08144d789ab111626dc4d984c3078628b424489b11d4e34fc524812d03610816011854b00321acc0f8c2bf03bd075601185290a96006435981df0df2214c5a281d483c70064359854b0046006c0d181de803700645ef801b144a00644dc8a090046277c2a5858f0dde1a8c29481e30fc20aec4b881f10772163c5a581eb1d8217ec50989251399078e5a289ef0b1e13041dc81f10c51006e00d86f883c30afc4db401b90a62d1400c854b0a52006c133835b077207562608110803700642a58e7d0036044615f89aa803700644298b450b1e1a8c29484c107720d6c0f88261180e18dc02f86570e2e2acc83d40198032152c011801b02221b2c0ef41118a9604444f580190d960212088c0190cce00643658b9b0032006c294824b013a3e4c37c8853168a130c42e881f07f613046fa8855159a2ba442d8a6b0222281450b8a0f1572063e69f81b10a46302425441118032006c3658105968a1c4c4ce83c1047102761a6802313aa276c4ee89d91f26014e33889d70df219040a9885510b62bfc62c8a6b17621af45308685045e07dc3ea827a8037169400cc54f0046006434c801b016e1ba42e787490be2099c12e8b050bc2122c1f98b728037006c2a5802300a6077c00c8ebd1459014e6b68018803700642a8854f0dde006c2f485870d162e3a00dc0191d7a1bbc00c801b013a014c0828f4d21721c4c3d98986820b1bbc550828103d6078c34c825903aa09b412287350da1006e377854b003215442a78aef1ebe006c08280230222063c0f08713128d0786022854b004614142a8854f1d86063409b813d00c2387428e8b5511a9063e4d1899b132224b45f94111935243144bd41058dde014e19e8b8e803717d43e640198032014c01181891736008c00c80b7020a26d400d88950645006e2a58023016e153c00d8e5c820b006401180b70a96153c0c481050222006401180b70bee42ea088c01b1976087c38989991336256c23e8a4a820b008c00c81890041014e01180b70dd215442a785eb0b0e1a2c430401b8bf21f3200cc0530a96008c00d81df067a044400c8105031e1cb46bb418f851a1b9c1238c7c820b14a450d80230a9627bc5128a2103be001c57f8a130c8208b42d0401b8a96014c00c80230a52041400d89e9112e246c46d89d113ca27ac4f68f2513561be442d885d18b229ac40f8c2b031e26fc4f486f910ba207c42d8a6b13d6236c44b859b2086200c0e6860703c20e3436483750b72352c04a8b2883c31fe40568bd70109063e715847d08ee37141de820a80370064082859b00a60a64011824b0a52063c4ed86f911de24bc50289b50036285a0c7c1050b36014c00c82990046092c294818f13ba24cc4798a07136e286437c801b90b6214c42e8a6b168a207c55c84c309822e1471583c10df2217440f8853168a2fec07180e114761e843e8801b0ff21b241cc418f8a96014c0f085290df2214c5a2885d103e0fec42a8acd15d2216c5358c59020a00641258205031d091e0918aec840b1be44298b450982130c42a8acd15d2216c535820507ca1be442e881f10a62d1442d8c590532280c4d98d2d1c5608ec23a86751abe1afc4b5826f039a181c42c423b8df2214c5a284c301c2038c5fd8df5098228ec3ca87a10fba006c1e38ce30ff1063e6fa84c109863cc40c780e3040a38ac4e3847707760854322868c83c3014c011852913b219c462083c307821be448b889310b6214c5358b45108904162a58053004614a437c885510b6217457f8c5914d6207c1fd810513d2225c4e889e513d627b479289ab13ce3c0486c8e2b185605246b88641071e11d435e83c504ee3a52082c0230a52014c37c885d103e0fec4298b4510b629ac42a8acd00320a64125822b15d213042618df5020a287c50289b5142e283c7158ab91a7e06c61e080e301c2078434a864d03622fa2082c019047604145088b210c7e2fa4116c1ad045908ee02980230df2214c5a2852900320a6411584c3098221545668ae910ba207c1fd885b14d608ec50682059572081211dc05300461be44298b450a52006414c822b098621545668ae910ba207c1fd885b14d62bfc0a98bb1035a0e3c11d8713047308e44ce423b845a006211ccab9102508b61468309054908ae37c885b14d6316442a8aff13aa276c4d489dd13b2275c3208153176219c4530868517e21af45f587d704ee1ec2102c3c11025014e102801900a63ea2102cf470032014c082801900a6152c042801900a6081410fc713131d081600c8053037a1be44298b450a521bbc35384c107720df47af885d103e0fec2a8854f040a161c52081f10dce16b414882530716106c84a8c6b15c616bc83d421588fa0eec5e6820b901615b2102c6f910a62d1426184c1077237d442a8acd15d2217440f885b18b22bfc35381ed1c561c4c125899b1f1a19045c88bb10c8e26441c7812f12b61e9c64581b501be34ba0f6c713133106f601181a3857e26a2029c33d051a0444576812305f1006600c8fd0800f19c463083c1078624dc4588804800328945098641143619c449b88b115fe20e427286490c8e) (ReplayFast.packedGroup 6 0x146c57682f7082610ac109842f1b9a007c0718145941228844e690c71425038e00f84cb028a1be442a885b15ea2bfc41c8c5916a204946a782050a46038a102c089040a279c45189c508fa053c29583bb08b1081610289c90c821882102c08916620e4c492814f07763c020fbc6ef00321cfc000869303e31a946338195857e0232082c58718ce02342e6800f219a2c7c00b86f908fa17bc42d8be318b2357a071c2df01c6277484b8a1081c70b7c00f8a2d019f27341c98a12803f277c4ed90410292275a00dcd310b9a003c00690cd111a21448638016800300640118001016e1a9c52a40018002006c64f8019003e0ce4721401f8002006c4f780cf0d462ef400f85890cae3d1200fc001003627bc06780191372126c64f807b032a007c5b384d11802107c276810512aa115416490951315007e0ca8019048e006c504800113de289400f89b9019e038c0f3849b004607c428b89111702104415d8971007e3d520f8c195003e006400d8a09000227bc1238a251372033c07181e70d462ef412e826707f218a20cac01b14260064504800113de327c1238a25003e26e406780e303ce008c3518bbd0656312403d807f207a0ecc2868ac101f6039c07b803310f23fbc4b8863f0cbe1c5c464827881c7284c01186a3177a099c4ef858f06b63d141dc83d30c7e27341c98c831249033e00d801f1f5100860098e54803f006c00c827d1316038c74b401b8032006c123801f1d561a8c0ca8bbd0de2126c01080cf020a1154599841f1d5d078e15f89b280431bc424d8eab0041065600c8247003e3aac000811082af2e0448881b114b2101a082c6a30e7e098c10240cf865601da010c55b1459007e00f8019004235d43a38f470036007c01080191aea1d1c3898f328043007c378849b003601ec03f801900462abc353826703c60e4428c8ac109aa3cd41dc83d30a1a04145cd80210df2216c5a880cf123104162c38ec10dce055c82340cf8df2215457f8713013b26445c8899a803f006c00080d68037006413e80e31459000600c801b048e000400f81e7013a3e4c0ca90b9131d027600f8019048e000404e89b713423aac3cf409d804612fc00d809d003e077c00c82470df2216c5a881e7000201ec03f81050d463aac4d989af136220944d38a2d000e0b0c4ae80cf1bf104160f8810515ca26d2082c4bf0046077c37c8853168a37d442a8acd15d2216c5358c59049607b45b58ab90ce237ec6158a610112076c0dd825f020a130a0f8c4bf0046077c00c9073043e0ce43a3803191221cf200fc0190036091c000809d04961acc13e80e3136626bc48788cf111626e44db89b5003e1be43388dfb0b36216c4298c5914d62d1455c8c2b03b600c412f84c281c70cf43a383030e7a1b7c432401f8df2215442d885315fe2b345358b4515d237d400f8ab914a607c44978a0f130e09b46dc84c301c613020f8c6f910aa2b34574885b14d619c45308fc903771be442d8c59011221545668aff02a6190432381930d7a07dc117827b0ed61eec6dc87ab0375007e37c8853168a37d442a8acd15d22bfc4958a17141a2614129801e832b01ec03f86a30b12195c67b8fef1ffe3a2c6578f5f0a31033e01f8878800f008c39f82390dbe24445c08427083e0f8463581b1080e142408082a68003006c00084bf004607c2000c34d013a006c12580190d6609645048a25144209f44c58001042e099419e8a6d165209f435984bf00fe033c003898a819f28840fa80cf04b5001e16389708003286c5128671126e23dc45882db14261904000852f0a5628ec3fb88471ae21aec35e82770da606546dc87791075000650d8a250ce20b6c6308001000d09f6146830910c900065668db90001097e297877114761f5c6098b4f0aca08c441e42179aee0cf403f873f0db61b7436f862310ca0c3438b830b042e40bc5fb85bb00ee066483581c10515096619e825904ca334412f426d925e281450f8a0f130e14bc6db8a3a84bf0d3451642539256285c506864704a5096619e834d00321cfc36f8865061228b2129ca17140628344c2852f0a5619246dc8792848f1a643a1831884731cfc36e85168363244475f40cf8c0e077204ec02313be006c12580cf13523aac333809c819f008c4ef834d0345006e25f824b00fe006439285bf0dde2abc47086a7187e169413382630362078c00d8239136226bc48788cf1116263c4dc89b70df2215442d8853159a31645a28d3f048e0ee41ed84c10a5e14ac0368a3b10821c4c34489b50b1e033c31b8c070bf618fc096895d0d7a09d43c3424786b642e211cc6ef0d4e0064557826711c2078c13182bf134608e47d3822d894608b211cc07f097e1bbc353807b00ee2bbc3df862883c716440f185e6845b163c102cfd7180d078e25089488363169401181a313bd006e2c38dbc8033008c2a78551003232dc02b800b001a00dc00d80b703120d6c2cc418f8bd6161c52040e381c20f0c1e080e314ce1be442d8a6b10aa2b3469f81b10cf6170a00dc0190aa2153c65b800b001a317c15f808d1d0e13a200cc0190036008c05b818f0e8239f20eac58f0bf22d2a0c7c023016e163c37486a30aa2153c2a5826704c61a2c1ad863d0bee24d200dc0191d5600645ef80190036078c0ea8589004614a400c86b30a96077c37c885d103e0fec4298b4510b6)) (q (ReplayFast.packedGroup 6 0x28b41478cca822300040038bbd00321bc473786ad093602bc1eb90a715b6106c0af8386815f002c12a4071800e126c00080190c4601c4378833f1eb6003c55a4071803200040038bbd0de239bc35680710103048445b4071923a2a74560401f8b061432003c019003e01c402c801f00e20064011800703be00042c7808113723364633816102b61a6c79c841f1fa231ac7538a490286031c7aa40818dde336434d84b4800f006400f8071000e01663508eab084a35cc11c4007800e007c7558110800f007c03880071f2616242448a2c800f007c755801f17be001c34d80710262020433786f910aa2b345748853168a216c5358c5910be2a544448f33057e243c4db89b31362016440181db0b86079453f8d3f015d001e038801f00020064003832b032206540f383e102ae162436b41578046007c00c8bdf0df2216c5a8807103ce3aac00083411e722a5415f89b7136626c441289a70586055c4ae4195803e00640038eab000201c41a08f39083e0cac2c786ef1d5628b46fc8c6b1f6a1b946bc4191803e04c675581bc800f008c038801f00322f7c7558cd90e7e000436d81e703461b5c37c885b03c62d4454a82bf136e26c441289a7000e28b2038c01f000200640388105832a025c633857d067e04c40824071803e000400c809700e23a2419f8190812f1a8404b4191832a39a439f8e890afa04c60908ff9151201d43178a6c80e3007c0c886a10cde0064000807105b6187439286f90102216c4298a6b168a04c419f81d7011d04c600c800100e20b6c30e8725037604c40ebc5cd0016003c006805911121ed42e181e50d9906ee047857d02423fe470580751c1a20a41a341958dba1b7c4008e0d0e5e33ca0c8c019020a007c00086cb012e0652098c57d02423fe4311807481af1b746864097884a2a7c7bc40718dde336434d858f067e1ce40388425032221f404b40858262216200fc0850d96007c3338b9a803f021436580d70046007c0428f930d96077c1a68c5103760ae4572898683771be442d8a6b0b8a07b409280538df2216c535868300a5051637381450a3d067611b8228810b007c011808503be06746b68a24829b05346d6419d803e008c04281df1372000400c86b5020e3a5c15e82bb131625544b8828d06120a9c05e82a5037e18020a2c12315a5041e356810518cd02160428a2d057e3af44db4085810a3d1a02cc3c300b1021600f8023020e02140d1808103da2dac092c6f910b63164338808910a62d145358ab903b629846fd8855159a2ba444481e514fe28ec26187ab04be19040a987f70339041e0888a2d06120a345198a2d05321ad400f802304561be4529885510b62b345358ae9057e26cc4d8867114c207940dd410582420cfc29b873e803f000400c86ef003e1d1c39e8b0d066e0cec04e40ed9a5e1afa053c02f0056131446d401f803e3ea400f8f8a810300bc015808111b50276005800f0ee501ce04e899e803f1bbc000801f067e01cc6bb85870e6601c47ea828d06121f0c7ba81c7054901ce00f833f000207c400c8c3f00e607845124073803230fc00f833f014e01cc3e28213145a3d1c184828d02a606b451740e3857e1df2039c6ef0002006401185fb190a01cc0eb83d1020e1b840ab8342814f007c19f8019187e000401180a70cde1a94005801a814f006461f802301c604140768023003230fc0718105014e05140118019187e029c0718105057e132a071c019187e37340118ccf014e05140118019187e029c66784cb01c60b2c4c140e3803230fc00f81250c36029c311833f003230fc37780010046006c07181ab01521b847ba81e906ee146a0d5c29308ba01e2071c6f910b6316400c8c3f00020bac17482e101c61b847ba81e90e4206ac31f81ad02a64202076ca251422272c1c98bf30ff206b40568bd6814f008c00c8c3f014e0414184828d01da273458d8a1281db00640538309051a03b4000801f067e3214311820484270afc4d8420583ae1bbc03c85930a72417451740a781da006461f8023199e029c092cfd10046000400c8c3f003e0cfc6678c85042e063428286f910aa2bfc0928205008a3b0c1094217823a188c3b3851a8427251c4a28a990c822e4413c895e840b0cfc64286ef040a041c7ba8518820f164c0834205867e32140eb86ef0246038c03c86e1020f07a429c40ed8046141400f833f003230fc000861b01da0a34184810705ea0bec15241f787261fe2083c28d023a06341528203054e3b0c361410586120a344ef89db13ba1c9c4eb40ed803230fc30d80230a0a007c19f86ef0002333c05380ed0dc21b9425084a300e203c445281e90bce0ee4231851b023a3394175818d035606b408381051fa10776159898a820b1be442d8b511232054c54c40a7944a287c37c885515fe187c05340ed8002006400f851901c70cfc09182e9015228b463340a988ba01e42c98a30803f1bbc00c873f0d4a07dc370801f015217b40ee40a9803e07dc25184a10dca1bbc00c873f0cde30fc00081f102421d942008aed05ee0bc4144819b03420c3407680e301522b5a071c5fb15ad007e0fb84a309421b9437086ef00321cfc352866f0e7a30fc0008023003e0ea42d680e302421d9417b82f103361c5c2dd40e3801a041200fc6ef00321cfc35281f70942128c372866f187e008c000801b0242) (q (ReplayFast.packedGroup 6 0x1c841d28d6f1db22b8c2d98e17023a302a00fc0011e1e0064000811f01c2007c000904d01c60004045834d0a520454595870f13b622ac477892f140a00c450b86f906060b0c632885510b6214c4b689eb15fe2b3462c8a6b159215342a48fc30b861f2404e81d9063e0cc413f80ed130e0a345768367041e2d8c07e8cc681db35c47188db90ed603b208ac001143a23ec5118a0b022a278466282c30c821be41f28c41024a054c0a4885510b611d457f8c59049a3dac35e838f045e09ec65683c481c7000400f80e3168e038c59585290e1e22ac4978a1718ca27ac83983130df21c8442a885b0c7e2bfc62c90810b3e0e346ee40e38a52000450e80e3198a24ec45a8c6513e1047e00c875b163a041c3ad8b4d1edd041e0008f66820b1d6c19040e18032041c088811f000216fc07086f30a921534097870f00620274199828d15da0414665412fa0ea047e00085bf01c215242a685291446285450589e11d22054c37c81ad10aa216c42e8aff18b2207c7b5802307a6047c4c68a151446054c0d68fbc823f191c1258641127622d41a686490fe625cc2fd827f025e216433789570d7a1f043b540e18a521be442a885310ba2bfc5668ac9168a207c1fd80e11ede1c3c18189db140a283c4f5832f0572261c1468bc716c6157c056844b0ff212a41c985230475038647d8a23142a282c4f089f11ed6054c26181ad01c2047c7de898c823f36e43c54107820e044650f80010e1e289a083c01901f6035a082c123043503ee16282b91ede1c3c4a88feb130d035e0008a2301ae2852071cf67058a36a44ab40d780021be442a8aff17620e3402e8f67058a032c4ab40af80023c3a054c5490de60f4c41640978002377a018cf6f1445008e4f0907f142900660008019003f36fc51340198a5200047a180190e1e288460e89b480333d0c3398f471441001e0a98f0c80030004003853f004602dc0c484291251001e00f80010a7e001c00c86a101ae1ce200cc01f000e000429f801900621cf405480971936023204bc34d000214fc00c80310e7a025c1a080a98002114c7398f38812f1e5c5fa872281032e344cd40718bde387a00fc071000e0204512801f003216a2040c01f000e1ad45d780010a7e025c733401f80e2007c633800701010276007800b001a2142038c0070102006400f80010a7e01c40548e671ca20272054c0010a7e006439e86cb01c6025e000853f00321cf42298467151a3c42038c0810002007c29f8baf00e2002c38e8e8f0a362a2c1c34081800214fc00c873d02c23ce4545907880e3000429f8baf00321cf436580e28063000429f8453003209ac39e401f803e00c202cc6ef0d4e1ce2018c0010a7e114c12386a71ccd007e00380010a7e0cf401840198dba000429f8344800f1d14000c023000e02dc00c874114aa3524586869b0002058400f85eb0b0e2e5a00fc0010046001c05b801914aa1a6c3a0801f1a91000602c8023000e02dc00c8a550d3619bc3a08b0d187e1ba4000800b00ae0034658818f003617dc0d885e30dc2145a02cc023000e02dc00c8a550d361d045868d490bb62a742e88161172e008c00380190e82352405b8a550d362a7400fcc3f0e321c742bb8f38800f007c00c808100b2020400f80711412001c000801918ce1bc404b8ac1214e03a40b2842712aa2ef475581571e4626e204bc09703ce319c01186f109362dd44dc80a921b6395c4c58131214502a63788b7513720ee404b8a1b18ce2f7c512802313be126c50980a90cde170441a87e9124a273409883cb12aa055c79140a998ce126c5328bbc812f319c24d8110810301c45109049003f01c450480070de2126c0008019020a1b2c51089b9012e2894040829f003e047c0578ac1143619c405484190842362482d80991876048c114830503b902a624d86f1053e02bc50d811f09a22b0403e8a251372147c5bf81450246024c5de86e3180203ec74989cd0b5a08f47708970803f001c24d86f1053e00640008071012e04140118c670c46041c0908ead10c6147c56084d120c63254074801e812f1d0c0a64081820a2884509802313be1bc424d8a25012e2b0404080a91436436433289cc8153319c24d80a91cb5025e51281051442008c4ef80971436041c86c83cf1399025e24d83d90d26319a038c0971f2601c4003801902b62f44666415b812e3e4c03880070de2006424d811f09a2056c2768df882b7001c00c849b0de201c404b811f1582000414f80af02b6039c300411f8de2126c235846316fe2ef2057c6f107b21a940f7409780e2001c3788001015e2b9c73480971d5638f2057c0af00e2001c3788019150601f4000811f17a235d45fe8bbc823f02bc038807d000e1bc424d8019023e28ac0adc6f100461434247411f80321b2c03880070de2126c08f8ac109a203dc15c8ef706120a34153411f8032126c2318516815f001c00c86f100e22ebc3a38c2d1bf202a624d83d91582039c0d580a880e301c400c80071d56000424d86f1015e047c0988df882af126c7da855b0c5a1dfc55a413181d2397a08fc11f00e2001c00c86f10002126c35c80ae823f0064000800700e2126c37880af0223299466c40718032001c000849b0de202bc038849b197101c60008007177a00643788e6f0d5a1cf43a38071093602bc08883910a322b0408f85db1d5a) (ReplayFast.packedGroup 6 0x22c019806503920a0c42c85fb0c1e05340988ae50ab9022e1e583c900df1564000855e80a700fc0108109017a032c0a480fd1d0e2d9402983cd00de00040698bf701160724106406f804200fc08480bd029203f47438d0f02fe0f24007831300de0ce41af83330e3e377a037c0211a1e00fc08480bd01fa3a1c0bf83c9001e09fc1c2838307960f3418983690e8e1d5437a8271007e008408480bd01fa3a1c687817f0792003c13f831306d21d1c6f08aed070a0e04103826904c218f46ef4053807e008408480bd0196052407e8e8706262d9426c803300ca072421d82a50f361b8c36f828310b217ec0f9826904c2099c0f3860d04921cfc01f81f304d2098403f8c07217a3084056834d10b2181c3078031022a014a019c39b081a10243068481217a1c82010c03f01f2039407d86070c1e04c404c8fcb01ce03a40a4831301fa00cc1e5849d02b620cc6008b63054a1b6c07a81c9040201941b3839b004201bc204415b81f2039407d860f026202640a480e701fa00cc1e58ae5062603a401f814d123a157413f875b213d053603f845f03e6102421d839b00c9008604c80e901ce039407d860f026203e40a48127007e05340ab815b04fe099c103843b037e0194019839b083a0f2c010838a82b724741a583cf05fa0a3417a821d044a0194019839b1a15055e07480e7093a00cc0df8c890f360d2a0a6c339123a0f3c2a9814d121220cc24e83591bce00ca0a6c55318a5052606380ed83063402037cf2f071610f422d842c8043026424e83cb01d2039407d860f026203e401f86db0dc60dfc010840908be24740378339087615742418ed0813303e401f80991d8603c407a80ec82630004045409981f6039407c803f00fa05fc68080c701320fc41fa83e1070205940a2835508922b945768a491bbd014e4e889df13b2277402989d4813305940a280fd01320e6c2048125888a2f1208ac7f913f903f60df828f06260a9207dc0e501f200fc07d807d01d205fc85b8bed01fa005445440fd81f203ec0bf8d01018e03a4072803f00fa3ae410681c905460194222872081f703e4092811501f624741e7813081f703e408a80fd01ca00fc13f8859041e06fc07d80e7079613342678ab4824b039407c803f019602f406380f502920264092840d079603c20a4c015037e328c5ab800d01e20f3c44c412581320e6c187806505060492072c0f9007e17ec49c810701ca24741e88115081e103406580bd013211841cf8961161603c2072c5fb007e24e407c80e502ca05fc03a8d01079a031c207840d088605161878cff00c903e60a2807d062603e20a2c0f709da04c607680f0820f07ac13f820e81f303dc08385fb01fa00fc49c80f9055a047c48e80e502ca01d47298367079a07ec2f1412f8902102a083c10701ee13b407c83130e8e0dac19d88c101e1041e07b810706260ab2083c0f70262041c09741318dc62d8a083c1bf026200cc27680f7007e0c4c5b186e501e2059439b8201020e3b52098c0f701d904be2768355039203dc07c830f02860192092c389023f01fc03d827f041e01bc1b34115807e3404207840d0306110c088c30f1d960192083c03f020e039c1e783cb01d200cc5ac891c820f00fc083820f10b2066407dc1f300fe01ec07d4107850e09fc083836106ca0ab47718d7f216206b45b186e505220a3446a803707020f2428b86b11a3200c44fa8f0d021b054c5cd4107807e2d8c148828f041a03c414e816502fe0daa07ec6df16c503ee1f0801301e103b61488b6281c703340308c6b054d038606684fb19020432043c7fd159a2d4440d83ef010e15ba06bc3130eaa1c6a057c7530e31028605085fc81531bac5e040a18eaa323c05b8ae1113d026e14682a71a3603341228064811312c409c8db1149242aa00fc1110032035c7598ad9092a145c07d801e80ab0b144ab401f80021d8c00f8deb214213d46fc401f800213c48468ddb192a10fc1ce8f490272026c03e807f1b12213c1738ed2803302bc088801f00322ddc044801f003202a402a8f6f0e1e212c161896c80ab02a4189852900aa000447d8a23141627844e786f910b629ac07080a10116287416185c3024a25cc0ec89f1159615342a4827f1d21028600086f910a62d1418985290b0e17b405088e913e23d7426088af07721c842ee83af15c5038600089cf144624ec14c866f198a19d433b8a1d1b5e27c411d8721025a2b8a054d075020d028600080a880ab0004050831301c23dbc14687210cd619a43018ed100a9038618983e50df2217440f83fb10b631645118a0b13c2305423e84770a4615b4390863f15c61aec3608cc50cea19dc50e80e112ae031c1618ee312e5038613788fb116a03cc0b880430f221e1413a89730bde306a050d0751ecd022600f801901c214a40718b2b0002385407686f910b63164044870f014222ac50b8dd918ca137c4f540ed88fa1be442d8c590d763dbc31f8f0a81c7161c83a849506262bac39083ad074a35bc76c85b315c63e8474387a9023a0a3c6c140e1803e00641a685290002282c0708001143a288c37c885b10a6217462c8a6b168a207c34180011446287466282c3127622d407180ed139e137c6ec40ed982a11f46e284790ada08c4099876a81c700047d189f11bb213e40cf40e18002006400f85871ece1254000831315d6))))) (q (q (q (ReplayFast.packedGroup 6 0x38e3038b16811f1ba43a7874b1202023600585451209006e5f3801a80af35cc39d846d0e79006e00d86dd0fb6373c36e8e2f001e0a9c56a80cd1f5e16fc7ca872910e230347fa8f07055e0af4113401b896e033404680c50036015c0e182a4811b019439084470965006e1ce84b2801f2d24046801b011e003c0c4809d857a252a047cb210cae006c0c48b490e8200de09789fe80372c84184801b0cd2026a00dc08f16420a34184809d01c6006c03280cd054d006e22390a1003600da092c0cd1491038e5a487510eaa08d4046828d06121c0427b82a50136010c0cd8c730cba08a4130820e813b2d2459087410eaa1d4c146830919a20bd40b082a7013638ec2208447092a145c75088e90691024625984b7088e1792047cb210612018c04d408d86121c741468309054e031c74f8189017a00d4152819b046e1d543a0808d00f608a45248b20811b0a3409386cf06922bc202bc07900ee01d400b4035851a0c2401a400f8eaa003c4d64037851a0c2415282a7114231cc06680359b4a334200dc28d06123d8c7ef82a701360314066865d1c42049c03d816104523342007c3090eaa1d4c3a8800f051a1254590863f003603fc153809b018a1974223813f096613dc340401b8eaa1d4c3a8800f164218fc24a828d006a006c07184f71142292409f868080372c843aa87411376006c6ed403596421d543a089bb1956006e0668a491f0d003e0c489ac801b1bb43a68901121206f419d85551a91002e005808d002e0afc633400b8016003c0068e87002e13a46334017837a3a4400b85cd001e0034005870f0e22027458987ce802f06f4005800d001e049400b90cd006a006c04740358dd617dc01a401b80363a442b1806f0b7e003c006800b0e1e1c443e5809d0f9e149c05b401780363a24006800b001e049400b8037011e06f40d58e90806f06f4748800d001e002c01b88690dd61c3c04884dd115900de006800b001e12943e5800101aa06ea00dc00d0016003c0928017006e015c37681d710d206c427584ef09ce433471685cd003607640c785f90fe2205c5f1819f09920274146835b03772efc3e7401b801a003c00581d7037606c427384eb0016003400781d70dda049401b8057006a063c2f0869b0cde006a0ecc00d001e002c0eb81ba8363003c376800b001a06c20ebc6ed03ad0496092875103b1049609285f103750496490800d001e002c01b8001016e0354375812483b315cc49041d789c2124c57e41bd800224820ddc0b7124106c65688afc80bf017c10e8c0683570efc5848b1482cf1bcc2678167148106a600089c0834702cc254419f872611f45808b90821b0a3c55d8ead021906665d985e2832b1b7c36d8c4e832302b406584a913c105fe0b185b082e3247c000893a82d726ec0adc001135905364038bfa82931b8425084a314d207a46ab41458fce26ea09fc28d15362f2c2c88866824b35ac6ef41179176278a08ac291022e3cda086c16709a103fe07f84e1109903fe07f810d0c0a183c2fc81151b521d4c3aa874109c2124c37681251d4232ac1c680c9017e019422383a101462bf409f812f144e282c50a89cf143a288c23e8cc50c823b7209fc5850b9104963a087530eaa138424986ed028a135c26880e701d214a409281491656093c4398c5902b604fc0b5814d0f5905ae5478980829b05345e7415b92f20acc4d3414d88f619042374149944e282c50a89cf02922872092c05f1492049405190a0824b017c5248d270aba119410c8124829311f45118cc50c821aec42488270b3e0e34750414580c637f4750412f8e1e27e2092c49311b23fb457e41159d4217e43078115024904a67ef8064824b138424986ed024903fe27084930dda20346b38d510bf203fc08a81259c062a9208ac4e10926045403e8167164e313208acbc9096d043630587511acd03fe24984b281f713ec24c84b881a7192c548408b8dd6021605b89fe80ff2c8c39083130ec5014e1a98adc8067059c0374021811600cc0328021007e17ec49c8107024a021405e8e87079a0e6c2054033804217ec0294021811600cc27684ff0a06008401f80e500fe181c1fe83f701a6044403280ff087603f4834814481a70c4c0698b631afe0a447438ba701f1034e18980bd01fe03f474380d304fe0d9c133826b04c60ccc19c8207035a04342ca8c0681a702f407e8e8701fe04c418981f301a603ec2ab81150f360a9410381290dc61b940b5835d1a85045607d807d0d62018c0d6820106ce0cd40868a49083a06a2086c0311e1a04347bf40d3817a03f474380ff00c60c4c0078127082e03e4152820101a60d9a07cc6e30dca0e2a069c31304020a841b88747069635e4829407f8626022c01984ed0a0600fc03f828304fe019404280bd01fe03f474381250736300c069840b070603e478280fb8e8e0cec1b540f985420832042c313004200fc5b18ce11afe0a440bf80d31d0d01fe189808b004200fc10780f916c6338422680850dc60a340bf807f04d209846038dde81f321640df803f041e0c4c01980ff023e07ca07ac0bd1d0d0396189828716d9034e1cd800f079204ba03fc03309da13fc042807f04d2099c037873e81332b1437c408b8042031c0c18ce0810b00fc042820e80a70724141885880670084687817f007e042405e814916ca0c4c07e8e8700a6) (ReplayFast.packedGroup 6 0x2cac44d891f13a627ec4e089f7080a27d2072c29510ad03466648042810f19e423e83931dbe19343258087094d03062d580c1067e0cf400540c18b56352469185550015027e2798e7b096e366c03dc0c300e9018e1128756806b3bb40b38fcc804b09140e940198d6e2902008c3350015001e189801100c60394003865d1492197c0c181b1018e3b441568d7f051a0a4403a80190e8e050c0128367166e05841a5812b084e0f7a012c27f040207fc083815f020500661b8836b04fe08040ff8e4f020d001e0088063004201e41898077163a1d1c0038ee3054e1134372809e800f2c743a3801100c6008403c831300ee031c05e8ae301fa01d401280190dba1b9424e814907060a942f181ad03d633c401a800680332b8c04f86df054a091486780c11c4201ec00c851680f700d4093807b05f5030660580d0813f1b9c14680c080631774749882c804b01dc18980790022018c58e87470eb6031c57180bd01fa027c03a802101d61b9425082a5035a08041b38de105e2001e01880250df228940038a1281d701dc0088021018e2b8c32c80bd01fa01d4031831301d60a9437382450baa433c1c540eb802201dc03c8b1d0e8e031c571828d004203060608fa8813f02f403a835f1f7a008410182a101d6042c28286f3013d03ae07b81651d861bcc0ab86e681a327f4060c0250df1018e37185910b2603d45b1401180222c72012cfe31ede008a008c07900ee1d6c03185fb0a1a009437980c10022004c148849f16c61b9c2e58ff081830c4c06080d1054a06fc03a8ead093a3bb2068c6f30dca0a3c75684d681831bcc18980eb02ca05641b38201054a1b94086409f893a1b9a012c74700f2018c2f7863f004a03040d6879b013d009606880630eb61d643a38079062601dc01282ad054a1b0c37285191a8a0062012c5ef048a06fc0fe802501df128c2508074804b03bc28b90cf084e18ac312822d004903be47480190b1e1b9c8118291001601d421387a881a31d1c03c80630bf6010c2f7875b0eb20c4c03b863f0dba1b7c2eb844d0baa0a9421d86c3035a06fc060851d0a3211045c090cf11d211940778065030e0342031c75b0eb21d1c03c831300ee18fc03186dd0dbe1bcc2268195054a1b0c0d68245037e030428e85190882433c474846501de019421380d18016045401240c193fa02965ae811880c71d643a3831300ee018c06080d1119a04143718291014a3ab4416807d0d6e21da082c313119a1d1c03c807716c61b0c71081048233168477541059ede015451440d18dc21b9424f8c4f16c632a406840c18626163c52481050182046415286e7037e127401241199492041409e80c10b1e2d2c3ac874700f20c4c31f86e5051e0a3415080251d5a351408385dd0cde04641b3826f1ac6212409286bd2011049635e8a26823305a465041058b1e2d2c5248313055a0a9c6bf828d0522009475681070bc605f40fd81bc80c71d1c03c831300c6163c5248b4b020a0a9c6bf828d05220094083817d0286046404f410580f2018c3a381050dca0a341508d45013d041e2c7800b15f62aa2082c0631492030409c858f00f21d1c18982a50dce06fc35480250706177431382f5013f27f469b805480c7018c3ac874700f20c4c03b809f020a161c627410598961b8c14680a5020a0e7c7b8882c820b1b943718b8b0d6e145c4fe8f6f00a9027e6548c390cd9018e03b80790cd219742228441088e018c030875b0a121d1c3ac83130c7e027c20383cd014a2d8c15286c3037e38846ef40a58dc60a3c148900c813f01e40218939020e08a404f828d1bbd027e1898b63054a1b0c06881ad05ea027c60589fd17d227d203cc6eb0bf239aa03bc0790136111c220844500ee0c4c1528e2f037e01d42c884970c720e2c259804307aa3ab405281070016041482c81118dd639aa082c75b030228e41b540a5862638bc2fc8e390a1501de0628499097501d603a8076813734ac187812880f301e404d86df05220a3c3718a690dca199c73580a5189632a4092866d022209140658104824b1b9437184410c720492082c66d05060844104804303d60f3431c85dd17161abc000842c814b0e942238ca90cda044412280cb014901e614685f50bf217bc03c838d088e026c65481111e922b947f389fc80f317e42fd81050882049203bc07900ee002a092c291051e1b9437184dd163a0e2c3ad8ead20b104162f785f90bf617d4148828d051e1b7c372830f013632a433684dd02220a0c0658043087617642e980f9024a04dc2168105003241643628ad8826f01f45a0836706d21d6c0c541258dbe1b9437180010e8e10b468b87388137049404d40a5888e0e74032804316b5026e2c78137014a075c36f8b4b0135075e62a8f3c814b1b743728499092e0aa40df8a68813704dc2c78657149200ec32e8b63055a11346bf809b0dca0a4426e80a509760e741bc8c050bc61a740fd87c702fa06f60a1816106cd04de0de81371d56292401d865d055a050c04d820106ce05841a541bd8bde1a7c0f5858f007619745b1844d0dca179c6fe84ba826f06f4005869d149200ec74e8b63026e35fc578829109ba108c68c41bd82fa29220ddc4bd0976124c28541b180c231ac1d7419f800227ea0c7c00113f904fe6058eef0a3904be01f8607039a313c651858116de1b7c148839f14d1)) (q (ReplayFast.packedGroup 6 0x1aaa03fcddf0dee0e3406c807f0d55036631f86571712266a057c5631a6e12544d087251bbe1bdc05784bb176a12dc1c6899109c61be423e899510b6214c42e852d16a22d1440f8b2f07de130c0b6803901b2040a057c4950192302c524841f01033c7c613407d857e326c4c7407388ae09443c84027932e01cc4c8899b07261294013897500fa268c05b86eb015e329c4ad85f903aa04ac0a88081133105463a982dd068a15045b04081933625d44c880af1b0206e4443890b0a420202057c99b110e242c31f864b0c9a02bc4cc8081907a1e040a8407d9322266c1c984910b3e266c325864d0331009e4cb80731322266c1c984a50d6a221c4858b23010218fc325864d02c6009c03e85630ea621fc24889a2810302044c841519322266c1c98c1703022644039899b07261c842d18975094a02dc375858f131e264423e8001134a266c1c988871216232c49681b70bf2075409586e702a218dc164866f007a39340bb41999322242c443887f08fa265c2b187870f0201cc4cd8393094a1ad437c885b16a20fbc555859f0c7e058c013807d12ea06dc142407da12a42ac030841f00f9065e09482aa831b0c040e380c4820f0054083417f800205fa0a4c0011861027e062809e8257126c0a4404180020102062c497025501d60628074817702ec03a40bf817e01d205ec0bd00e9048e09180748257126403a4095812a01d2009c013025505664ff89fb13ee27cc6e389c082371d3437489010e721cf4350833b002d0236374874b02160cfc19e808c82171d2c3748d490e761a8c08640fb823601d207bc293021503c62c385ef000e387a06ac9cb01aa289450c8563097e1be44298b4513f6000477a8b8481c3356c0184045819613ec02280e1185e03dc0ac80fb167e03c421a8291075a38bc63c82a881f703dc27d8c2f02b203ec45980f08007000c53740d5831a03544c48c4713f506360c082b3136d061627d80311bb603247d740d5833e289c4fd80d520110606587803082d31bac2ba40e781ce394a05cc0b90061055e1888366827f05a434540098dda02dc09f803100120754005414189f6016a09fc49b09de03a473c4035806a2c2a07ac6e301070a3c0ab407d87c631b403e8fb6806f050412182a3063900c601b80011bbe062c0078189094a125467681810ea6294c28a80f509c213ec38084f7006204fc3878a2716d2287479089cf0a52020c28b8623197a18fc7b28deb030a40ba09fca1f144627ac50b89c91aba2cac296883106a103d601b80011bbe33b428a800f03021d4c5298189092a062c2598ddb1db2047409181211b62063409f80ff00b603d43878a1f13d6285c0d589c901e2337209fcd650f6635943878880806300dc0008ddf0312125400784d3006e00046ef8189092a0ed437581810ea6062c2708701032e01d42c886e700620de47b289230f520062018c0750b221254000805d00620e0409f4197892a000409182950c4622f4474855f14ca065a0c0c189000a1c7427d8d89121a2ffa02ccd49161a016419f800a828b139c4f14037993200dc110800f0289056e15989ac828b26b4092c2b312fd04663a989f281cb1d4c55340d1931206044c140b981721bb406884e10e1103462c486570b6a2edc72b8f97001e36ea060c2c9135902e63028dc90dda049405c80c1172a25da060c6051b92034443a40b981fe1bb42c380b901ca030403a8ecd03d22ada060c0b90182003c07f86ed0c0a161c6e4818b002a12741eb88d1006a178c12b8119028903063a080c08233161c08c865707462df440a8448828b0664357807d10ed02e62c386ed024a18146e480ff031605146aa80b901fa00d40218e5700e22e540ad414587a603fc2c3860507ae2a8c0e68ecd00ea37243768ae11cd61d0437680e5172a05120cac2b712fd056e4da815b0329066675b8f5c832b1c3c4dd415785223ab40ab40ab815601d20c5cbbb0ea233d4652875119ea2eec32880011931061e39d81690e7100d627585f707a6290c2368034830325e45c8897a82fb17fc3314167800225920b2c3a50b75057e37c8775165d055e0cc85dc827b0c6c68141398eb61c8a038c587039a01c41088241039a392a09bc16900dd04a6147829100e9049e09889fc821b151408641258eaa330a08cc5eb0862395a08ac5f91b9104362a3800a82170a5403a40c380ca01d406184b682131a3c348800a820b0a3417a40fd893e127403a40f789f6032c08440f5810a27c400d89cf144e282c23e84fb01ea1c246898a15014228741df838d07ce1f8c57f908b13fd03d627d89f1139e28741df8a27141611f436d86dd01420e341f387e1155a2dec51189ff000a376c37d80c9149230c421f82ef1bd5028685089fe8037183c07b80a113c203fc27b870d0ea21d546e187090dba006c01f8c9700fa0dbc259401b80362312050c4a5003627fc05b80d5112a028200dc60f001e269400d8ae10e1a13dc05b8d4680371d4c3a880f513c2370c3ed84f7143a1b7436f801b15ee31aa07ac4a50eaa03d404240f78ea613f438640f5912a1b62075c5f90c1618143808b230a0203ac50889c5141a253450783bf17562dea075c4bf09e602dc28085630dfe1c044e080eb1d062b9438e863f195231ac4a58b3d088a391429485610f1d03ae07a80eb13c103d644d891f13f627dc662840481d7) (q (ReplayFast.packedGroup 6 0x7040e5809e802f01cc2e3849509e6166c0188deb05ba19843d48fc5002e27c4087863f011f0db40bf4073822e023c02d80730062023c08b8095142a181432b85890b6e16d40e081cb074a0eb406280c2812b0254039818b0062023c08b859b003627fc24a90a11bd6145c28e866111da047454f813f0245025603980ff022d023e0c0807309f61b62039c1170036060441b898d13fe045c05b81890dd617e4018812b0b1e2d2c54d8129084e1ea4083406d884e03da02ac58901b5014642d8b511b3d013e00088de809b048c17a401f824229e2001ca29144e1be442e881f10aa2b3457f859b02e6282c2d0859f035a0144096804d08fa273c001804f131a0c4c02a895702ea15ac294807300da007c69a406d89be01b2039ca290df205cc42a8acd062601544ab81a313c101b641982a4809f28a437c8855159a282c6dc8299139e0e3437c885d103e282c4f089ff214221ac27c85290a62255a001ca2708fa273c096804f071a28a437c8853168a166c45a88fb0aca148c4ff89e100ba428400f8ddd09f226345c389f116a606cc671809500050136096804d1452289c37c885515fe167c1c685a110ba207c42d8c590b360d3449d88fb033e1aec128806d0266148c2b689ff13c214a4850801f131a32f40db84e304f627c43dc852f00e5007e1898faf003d01b637c885b18b21aec0cf8251009a215457f85a1035a217440f8acd069a24ec47d856f0ad205d40b7844f12ae01b43de827b059e2634189805583220ab2028ca2714521be442a8aff0b3e217440f885b18b205cc1a68a0b127623ec02a8051086e10cc6b886c90ade067c227814b04a205ec03687bd05b209ea02aca29144e1be442a8aff0b3e0e342d08853168a216c62c8acd10be05cc1a68a0b127622d447d8055036e06e44b9808f0f0a1e1c238847d08ea1f644e780a113c20e3c058878b095215942b380df13e20f1406e8a1d0bf60f4c205803f1f390376535824d18561e4438a8113065203740aa40df8982130c06f8687078d028623e89cf071a0b444ab84f9014101565138a290df2215457f85a1035a167c0b98a0b131a0c4c02a80e706e604a415240e78df2216c62c81ad062612941a6893b116a0ab406580e712ae1e243e9839708fa0b6404740e7862606b411781b50d7a25cc390807701ce0ab40668fae80ab05cc51486f910aa2bfc2cf859b004626342d081bd12e6008402a41bd86261c840d6859b03ea0b644ab879b186a292404b41b18666404420f865282db16240b680da83531ea40378516833f1be456186c0833303345714173a06605cc3b18b23012d05ce3b18a2913760b2c5a4898c82db07040e5806501f62b620b3c0ef02461474832809c82bb195c018414f892e12dc25980c9027f2924436411792e606047a84111871a2392087c38d0b36273c1118c230cde1a7c7c2410d800a02da085c6eb14aa04fc52840fd88d2295203ac075054d03e60b3897281d313cc71f40e7998a2872069c5eb1aa5020e376858f199604a4041842707ae28fc07c409d813a1b3c28c851d08ca002a04ec12114f9023e35d86c1045e09443b5408d8e22002202cc74b0dd21c1c02c850100023264047809c80b3016427384fd0a02000404688350f3a278c4fb89c1077e045c262408d81a60cfc19e800b0e961ba408687390d2e19bc02c84fd09ce3f3c27e805909ce034c19e874b0dd2043439c866f0002023407489be811b0164069833d0e961ba40868739011a000433780e701fa2cec50b40fd96f627da074c9f71676278a073c4fd0351034e0858030813b02744d640598e9601644ac810c815f361c00440198de602bc77684d101d2039c00c40af8de61b8451b80fc814725d400482b91345009e00489a3057e263c00489a305720b1408789750042250a004c181131e028c00485f9127d0026004811101450026860818b1342009c4c9800901461bac6e48705112a265438489910a02266423e8741134a3a147b7881d1cae1fec538899a808b14043814027804e028c37580450eaa3542022c98f015e028c0138141112a0112013c9430146009c57082c112b5009e069895b004e1d544c740d38582250a013c0a3028242fa004c0090302263a004d0bf014600244c98141127d002605188871216232c252816d0a42148c4cb818b000200c40c089a1134a263c0cc899108fa067c4cd8027104620ac57f8827103e211c0b98995029e034c239867d02f205740048942829f14cc47c40d388fa1b4c0a786c10cfe034a0b9cb4508fa14b429a84c106a215b410a867f02e6034e3c880d2833f17ac72b4199814622540c090c0806b17dc24d803482db01f44cc40a3932e06044c790a9014642fa0a8c4fb0e11028e05b80d902a200de27d9025006206148508ddb0cc2292401b831d014608fc5db8211007e37aa0a8c001157d036662380b680fb01f404bc097193101f664d80d900fa268a06cc753131e2c8c057c2b312e9022668e8af880ff1c443928ddf1a6e125403f8999193602bc3908719011203642c4820b075a3aa401b8571096d036638c81631936263c24a81511816107c16580d882a312545cc84b70ae21da206cd09512e9022624a805d21423ac427a857b01121462057cc9b131e292484282d7128501fe69b84950e221c946ef86f70ac602bc03f805d1816107c0408a4920ae) (ReplayFast.packedGroup 6 0x26b40bc8c63160e3b7c40e80b30c96209c606880300a9026603389f70ac61bdc034809513ea006c25f8acf1a6a0cb44e0406793ee00344bf800f00121bdc034809513ea006c03389e3159e270467387410109019e04c881d0dee01a46648066813302544fa800d12fe209c0a689e3199227041c9859f0c7e035c037c2bd13590036060809513ea02d404c89c118d21ff453b801b0ebe27ec5c889f901e6129437b8ad51936141c037800d005d026600d860f1cd6030204ac0e1012a1d544d6409581c202543a08016812b04940078d3681230b1c4bf40478dee011a047c11b006101be67689fc808f27f40238057806201644008d37002d011e4fe8031100227f44d6801b1a6e005c02b8b9d13fa00c4591897f1ab627d400d82c712ca011c4fb808f13a60b244a58c1f19d6278c03789c1030e19bc498408f93fa00c402389f713e6006c03480ff101a278c03789c1030e19bc5d1408d8ffe340a041cde5149101be00d806f00163eb46a4407b8b2218e201ac03508fd01de064814280e3162c2c680bc80d7125404e401b80361ba402dc0171a6e003c4bf8ced02b501561c98aab0b3e08cc02a404f9136013c4fa4037806e350202ac0370af1001601b800502ed013e01b8404809b00dc43f4045806e20f2020c00502f500d601b80050f2100ce01b876e805b00dc3c44029806e29fa00dc01b0dd6025200dc6ed0dd6010401484f7005a00c43748017011a006c015402d8dba2bda014c031005a1bb437580410dbe1b7436d865700aa00d40b18a750352107c0328029019a071c03580fb00662b62014c6ed0dd6010401686dd0cae1b6c01a8a750352107c0b180550052019437481d1015e383c08e81371ff100d6016865700aa1ba436f81cb039e08dc0e2824314be0134057402f811a005a016c6ed0dd6010436e86db031600c462286fd214237ac0a4851d0cbe024200dc30d0dbe1b7400d402b83f20192014c6df0dba05b40e581c10066144c032807b0155000e0018a1480430c4c7d78d03186900661618021003203e4010828d212500660108313003225a41528c35035a199c7d7896f02a625b200cc02106261bdc15282a7038e073c06380bd1da2162c0be896f0df2216c535801912d600a4098896480530e7c2c585b510de196c4b68965185603bc6e04019873e162c2f683cd16fa101c080840a800b001447b80190586230a00cc00511ee006415c88c68033006401488cf013223ac18980770e4100a600282bf11ed006600288f700320b1445f4019805a001447b8019057e233a00cc8d710b62d4404c88eb006a230c4298b45014e0064469802911ce295c0154029805200bc6c7402d800a02c2015c0351186013c47d800511ee00b401582b10572232c42588c6806b001416188f6803317ec1e984ed0031001601a88cf013223ac0028ded11a500d600288d3013223ac15e8895117d001601a88db009e23ec04783e5005600bc00288e30a5a372a002c05b117e011427d8753000a237a02dc04f11f600d446d80710a5a016c4714071806a236c04783e5005600bc263880916a2016c6a788e280b7011404c88eb0dd603a427988cf00b6020a022c03511b600a401788d7013e023c04c88eb00e222fc2f586eb0142011447140a1813223ac01a88db005200bc23e80a107d20e34069804f11f61c3c32b88ee814300ac3f08b45197e0282038c3e5006a026447580f3008602a42f584af02d2141c3ae8761119e0b4c16488c300e2231a054c0a911cd027e04f88e6815300d446d88d7005200bc04fc39307d61f845a28df481070b4c4614035813223ac04f8ae1016e22fc04c88eb013e3534469803511ce00a401788c30172138446b8393059a0fac46387e301522bfc4798b9111de020c46f40b9813223ac04f86eb0e0d02de60f809f813223ac3aa88cf013e045415d88c2813f1d5446782bd117d00d646f809911d617ac2c38035017102662e280b711ce20d43f4877711b6026404f8029005e030c38588d315be363c46b40c39186027c3bb88db0132307c16088be816f027c3bb88db0132307c45f86ed19860b04461409f813e0262058c6f911ed027e04f87550566233a04fc8c7009e23ec007809e8143013c47d409f8e22232a04cc8f7005a00bc04c4095816e13cc3a9810c811f062c479406b81de03ec055406993f6062c4fe40478bf21a6c2c7804680cf30444e040478dd6177407e810a806f019c0238937011e240c034891f030200c4622806b11fe03640c284fb006e362438b8ddb029e426c05f406b808e24dc0c082bd121d01a60338047014224da033c171008e24dc0338907001e0252033c047126e023c48185f90dd639ac159890e80a312ec1d683a518d6065a025c607039a0a943718b5f025101263ad8b4c808f011c15f890e808f011c15c8906808f027c02382c511fd011e49d8095011e240c010891300d601a4033804b008e01244258feb124e245c37c839300a1028605b891e813f1c940b840958e22242a047c2c3126e060415d890e810b1c4400b40738252026a00fc01f011e16542cb81230dc618cc20f82ff05e9007e03981b1011e107c21282ff003e002a039c0f70526109c0bf401b823a027200bc1170036045c04285f9002e01cc045c7530e09005e00b808a810b021400bc9ff002e28540ae811700e6025402a8030812b)))) (q (q (ReplayFast.packedGroup 6 0x1c440338021149200ec05dc1830175030e15c80011aca0ae40048a490076060c06180bb12e9030e0008d968177028c0318143012202ec04a800481831be45618bce817f024404c809d010d015604c863480a70c9402a82b700a502e600d80a6809b04d402640b7813a002a05ac091010d02ce3618031820a1b3c01840b18eb21c62055c067010202aa057c06701571c3c00b406f857e0aec037403d831a00f2054c6df01e9001628e8004814f146400240a3823a0012050c1210009027e2a08004813b14f4002409b8a76001204cc4250009025621380048127107c002409181de0012047c49b000902367a3806681170ae403640878a2e0012042c51b0009020e3888020801300247ea40818012063a03cc00902e5000e004800280ef0024067407380123da2038c0091e1501be004897080db0024458406b801226e2034c0090ec5019e0048a2080bb0024512405b8012273202cc00913dd015e00489de80ab00244c5405380122552028c0090c31013e0048a1a808f002430840458012284a020c0090c35004e0048f58801f120c2054009801e002437b8711002500c60cd819c8027000400b400f8062003c009400180020012017ce270009006e0918004801f001400d84950b0a003a010c0091345005e00b8a28800b00144fe8021005d00f625d8051075a16cc84a40378b160592012c3930df211f45f9885510b606dc0dc8b5118660fbc16880451d8d0086010802512fd008600289fd006e00844ff803d13ea212c69b403d804227fc00289fd1a6e1e6c0d68c70804300844fc8747164500863878020806f0b0c4b2402f857e26b2014c6c317ad009600282b913f90046199801080432b944ff401f839a007c097400f9002003c07b8166801f003c38b8162803f01c4767401581a2261a009c189000900363338b0f16e2326c755800d0626007c01486571492197432f80cd002a008471790711b52060c03b80730dca0d5425d810306f607fc0ab8b4102c206a40094015819a1844021802f037606bc1d8837906f6005424b8025096e026c285844d006e0d94107805303e500de0a1811f012634647dc84da805f03341564029978a003200fceab19362c3c3338f0b051a34ac524400d961e0034181800f13fa199c64d800d06061be442d8c59001e3aac5878f0b0c7e0562007c4951f5e0474713806d00d500360068b0f0cce01fc7ee400d801a010c75589ff161e3aac5b88c9b0cce04c400780030c7e1c8400f831506c223d47c4400d9d56326c5878667005e00a40068a291416273c50e89f10df2216c5a88c57071a27fc02e84950192292400f857f010100a64f680d5140d0036333802f01e62c3c0068029006e27140078131138100de58780371426049c00740378cf2199c563807f166a279a014ceab19362c3c3338a1b141a195c7858036801b2c3c64d834d0052229c5018a1b138e3bfc4f4847d0df230540af885302662d1429a800d0cfe01040a384c2801b1be442d8c59177208c46b8800c8053326c5878679007a273432789bf111e1be45dc885b10a629ac5a28ab91622076c014403d8cf2326c587803d0c86293c504403d8cf23aac5878c9b0cce06ac4f786f910b631645e7863f1e163e4201bcb0f0cce162432b800f1a0618643ff83ad11ca3a340e0841d018a12ec05f8324805f138c01e849309c6020c7558c9b161e3c2c2718037005e265a01ec49301063aac64d8b0f1e1600f46c380a2807b124c01e8b71161e1c8425984b706c21ffc1d083ad087e02fc31d8e8d0342069c10486e70de6184201ec5950b2e02fc25b4037807a00dc7d78e070ffd00f67558d86806f0324076402fa04a19847d7841f0ffd00b618980070e41003e2c486570b6a0eb404640058062016c3a0871d000a259400789ad005a19746358090805b2e4c02d400f80b61d04017400d828e00da002c00517de016a002c6f700d2003c4e98095003627dc01680050ac6016438184fd09ce005c02789c0800b27cc002801b1382336c03c4005830226b437b8069001e274c00685210a4600b404a89f513ee07d444d847d008e1d0400b81ab0cf2278c76f8dc90c9a252c0028827181a2aac588819300a900b637b8069012a27d44fb8181135a003c4e9800d03ea226c30789c10726015c4f9847d0a4614840238741002e19e476f864d000a00b441387e5181a1e0c55583ef1622064c01e805585920152027c9e30cf2013a023c181008d00be5b88030801f006c007894b1aa20464007894b00de182c4fd814113ee00bc0338017035603fc4f14067801e252c00d87411aa1015e3a98056801b00344e9801b00ce354403cc94b001f003c0ca40678316019a037c01b02a1019e00689d313f61d4c07f87410eaa27cc4f18017135a0af44a58141005e06ac4fb402f80361bdc4e08c9315e5003e033800f0e8200ba033cb230061003603389f3001a252c04a89f503ea006c37b806919b627041c9806f0e821d5400b89ad00f227dc08a84a71a6a2d0a03cc095010e27d2037c00d1296006c66d89c10dee01a403389f3012a27d45708c1f13ee2b3c4f14067801a252c00d80e4801b006c006897f00ce27cc3a9808b19ce1c1c075814480cf019c03c806e80cf00344bf800f00120214006809913c633244e080670a521bdc03481f514aa19bc047847d012a27d41c989f71136) (ReplayFast.packedGroup 5 0x2da007c00f012d006e4dd82bf002d003e004800f06120a341528b21048a433c043400f801202bc5908309051a1e8c007800b00de14541f28dbf05362cac31f801b0df2216c62c834f0d79006e595856319ae1be442a885b10a62b3462c8ac90d761af41938e631cc209cc01a400f964202bc00581a519520c24146806f001e02b45eb80cf006206fc03290cf0036111c048807a801f17ec14682a7007e0a9449c8031048a02f42f283cd0736003a005c0230016007401980168017002c00e801700461c440158020801701bc00e805700b60164022807700ba005c03685630016013c33c8b3b126220bc326864b159a129c02684aa80170074011801700fa163c0508085013e027402f806700160c3405182230d9e18f404a80f6803b0144011801d1a0602c42c4865700de023c043809b016a029c7cb813b1f75014604489f100de273c37c885b0046007405c8a1d0b12195c53580511f2e2e7c31a40518112008c00e80b90b12195c4dd88e50b6a01440e69082817301bc4dd80b11cae17bc06440b58172021a00ec0890ac601bc50a89e1144e00744e7408980460afc4d380331362158c03789a9136e007637c8855159a2bfc00e40858d3e1a74042809f001500ce058807c803b02241c98a71171a2fcc24885250c9a007401940a18b1e021402f8052810b1a7c34e800b0142021404986251b4101f6388807c80cf29240334053816a024c04a8d8900ca014c05fc0a300c502e60499094816b2a7c05a40b18b12195c0588721017e024c6c4402b8136023c04380a70126028c01540238046025a043c09b011e021a011c00900460a341848b2115c6028c01882a4804702bc0118008815b121c3618e20804701bc37c904d06121c8431f885515fe167c2d08023035a2f5c056870f13922f744ed4053812202e2002c093000a014c050810880df01bc01d40cf8556070c15581c9113900f60cc803c819b028c08240c985aa25ca037c06f0002032400b406f802601bc06382bf02d50326009806f018e004c0378082818f0afc3f3406f86123a7a035c06f034a01aa061c0c3075a3c7a05bcbc7016d00ce019880e80eb1b8c2cb859500e90316049863a80ab0bf402a8e7f0022002c0508af080a7028c0298655003500ee00486670075014e04a85950c6900ee000807300a600ec00480c50eb61c440388020818b00ec38c40c38b0e310a05fd01106da002c048809f010d02c604c836d017d01562c7869d00a9019e31a809300c9014e15c805300ce00044c6871112ea00ec000807080cf0ae4000898d007600243888975060604e2029c03b0162002201dc053000201cc06180090e1e)) (q (ReplayFast.packedGroup 4 0x232463980411786197c31d80a9186d006e388899313222fcc61e81f6802b00740024009801200446df400980122d1c0048007000a00ec00c879b1fd606b40a989c917e6276a004c00b000e002452480708013001418180ba800f34a400380090e22009a004c03b003e004400a4007803e001c0048f6f002b0014189828d0f3602cc5b14009803e001c37c885515fe0c5c00a4007800e001400d8313003e1be442a8aff0e4218fc388899b13262e344c84007800a006c00f8043051a00245b186c3163a29141ae8021000e0152010c04720d2083a00dc00b003e004400d8fdb0e22266c4d08975132600944c84011800a0c0c0088faf017e0242008c00506061c847d7802f012a026431580f7002239b200fc07f0016001401d879b035a01c431f80a4803b00b40064013800a0c4c558400f81e20012005c00b19360012005c09700920016000800480130c2403181bf0051001600480170106002c0078651000a003c53d800a800b024c002836d0121002679d8009001e002c54080c6801f02bc0078f3a8017004c00580691646002200dc08b1105004e0058079001f1c3c046400b801e4244005400f812e35a4005c00f001600ec009801f00d5003e00d807d0012003c1848b21003a3ebc31380cc803b0c241468b211f5e197c05180530d9e) (q (ReplayFast.packedGroup 3 0xc4c00587210c7e000a004c6570e3200440058007001216245058a27139e004c72b400d80e6001e003800d0076002c0078f6f056a19a4038400f800a003c01d401388fa00540098d02802b00e4101811107dd004e00287ff062a0d84062809306a63a34103400d801a0b144a9400f8626340c003400d9a52001c005800500760c4c0078013039a3b8c425804b0252003459580151d6a018484a8fdb20da18fc0604015807a00da006c013025200141898ee3001204f475a40098b12195c00280e301860032003c0070012403a003c009012e002401d80050626001c00c801b000a0c4c71780cb0fda01d400680150252) (ReplayFast.packedGroup 1 0x1433380010156000404080170022020a000c001000e3d2c0018005001a0c4c025884b0df2216c5a88009012d000e0038005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2156231 : (runProg 6 (evenMask 217) (s2156231,get4 s2156231 0) p2156231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h110 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2156231 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4140,Z990,Z990⟩,Z1841,Z2686⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3906,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,Z2038,Z2817⟩,⟨⟨Z568,Z3980,Z568,Z568⟩,Z1510,Z2268,Z3095⟩,⟨⟨Z775,Z4055,Z775,Z775⟩,(R u65 Z1679 65),(R Z2484 u110 110),Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3763,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1043,Z4159,Z1043,Z1043⟩,Z1889,(R Z2723 u49 49)⟩,⟨⟨(R u65 Z405 65),Z3924,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1303,(R u121 Z2107 121),Z2846⟩,⟨⟨Z622,(R Z3998 u45 45),Z622,Z622⟩,(R u27 Z1535 27),Z2340,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z830 65),Z4086,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1724,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3413⟩⟩,⟨⟨⟨Z188,Z3824,Z188,Z188⟩,(R u70 Z1099 70),(R u70 Z1941 70),Z2754⟩,⟨⟨Z453,Z3944,Z453,Z453⟩,(R u28 (R u27 Z1383 27) 28),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4016,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1581 u91 91),Z2412,(R u126 Z3291 126)⟩,⟨⟨Z875,(R Z4104 u45 45),Z875,Z875⟩,Z1760,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3570⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3865,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),(R u71 Z1994 71),(R u126 Z2790 126)⟩,⟨⟨(R u27 Z490 27),(R Z3962 u45 45),(R u27 Z490 27),(R u27 Z490 27)⟩,Z1457,Z2252,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z726 71),Z4037,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1628,Z2434,Z3309⟩,⟨⟨Z911,Z4122,Z911,Z911⟩,Z1797,Z2643,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z999 u92 92),Z4144,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1847,Z2690⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3912,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1213,Z2054,Z2832⟩,⟨⟨(R Z577 u92 92),Z3984,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u126 Z1514 126),Z2272,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z786,Z4059,Z786,Z786⟩,(R u65 Z1685 65),(R u121 Z2519 121),Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),Z4166,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1900 u69 69),Z2732⟩,⟨⟨(R u65 Z412 65),Z3928,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1319 u92 92) u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2853⟩,⟨⟨(R Z631 u69 69),Z4002,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1545 27),Z2382,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4091,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1731,Z2570,Z3472⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3828,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,(R Z1952 u110 110),Z2760⟩,⟨⟨Z460,Z3948,Z460,Z460⟩,(R u28 Z1387 28),Z2201,Z2896⟩,⟨⟨(R u7 Z694 7),Z4021,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1585 u91 91),Z2419,Z3295⟩,⟨⟨Z882,Z4108,Z882,Z882⟩,Z1773,Z2621,Z3603⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3872,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),(R u71 Z2002 71),(R u126 Z2796 126)⟩,⟨⟨Z507,Z3966,Z507,Z507⟩,Z1466,Z2256,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z732 71),Z4041,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1635 u92 92),(R (R Z2456 u44 44) u64 64),Z3319⟩,⟨⟨Z928,Z4126,Z928,Z928⟩,(R Z1821 u44 44),Z2674,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1003 u92 92),Z4149,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1851,Z2694⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3916,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1252 121),Z2062,Z2836⟩,⟨⟨Z586,Z3990,Z586,Z586⟩,Z1519,Z2315,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z791,Z4078,Z791,Z791⟩,Z1705,(R u121 Z2528 121),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),(R u6 Z1912 6),Z2742⟩,⟨⟨Z431,Z3933,Z431,Z431⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2158,Z2857⟩,⟨⟨(R u6 Z647 6),Z4006,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1553 27),Z2390,Z3245⟩,⟨⟨Z852,Z4095,Z852,Z852⟩,Z1742,Z2583,Z3496⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3854,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R u7 Z1971 7),(R u126 Z2781 126)⟩,⟨⟨Z469,Z3954,Z469,Z469⟩,(R u28 Z1391 28),Z2217,Z2907⟩,⟨⟨(R u7 Z704 7),Z4027,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1595,Z2424,(R u126 Z3301 126)⟩,⟨⟨Z892,Z4113,Z892,Z892⟩,Z1778,Z2626,Z3633⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3883,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1170,Z2011,Z2807⟩,⟨⟨(R Z526 u91 91),Z3970,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1477 u125 125),Z2260,(R u121 Z3037 121)⟩,⟨⟨Z746,Z4045,Z746,Z746⟩,(R Z1639 u92 92),Z2467,Z3328⟩,⟨⟨(R Z949 u91 91),Z4131,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1828,Z2678,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3758,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1034,Z4154,Z1034,Z1034⟩,Z1880,Z2698⟩,⟨⟨(R u65 Z396 65),Z3920,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1269,(R u121 Z2100 121),Z2841⟩,⟨⟨Z610,Z3994,Z610,Z610⟩,(R u126 Z1525 126),(R (R Z2325 u110 110) u125 125),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z821 65),Z4082,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1716,Z2537,Z3388⟩⟩,⟨⟨⟨Z141,Z3803,Z141,Z141⟩,(R u70 Z1091 70),(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨Z442,Z3940,Z442,Z442⟩,(R u28 (R u27 Z1379 27) 28),(R Z2167 u122 122),Z2863⟩,⟨⟨(R u70 Z664 70),Z4010,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1569,(R Z2408 u45 45),(R Z3258 u125 125)⟩,⟨⟨Z863,Z4099,Z863,Z863⟩,Z1746,(R Z2591 u122 122),Z3545⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3861,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),Z1979,Z2785⟩,⟨⟨Z474,Z3958,Z474,Z474⟩,(R u28 Z1395 28),Z2221,Z2911⟩,⟨⟨(R u71 Z717 71),Z4032,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1617,Z2430,(R u126 Z3305 126)⟩,⟨⟨Z898,Z4117,Z898,Z898⟩,Z1789,Z2630,Z3642⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3900,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1181,Z2023,Z2811⟩,⟨⟨Z560,Z3974,Z560,Z560⟩,Z1481,Z2264,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z758,Z4051,Z758,Z758⟩,(R u65 Z1670 65),Z2471,Z3337⟩,⟨⟨Z957,(R Z4135 u45 45),Z957,Z957⟩,Z1834,Z2682,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z993,Z4141,Z993,Z993⟩,Z1842,Z2687⟩,⟨⟨Z315,Z3907,Z315,Z315⟩,Z1200,Z2048,Z2819⟩,⟨⟨(R Z574 u92 92),Z3981,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u126 Z1511 126),Z2269,(R Z3099 u122 122)⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,(R u65 Z1681 65),(R Z2485 u110 110),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3775,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1045,Z4161,Z1045,Z1045⟩,Z1890,Z2727⟩,⟨⟨(R u65 Z408 65),Z3925,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1312,(R u121 Z2109 121),Z2847⟩,⟨⟨Z625,Z3999,Z625,Z625⟩,(R u27 Z1541 27),Z2342,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u65 Z832 65),Z4087,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1725,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3446⟩⟩,⟨⟨⟨Z189,Z3825,Z189,Z189⟩,(R u70 Z1100 70),(R u70 Z1944 70),Z2756⟩,⟨⟨Z454,Z3945,Z454,Z454⟩,(R u28 (R u27 Z1384 27) 28),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2886⟩,⟨⟨(R Z682 u110 110),Z4018,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1582 u91 91),Z2414,(R u126 Z3292 126)⟩,⟨⟨Z876,Z4105,Z876,Z876⟩,Z1763,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3572⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3866,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2791⟩,⟨⟨(R u27 Z493 27),Z3963,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1459,Z2253,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z727 71),Z4038,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1629,Z2435,Z3315⟩,⟨⟨(R u27 Z913 27),(R Z4123 u45 45),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1798,Z2644,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z4146,Z1000,Z1000⟩,Z1848,Z2691⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3913,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1215,Z2059,Z2833⟩,⟨⟨(R Z578 u92 92),Z3987,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u126 Z1516 126),Z2274,(R Z3103 u92 92)⟩,⟨⟨Z787,Z4060,Z787,Z787⟩,Z1687,(R u121 Z2522 121),Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1054 u69 69),(R Z1901 u69 69),Z2736⟩,⟨⟨Z417,Z3929,Z417,Z417⟩,(R Z1320 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2854⟩,⟨⟨(R Z632 u69 69),Z4003,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1546 27),Z2387,Z3242⟩,⟨⟨Z840,Z4092,Z840,Z840⟩,Z1733,Z2573,Z3486⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3829,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,Z1958,Z2765⟩,⟨⟨Z463,Z3951,Z463,Z463⟩,(R u28 Z1388 28),Z2203,Z2897⟩,⟨⟨(R u7 Z695 7),(R Z4023 u45 45),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1586 u91 91),Z2420,Z3296⟩,⟨⟨Z884,Z4109,Z884,Z884⟩,Z1774,Z2623,Z3613⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3875,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),(R u71 Z2003 71),(R u126 Z2797 126)⟩,⟨⟨(R Z521 u91 91),Z3967,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1468,Z2257,(R u121 Z3027 121)⟩,⟨⟨Z735,Z4042,Z735,Z735⟩,(R Z1636 u92 92),(R (R Z2458 u44 44) u64 64),Z3320⟩,⟨⟨Z931,Z4127,Z931,Z931⟩,(R (R Z1823 u44 44) u52 52),Z2675,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4150,Z1004,Z1004⟩,Z1852,Z2695⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3917,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1260 121),(R u121 Z2093 121),Z2837⟩,⟨⟨Z592,Z3991,Z592,Z592⟩,(R u126 Z1520 126),Z2317,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u1 Z795 1),Z4079,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1707,(R u121 Z2529 121),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1076 6),(R u6 Z1918 6),Z2745⟩,⟨⟨Z434,Z3934,Z434,Z434⟩,(R u28 (R u27 Z1376 27) 28),(R (R Z2164 u110 110) u122 122),Z2858⟩,⟨⟨(R u6 Z648 6),Z4007,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1562,Z2392,Z3246⟩,⟨⟨Z854,Z4096,Z854,Z854⟩,Z1743,Z2586,Z3517⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3858,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1122 7),(R u7 Z1973 7),Z2782⟩,⟨⟨Z471,Z3955,Z471,Z471⟩,(R u28 Z1392 28),Z2218,Z2908⟩,⟨⟨(R u7 Z706 7),Z4028,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u28 Z1604 28),Z2425,(R u126 Z3302 126)⟩,⟨⟨Z894,(R Z4114 u45 45),Z894,Z894⟩,Z1780,Z2627,Z3635⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3884,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1172,Z2016,Z2808⟩,⟨⟨Z527,Z3971,Z527,Z527⟩,(R Z1478 u125 125),Z2261,(R u121 Z3039 121)⟩,⟨⟨Z749,Z4047,Z749,Z749⟩,Z1640,Z2468,Z3331⟩,⟨⟨(R Z950 u91 91),(R Z4132 u45 45),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1830,Z2679,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3759,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1037,Z4155,Z1037,Z1037⟩,Z1883,Z2699⟩,⟨⟨(R u65 Z399 65),(R Z3921 u45 45),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1294 u25 25) u58 58),(R u121 Z2102 121),Z2843⟩,⟨⟨Z613,Z3995,Z613,Z613⟩,(R u126 Z1526 126),(R (R Z2326 u110 110) u125 125),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z824 65),Z4083,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1720,Z2541,Z3390⟩⟩,⟨⟨⟨Z161,Z3808,Z161,Z161⟩,(R u70 Z1093 70),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨Z448,Z3941,Z448,Z448⟩,(R u28 (R u27 Z1380 27) 28),(R (R Z2168 u110 110) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4013,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1570,Z2409,(R Z3259 u125 125)⟩,⟨⟨Z866,Z4101,Z866,Z866⟩,Z1751,(R Z2592 u122 122),Z3546⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3862,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1142 71),(R u71 Z1988 71),Z2786⟩,⟨⟨(R u27 Z484 27),Z3959,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1428,Z2222,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z720 71),Z4034,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1621,Z2431,(R u126 Z3306 126)⟩,⟨⟨Z902,Z4118,Z902,Z902⟩,Z1794,Z2632,Z3644⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3901,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1184,Z2025,Z2813⟩,⟨⟨Z562,Z3977,Z562,Z562⟩,(R Z1505 u62 62),Z2265,Z3083⟩,⟨⟨Z760,Z4052,Z760,Z760⟩,(R u65 Z1673 65),Z2478,Z3339⟩,⟨⟨Z978,(R Z4136 u45 45),Z978,Z978⟩,Z1837,Z2683,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,Z4142,Z996,Z996⟩,Z1844,Z2688⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3908,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,Z2049,Z2823⟩,⟨⟨Z575,Z3982,Z575,Z575⟩,Z1512,Z2270,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z778,Z4057,Z778,Z778⟩,(R u65 Z1682 65),(R Z2487 u110 110),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3776,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1048,Z4162,Z1048,Z1048⟩,Z1892,Z2729⟩,⟨⟨(R u65 Z409 65),Z3926,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1317 u92 92) u122 122),Z2117,Z2849⟩,⟨⟨(R Z627 u69 69),Z4000,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1543,(R (R Z2353 u45 45) u62 62),Z3211⟩,⟨⟨(R u65 Z834 65),Z4089,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1727,(R (R Z2567 u52 52) u58 58),Z3467⟩⟩,⟨⟨⟨Z190,Z3826,Z190,Z190⟩,(R u70 Z1102 70),(R u70 Z1947 70),Z2757⟩,⟨⟨Z457,Z3946,Z457,Z457⟩,(R u28 (R u27 Z1385 27) 28),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2890⟩,⟨⟨Z686,Z4019,Z686,Z686⟩,(R Z1583 u91 91),Z2416,(R u126 Z3293 126)⟩,⟨⟨Z878,Z4106,Z878,Z878⟩,Z1768,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3868,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R u71 Z1999 71),(R u126 Z2793 126)⟩,⟨⟨Z501,Z3964,Z501,Z501⟩,Z1460,Z2254,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z729 71),(R Z4039 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1633,Z2437,Z3317⟩,⟨⟨(R u27 Z916 27),Z4124,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1799,Z2645,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1001 u92 92),Z4147,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1849,Z2692⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3914,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1249 121),Z2060,Z2834⟩,⟨⟨(R Z579 u92 92),Z3988,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u126 Z1517 126),Z2275,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z789,Z4062,Z789,Z789⟩,Z1693,(R u121 Z2523 121),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1055 u69 69),(R Z1902 u69 69),Z2738⟩,⟨⟨Z421,Z3930,Z421,Z421⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2143 u44 44) u58 58),Z2855⟩,⟨⟨Z633,Z4004,Z633,Z633⟩,(R u27 Z1547 27),Z2388,Z3243⟩,⟨⟨Z845,(R Z4093 u45 45),Z845,Z845⟩,Z1736,Z2579,Z3489⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3830,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R u7 Z1965 7),Z2766⟩,⟨⟨Z466,Z3952,Z466,Z466⟩,(R u28 Z1389 28),Z2211,Z2899⟩,⟨⟨(R u7 Z700 7),Z4025,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1587,Z2421,Z3297⟩,⟨⟨Z886,Z4110,Z886,Z886⟩,Z1775,Z2624,Z3619⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3880,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R u71 Z2004 71),Z2802⟩,⟨⟨(R Z524 u91 91),Z3968,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1471,Z2258,(R u121 Z3028 121)⟩,⟨⟨Z739,Z4043,Z739,Z739⟩,Z1637,(R (R Z2460 u44 44) u64 64),Z3321⟩,⟨⟨Z937,Z4128,Z937,Z937⟩,(R (R Z1824 u44 44) u52 52),Z2676,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1025 u5 5),Z4152,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1874 u5 5) u45 45),Z2696⟩,⟨⟨Z368,Z3918,Z368,Z368⟩,(R u121 Z1261 121),(R u121 Z2096 121),Z2839⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3992,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u126 Z1522 126),Z2320,(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩,⟨⟨(R u1 Z804 1),Z4080,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1710,(R u121 Z2531 121),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3791,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨Z437,Z3937,Z437,Z437⟩,(R u28 (R u27 Z1377 27) 28),(R Z2165 u110 110),Z2859⟩,⟨⟨(R u6 Z651 6),Z4008,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1563,Z2399,Z3247⟩,⟨⟨Z858,Z4097,Z858,Z858⟩,Z1744,(R Z2588 u122 122),Z3519⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3859,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1124 7),(R u7 Z1976 7),Z2783⟩,⟨⟨Z472,Z3956,Z472,Z472⟩,(R u28 Z1393 28),Z2219,Z2909⟩,⟨⟨Z709,Z4029,Z709,Z709⟩,(R Z1611 u64 64),Z2427,(R u126 Z3303 126)⟩,⟨⟨Z896,Z4115,Z896,Z896⟩,Z1784,Z2628,Z3639⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3885,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1176,Z2019,Z2809⟩,⟨⟨Z554,Z3972,Z554,Z554⟩,(R Z1479 u125 125),Z2262,(R Z3050 u91 91)⟩,⟨⟨Z752,Z4049,Z752,Z752⟩,(R u1 Z1644 1),Z2469,Z3333⟩,⟨⟨Z951,(R Z4133 u45 45),Z951,Z951⟩,Z1831,Z2680,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3760,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1039,Z4157,Z1039,Z1039⟩,Z1884,Z2700⟩,⟨⟨(R u65 Z402 65),(R Z3922 u45 45),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1300,(R u121 Z2104 121),Z2844⟩,⟨⟨Z616,Z3996,Z616,Z616⟩,Z1528,(R (R Z2327 u110 110) u125 125),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z826 65),Z4084,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1721,Z2560,Z3403⟩⟩,⟨⟨⟨Z162,Z3817,Z162,Z162⟩,(R u70 Z1095 70),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨Z450,Z3942,Z450,Z450⟩,(R u28 (R u27 Z1381 27) 28),(R (R Z2169 u110 110) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4014,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1575,Z2410,(R Z3260 u125 125)⟩,⟨⟨Z872,Z4102,Z872,Z872⟩,Z1752,(R Z2593 u122 122),Z3550⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3863,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1144 71),(R u71 Z1991 71),(R u126 Z2787 126)⟩,⟨⟨(R u27 Z486 27),Z3960,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1449 u25 25),Z2250,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z721 71),Z4035,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1622,Z2432,Z3307⟩,⟨⟨Z905,Z4119,Z905,Z905⟩,Z1795,Z2641,Z3645⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3902,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1190,Z2028,Z2814⟩,⟨⟨Z564,Z3978,Z564,Z564⟩,Z1508,Z2266,Z3084⟩,⟨⟨Z768,Z4053,Z768,Z768⟩,(R u65 Z1675 65),(R Z2482 u110 110),Z3341⟩,⟨⟨Z981,(R Z4137 u45 45),Z981,Z981⟩,Z1839,Z2684,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z998 u92 92),Z4143,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1846,Z2689⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3911,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1207,Z2051,Z2824⟩,⟨⟨(R Z576 u92 92),Z3983,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1513,Z2271,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z784,Z4058,Z784,Z784⟩,(R u65 Z1684 65),(R u121 Z2516 121),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3778,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1051 u69 69),Z4164,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1895,Z2730⟩,⟨⟨(R u65 Z411 65),Z3927,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1318 u92 92) u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2850⟩,⟨⟨(R Z628 u69 69),Z4001,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1544,(R (R Z2354 u45 45) u62 62),(R u61 Z3225 61)⟩,⟨⟨(R u65 Z835 65),Z4090,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1730,Z2568,Z3470⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3827,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2759⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R u28 Z1386 28),(R (R Z2195 u44 44) u59 59),Z2891⟩,⟨⟨(R u7 Z691 7),Z4020,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1584,Z2418,(R u126 Z3294 126)⟩,⟨⟨Z880,Z4107,Z880,Z880⟩,Z1769,(R (R Z2619 u52 52) u59 59),Z3591⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3871,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),(R u71 Z2000 71),(R u126 Z2794 126)⟩,⟨⟨Z504,Z3965,Z504,Z504⟩,Z1462,Z2255,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4040,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1634 u92 92),Z2450,Z3318⟩,⟨⟨Z925,Z4125,Z925,Z925⟩,(R (R Z1820 u44 44) u52 52),Z2646,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1002 u92 92),Z4148,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1850,Z2693⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3915,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1251 121),Z2061,Z2835⟩,⟨⟨Z580,Z3989,Z580,Z580⟩,Z1518,Z2313,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z790,Z4077,Z790,Z790⟩,Z1701,(R u121 Z2525 121),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),Z1905,Z2739⟩,⟨⟨Z428,Z3932,Z428,Z428⟩,(R u28 (R u27 Z1330 27) 28),Z2147,Z2856⟩,⟨⟨(R u6 Z644 6),Z4005,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1552 27),Z2389,Z3244⟩,⟨⟨Z849,Z4094,Z849,Z849⟩,Z1741,Z2580,Z3491⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3831,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u7 Z1967 7),(R Z2777 u62 62)⟩,⟨⟨Z468,Z3953,Z468,Z468⟩,(R u28 Z1390 28),Z2214,Z2902⟩,⟨⟨(R u7 Z703 7),Z4026,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u28 Z1592 28),Z2422,Z3300⟩,⟨⟨Z889,Z4112,Z889,Z889⟩,Z1777,Z2625,Z3620⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3881,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z2005,Z2806⟩,⟨⟨(R Z525 u91 91),Z3969,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1476 u125 125),Z2259,(R u121 Z3036 121)⟩,⟨⟨Z743,Z4044,Z743,Z743⟩,(R Z1638 u92 92),(R (R Z2461 u44 44) u64 64),Z3327⟩,⟨⟨(R Z945 u91 91),Z4129,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1825 u44 44) u52 52),Z2677,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z4153,Z1032,Z1032⟩,Z1879,Z2697⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3919,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1263 u91 91),(R u121 Z2098 121),Z2840⟩,⟨⟨Z607,Z3993,Z607,Z607⟩,(R u126 Z1523 126),(R (R Z2323 u110 110) u125 125),(R u126 Z3199 126)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4081 u45 45),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1715,(R u121 Z2532 121),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R u6 Z1923 6),(R Z2748 u125 125)⟩,⟨⟨Z440,Z3938,Z440,Z440⟩,(R u28 (R u27 Z1378 27) 28),(R (R Z2166 u110 110) u122 122),Z2862⟩,⟨⟨(R u70 Z661 70),Z4009,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1564,Z2401,Z3257⟩,⟨⟨Z860,Z4098,Z860,Z860⟩,Z1745,(R Z2589 u122 122),Z3524⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3860,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u7 Z1978 7),(R u126 Z2784 126)⟩,⟨⟨Z473,Z3957,Z473,Z473⟩,(R u28 Z1394 28),Z2220,Z2910⟩,⟨⟨(R u71 Z714 71),Z4031,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1616,Z2429,(R u126 Z3304 126)⟩,⟨⟨Z897,Z4116,Z897,Z897⟩,Z1786,Z2629,Z3641⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3898,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1178,Z2022,Z2810⟩,⟨⟨Z557,Z3973,Z557,Z557⟩,(R Z1480 u125 125),Z2263,Z3052⟩,⟨⟨Z755,Z4050,Z755,Z755⟩,(R u1 Z1647 1),Z2470,Z3335⟩,⟨⟨Z952,(R Z4134 u45 45),Z952,Z952⟩,Z1833,Z2681,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3762,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1041,Z4158,Z1041,Z1041⟩,Z1886,(R u61 Z2702 61)⟩,⟨⟨(R u65 Z403 65),Z3923,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1301,(R u121 Z2106 121),Z2845⟩,⟨⟨Z619,(R Z3997 u45 45),Z619,Z619⟩,Z1534,(R Z2328 u125 125),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z828 65),Z4085,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1722,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3410⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,(R u70 Z1097 70),(R u70 Z1938 70),Z2753⟩,⟨⟨Z451,Z3943,Z451,Z451⟩,(R u28 (R u27 Z1382 27) 28),Z2170,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4015,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1576,Z2411,(R Z3263 u125 125)⟩,⟨⟨Z873,Z4103,Z873,Z873⟩,Z1754,Z2594,Z3564⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3864,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R u71 Z1993 71),(R u126 Z2788 126)⟩,⟨⟨Z487,(R Z3961 u45 45),Z487,Z487⟩,Z1456,Z2251,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z723 71),Z4036,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1623,Z2433,Z3308⟩,⟨⟨(R u27 Z907 27),Z4120,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1796,Z2642,Z3651⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3904,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1194,Z2033,Z2815⟩,⟨⟨Z566,Z3979,Z566,Z566⟩,Z1509,Z2267,Z3086⟩,⟨⟨Z771,(R Z4054 u45 45),Z771,Z771⟩,(R u65 Z1676 65),(R Z2483 u110 110),Z3351⟩,⟨⟨Z989,(R Z4139 u45 45),Z989,Z989⟩,Z1840,Z2685,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2156231 ok2156231)
