import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2458583 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067233) (lf 155653) (lf 155653)) (node (lf 10846892702916925472774) (lf 16912449543) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1017924579749298371) (lf 69825364418639)) (node (node (lf 1433745) (lf 3195179) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 972891882211819656) (lf 6913024035)) (node (node (lf 10134659209) (lf 3162463) (lf 10134659209) (lf 10134659209)) (lf 11363464596172608782356) (lf 123709085573321) (lf 13355938164705535475754)) (node (node (lf 6375858207) (lf 3539327) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 136903762043093) (lf 9372022478413690945710))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 1785873) (lf 3288670245) (lf 3288670245)) (lf 117111747322053) (lf 140202699612367)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (lf 1053955576194228418) (lf 59930162520101)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (lf 12819259559) (lf 51132995625029) (lf 59930565189677)) (node (node (lf 10805829789) (lf 13422862408) (lf 10805829789) (lf 10805829789)) (lf 139100906021021) (lf 16711950553) (lf 203416228479026))) (node (node (node (lf 1368199) (lf 3244303) (lf 1368199) (lf 1368199)) (node (lf 58827026571307) (lf 98967321215016) (lf 58827026571307) (lf 58827026571307)) (lf 98531217785703672605851654) (lf 53332555735073)) (node (node (lf 12013756563) (lf 3391811) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 15302606948) (lf 3288703017) (lf 3288703017)) (lf 14832771277) (lf 6913024071)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515701) (lf 120960776315028) (lf 16980484325)) (node (node (lf 15235063971) (lf 16644087928) (lf 15235063971) (lf 15235063971)) (lf 12819325103) (lf 68725987057741) (lf 208915598639164))) (node (node (node (lf 1417349) (lf 3391773) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 117659824472116) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 141302345441489)) (node (node (lf 14295670933) (lf 3342673) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 139653278580836) (lf 12148170915) (lf 12148170915)) (lf 14966989007) (lf 6913040425)) (node (node (lf 10805813397) (lf 3539321) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 118761685827734) (lf 16040943847)) (node (node (lf 125905424130211) (lf 14227767303) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969646010400) (lf 123709890928845) (lf 210015244501054)))) (node (node (node (node (lf 548899) (lf 17249018081) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 11274616849) (lf 127004935774371) (lf 127004935774371)) (lf 55531042021443) (lf 123710025195735)) (node (node (lf 1695879) (lf 3457325) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 116561655005256) (lf 15906250925) (lf 15906250925)) (lf 1486230763086635074) (lf 15772459235)) (node (node (lf 14563942551) (lf 3342687) (lf 14563942551) (lf 14563942551)) (lf 103915996995749) (lf 14027432137) (lf 130307900334251)) (node (node (lf 14966595743) (lf 1106053) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 15101272279) (lf 17248919761))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 15301640209) (lf 97318121824421) (lf 97318121824421)) (lf 7822338331541218279556) (lf 9371954918371161194702)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 7315497035) (lf 59930162274341)) (node (node (lf 1270046982769172498) (lf 3211625) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 104465954128038) (lf 51133264076821) (lf 68726792429613)) (node (node (lf 1335331) (lf 14362386518) (lf 1335331) (lf 1335331)) (lf 1135011022429913260) (lf 122610379350171) (lf 206716306915384))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702001000833058) (lf 117659019165736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393167559) (lf 12986944728738332016672)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702697) (lf 16913219708) (lf 11879702697) (lf 11879702697)) (lf 15906611405) (lf 131407143526599)) (node (node (lf 6241361947) (lf 3391859) (lf 6241361947) (lf 6241361947)) (lf 2039993) (lf 1761367) (lf 16980484269)) (node (node (lf 15235113123) (lf 17046741118) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 12839366271999003951132) (lf 141304224653501))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 126455917625396) (lf 3288703019) (lf 3288703019)) (lf 99135164195684672269221896) (lf 8302034753247350751392)) (node (node (lf 1252017190627065862) (lf 3473749) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1466515) (lf 139653412798566) (lf 1466515) (lf 1466515)) (lf 16040714443) (lf 8121000009)) (node (node (lf 14832345237) (lf 3391869) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 53332287348821) (lf 17114718439)) (node (node (lf 99517413531813) (lf 1785863) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 139103322218653) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 12482723857) (lf 11745419427) (lf 11745419427)) (lf 97926090784102505085681668) (lf 123710025162959)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410282221763) (lf 15504007363)) (node (node (lf 14564139157) (lf 3490145) (lf 14564139157) (lf 14564139157)) (lf 846777897163571348) (lf 5839167571) (lf 1071986469458690250)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 123709622493385) (lf 140753462198448))) (node (node (node (lf 1613957) (lf 3178765) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 15704342545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 3391851) (lf 102814874558611) (lf 102814874558611)) (lf 104465551376534) (lf 12544200349672429731860) (lf 16980484331)) (node (node (lf 2886000675) (lf 15033475168) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 122060556427418) (lf 140754200232120))) (node (node (node (lf 368669) (lf 3162391) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 10537312403) (lf 3424585) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 128657893703776) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 130857387704518)) (node (node (lf 4093878293) (lf 3539315) (lf 4093878293) (lf 4093878293)) (lf 16711622825) (lf 12617969311018801217558) (lf 1957999)) (node (node (lf 55528894275619) (lf 11274616839) (lf 55528894275619) (lf 55528894275619)) (lf 4228358201) (lf 123709890977997) (lf 140754468831420))) (node (node (node (lf 647185) (lf 3309861) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 139650057355316) (lf 3288703013) (lf 3288703013)) (lf 119311039013063) (lf 9445746396616225063072)) (node (node (lf 14429642899) (lf 3408215) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286643) (lf 138555109113976) (lf 33538930286643) (lf 33538930286643)) (lf 8781650092566125297862) (lf 1621361843396739112)) (node (node (lf 2214846487) (lf 3506557) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 66526963769431) (lf 17114718383)) (node (node (lf 6641602578041397330052) (lf 15301640199) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 9298154428528259072156) (lf 140754603065534)))) (node (node (node (node (lf 1335443) (lf 3260675) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 14227767313) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907571876035) (lf 140202833862815)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (lf 129206509461699) (lf 8634112179769926238370)) (node (node (lf 972878685320429716) (lf 3391845) (lf 972878685320429716) (lf 972878685320429716)) (lf 12416606375) (lf 5839151123) (lf 1071985919098699946)) (node (node (lf 1318945) (lf 12080685108) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 14564368585) (lf 140753327751344))) (node (node (node (lf 319495) (lf 3293453) (lf 319495) (lf 319495)) (node (lf 828759099802173576) (lf 16912449553) (lf 828759099802173576) (lf 828759099802173576)) (lf 47834057990211) (lf 53332690051105)) (node (node (lf 10403094675) (lf 3473729) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 136353804124246) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 125909249589412)) (node (node (lf 120407194820755) (lf 3178861) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 121510599237829) (lf 130307900350669)) (node (node (lf 87650737709102135901454371) (lf 15436128358) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341871) (lf 1810525) (lf 2072701))) (node (node (node (lf 1286289) (lf 3162395) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 139649252048936) (lf 102816082649251) (lf 102816082649251)) (lf 8486430125394151096454) (lf 141302345490593)) (node (node (lf 117108525670547) (lf 3244363) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 130857387475110)) (node (node (lf 10805813403) (lf 3424633) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 122610110881943) (lf 69826438324271)) (node (node (lf 55528894341157) (lf 12482723847) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 139103053766869) (lf 2089087))) (node (node (node (lf 647199) (lf 3309863) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 14631256122) (lf 7315365933) (lf 7315365933)) (lf 972891882211819716) (lf 6778806339)) (node (node (lf 10671546515) (lf 3178845) (lf 10671546515) (lf 10671546515)) (lf 33538661834773) (lf 53331750395977) (lf 61030211084331)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 4094124085) (lf 66526426865737) (lf 140203773485263)) (node (node (lf 8412526040113757855876) (lf 15704342535) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624713411) (lf 69825498701911) (lf 141304359002361))))) (node (node (node (node (node (lf 286725) (lf 17249050873) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 16912539772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1613893) (lf 69825364418591)) (node (node (lf 1695889) (lf 3244331) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 136351925076026) (lf 15906218155) (lf 15906218155)) (lf 972891882211803272) (lf 7181459523)) (node (node (lf 12416376981) (lf 3211615) (lf 12416376981) (lf 12416376981)) (lf 11363446580124630417428) (lf 14027448521) (lf 13355938164705535279146)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 14564384981) (lf 17248936173))) (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (node (lf 3825541157) (lf 1786001) (lf 3825541157) (lf 3825541157)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 7315693637)) (node (node (lf 32437673631771) (lf 3408231) (lf 32437673631771) (lf 32437673631771)) (lf 12819259543) (lf 51132995624981) (lf 68726792478797)) (node (node (lf 15100813471) (lf 14227767301) (lf 15100813471) (lf 15100813471)) (lf 139100905971885) (lf 16711885001) (lf 1859763))) (node (node (node (lf 1630343) (lf 3260687) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 102265856147496) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 12986944728738600517712)) (node (node (lf 801725406134829203) (lf 3178821) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11215841098488869093392) (lf 15436824678) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906513101) (lf 7449927751)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (lf 16711622837) (lf 118761551593620) (lf 15906676941)) (node (node (lf 11476983971) (lf 16912449541) (lf 11476983971) (lf 11476983971)) (lf 12819325087) (lf 68725987057693) (lf 1711436585126035516))) (node (node (node (lf 1679493) (lf 3440925) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 14631206964) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 48933166964805) (lf 141302345441441)) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 128658296356966) (lf 12148170899) (lf 12148170899)) (lf 16040730831) (lf 8121016393)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 999917878962077846) (lf 17114718443)) (node (node (lf 99517413499043) (lf 14228185172) (lf 99517413499043) (lf 99517413499043)) (lf 1441185969645944864) (lf 139103322218709) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 1157564759124410592) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 11275477032) (lf 11745435815) (lf 11745435815)) (lf 46734412161093) (lf 123710025195727)) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 1486246156383649867) (lf 15369789635)) (node (node (lf 14564139159) (lf 3375457) (lf 14564139159) (lf 14564139159)) (lf 103916265447573) (lf 15101206733) (lf 130307900137643)) (node (node (lf 10671579287) (lf 139269) (lf 10671579287) (lf 10671579287)) (lf 4094074925) (lf 136903762043081) (lf 17248919729))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 15302008932) (lf 92919941079177) (lf 92919941079177)) (lf 8412634141899923931268) (lf 8265145767599913156766)) (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 13134568224772871192612)) (node (node (lf 87421711769747) (lf 3228009) (lf 87421711769747) (lf 87421711769747)) (lf 104465954128022) (lf 48933972254741) (lf 13429720636300764741676)) (node (node (lf 2617548835) (lf 1785861) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 121510733373595) (lf 141303956054201))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 14631108648) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486189767) (lf 12986944727638820388896)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 17047437438) (lf 11879686313) (lf 11879686313)) (lf 8707854109071898132676) (lf 131407143526567)) (node (node (lf 2214830101) (lf 3424627) (lf 2214830101) (lf 2214830101)) (lf 12416622761) (lf 52232775721043) (lf 139104127590605)) (node (node (lf 8338730055520019054755) (lf 1187847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325167) (lf 12839492374438441746460) (lf 141304224522429))) (node (node (node (lf 918828892453732484) (lf 3359011) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 128654940913716) (lf 3020251173) (lf 3020251173)) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 1252047976952643590) (lf 3490133) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 14966972615) (lf 8120999977)) (node (node (lf 14832607389) (lf 3416479) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 48934106603593) (lf 16040911055)) (node (node (lf 125905692598437) (lf 1785991) (lf 125905692598437) (lf 125905692598437)) (lf 4765294659) (lf 139103053717709) (lf 141304358756543)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 12483436602) (lf 127005338427555) (lf 127005338427555)) (lf 97926681079912863791333380) (lf 140202833862871)) (node (node (lf 1187857) (lf 3162419) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 129206375243971) (lf 15504007331)) (node (node (lf 14564139169) (lf 3514795) (lf 14564139169) (lf 14564139169)) (lf 828761849185206420) (lf 5704933443) (lf 1071986469458690218)) (node (node (lf 14966579351) (lf 11274616837) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 136904298930389) (lf 130857723101360))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 828759099802173604) (lf 15704662122) (lf 828759099802173604) (lf 828759099802173604)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 5570224147) (lf 3375425) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 125358687682646) (lf 16040452267) (lf 16040452267)) (lf 7315497029) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3441003) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 12544182333624451366932) (lf 15906726093)) (node (node (lf 3422871587) (lf 15301640197) (lf 3422871587) (lf 3422871587)) (lf 4228341807) (lf 999920078253801626) (lf 16711876792))) (node (node (node (lf 630813) (lf 3211543) (lf 630813) (lf 630813)) (node (lf 129204361732267) (lf 128654135607336) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 141302345490649)) (node (node (lf 12147925139) (lf 3457353) (lf 12147925139) (lf 12147925139)) (node (lf 3557187619) (lf 136354475212896) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 130857387704486)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 12617996333166656798742) (lf 69826438324327)) (node (node (lf 29140078370853) (lf 11275395112) (lf 29140078370853) (lf 29140078370853)) (lf 4228358193) (lf 139103322218715) (lf 140754468700348))) (node (node (node (lf 385031) (lf 3162407) (lf 385031) (lf 385031)) (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 1859683)) (node (node (lf 1302679) (lf 3424599) (lf 1302679) (lf 1302679)) (node (lf 31339638579237) (lf 139654620758136) (lf 31339638579237) (lf 31339638579237)) (lf 1712209) (lf 1621361843262521384)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 66526426882121) (lf 140203773485287)) (node (node (lf 8412490009117514285188) (lf 15301927012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644359235) (lf 9298167940976408625308) (lf 140754602934462)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 14228267092) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 129207314800843) (lf 1876069)) (node (node (lf 972878684649324680) (lf 3424613) (lf 972878684649324680) (lf 972878684649324680)) (lf 12819308711) (lf 1744981) (lf 1941613)) (node (node (lf 6509830175) (lf 12482723845) (lf 6509830175) (lf 6509830175)) (lf 103916399665309) (lf 16711885013) (lf 811091))) (node (node (node (lf 581639) (lf 3326221) (lf 581639) (lf 581639)) (node (lf 828759099802157192) (lf 16912621692) (lf 828759099802157192) (lf 828759099802157192)) (lf 56630687883331) (lf 53332690018337)) (node (node (lf 12013707411) (lf 3506497) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738507) (lf 1062975421309026468)) (node (node (lf 120409073901723) (lf 3195245) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 119311307415701) (lf 130307900350637)) (node (node (lf 11208532131) (lf 15704342533) (lf 11208532131) (lf 11208532131)) (lf 8523341855) (lf 53332555767885) (lf 68726792364093))) (node (node (node (lf 1417361) (lf 3195163) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 102266661453876) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489772093574) (lf 141302345474265)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (node (lf 11289668610479358230546) (lf 128658162139236) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7449862223) (lf 1071983720075411622)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 122609976533143) (lf 69826438291535)) (node (node (lf 88255274378863047984037892) (lf 12483354682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094107681) (lf 121510733455517) (lf 69826438225983))) (node (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 90673421238059478307651620) (lf 123157785346106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 118208171532435) (lf 3195229) (lf 118208171532435) (lf 118208171532435)) (lf 29140480991253) (lf 12396576851988690042896) (lf 59930565173291)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 66526963769417) (lf 140203773485231)) (node (node (lf 1368103) (lf 15704580202) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 53332690001951) (lf 17249067261))))) (node (node (node (node (node (lf 286739) (lf 141304224751841) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 17046683655) (lf 96218610196643) (lf 96218610196643)) (lf 46734143692867) (lf 12913153249393488019486)) (node (node (lf 1302663) (lf 3260715) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 106993846205060452603936802)) (node (node (lf 14563860629) (lf 3277151) (lf 14563860629) (lf 14563860629)) (lf 11363464594523139899412) (lf 15101206735) (lf 13355929156955920744490)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 123709622509769) (lf 16040960209))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 2751766537) (lf 15033171985) (lf 2751766537) (lf 2751766537)) (lf 125908377215173) (lf 140202699579599)) (node (node (lf 1204243) (lf 3326265) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 7315693605)) (node (node (lf 32437539397651) (lf 3424615) (lf 32437539397651) (lf 32437539397651)) (lf 12013854871) (lf 46734814781461) (lf 68726792478765)) (node (node (lf 15100813469) (lf 14228168788) (lf 15100813469) (lf 15100813469)) (lf 139100905971869) (lf 9150593986187843240136) (lf 1851570))) (node (node (node (lf 9740205138888510980100) (lf 3293455) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 109962437656616) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 12986944728738600517664)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 15705260138) (lf 97318524526761) (lf 97318524526761)) (lf 14832738501) (lf 61029808365639)) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (lf 1515689) (lf 120960574849172) (lf 15906676909)) (node (node (lf 15235080355) (lf 16912523388) (lf 15235080355) (lf 15235080355)) (lf 17114325179) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 123157382692916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 48933703852103) (lf 141302345375905)) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532083) (lf 136354877866086) (lf 1532083) (lf 1532083)) (lf 13893198023) (lf 8121016361)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 122060220711062) (lf 16040943823)) (node (node (lf 125905692565667) (lf 14362001415) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969377509408) (lf 123709890928797) (lf 1720444884026638398)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 12080021521) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 140202833862875)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 14631370824) (lf 15906218149) (lf 15906218149)) (lf 120410416455883) (lf 15369789603)) (node (node (lf 12416360585) (lf 3408225) (lf 12416360585) (lf 12416360585)) (lf 103915996881045) (lf 15101206729) (lf 131407411962027)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 4094074909) (lf 14564384969) (lf 15906513073))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 101716705222821) (lf 15435874321) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172895966150788) (lf 9371954918371161194654)) (node (node (lf 5570207763) (lf 3473723) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 139652204838996) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 130307497681093)) (node (node (lf 102815008792731) (lf 3342697) (lf 102815008792731) (lf 102815008792731)) (lf 101167016493206) (lf 51132995510293) (lf 13429788191944442740780)) (node (node (lf 2885984291) (lf 1785989) (lf 2885984291) (lf 2885984291)) (lf 1135011022429847708) (lf 122610245001371) (lf 17181909208))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 10994736881380318609451) (lf 123156577386536) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 10182836931262867980292) (lf 3227975) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 797232803100295312) (lf 125359358771296) (lf 797232803100295312) (lf 797232803100295312)) (lf 1695823) (lf 127008828350631)) (node (node (lf 4093911069) (lf 3473779) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 12617996333166656897094) (lf 139104127590573)) (node (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 12839492372788570325020) (lf 139104127525053))) (node (node (node (lf 253969) (lf 3178789) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 136351522422836) (lf 4094009387) (lf 4094009387)) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 10671546515) (lf 3539285) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 138554169589866) (lf 12550824083) (lf 12550824083)) (lf 16040714439) (lf 6778593321)) (node (node (lf 1302559) (lf 3441021) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 66526426882133) (lf 16040911023)) (node (node (lf 125906229469349) (lf 15033171975) (lf 125906229469349) (lf 125906229469349)) (lf 5033730115) (lf 139103053717661) (lf 140203773386943)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 13422362641) (lf 15503515811) (lf 15503515811)) (lf 112713432342723) (lf 123710025162911)) (node (node (lf 139273) (lf 3227955) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 128656283091016) (lf 3288719403) (lf 3288719403)) (lf 129207314784459) (lf 15772442819)) (node (node (lf 828750302433935496) (lf 3309923) (lf 828750302433935496) (lf 828750302433935496)) (lf 846776247694688404) (lf 5704933395) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 11275378728) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 15101272277) (lf 1153052362329948336))) (node (node (node (lf 73735) (lf 3244301) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 16643981329) (lf 792726454291169416) (lf 792726454291169416)) (lf 47834058006599) (lf 1843297)) (node (node (lf 5570256915) (lf 3408193) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 129757741859012)) (node (node (lf 120409073885339) (lf 3457387) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 12544200348022960848916) (lf 15906726061)) (node (node (lf 3422904355) (lf 15301910628) (lf 3422904355) (lf 3422904355)) (lf 4228341791) (lf 120960977551514) (lf 140754200232120))) (node (node (node (lf 630829) (lf 3227927) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 136350717116456) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 123710025179297)) (node (node (lf 14295408787) (lf 3162443) (lf 14295408787) (lf 14295408787)) (node (lf 3557187603) (lf 138553498501216) (lf 3557187603) (lf 3557187603)) (lf 6375989323) (lf 1071983720075411622)) (node (node (lf 6241624093) (lf 3375481) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 12617996332616565440534) (lf 61030076833839)) (node (node (lf 55528357437477) (lf 12080021511) (lf 55528357437477) (lf 55528357437477)) (lf 4228358177) (lf 123709890977949) (lf 139104060407996))) (node (node (node (lf 647175) (lf 3211559) (lf 647175) (lf 647175)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 119311039013061) (lf 6913040483)) (node (node (lf 14429708439) (lf 3473751) (lf 14429708439) (lf 14429708439)) (node (lf 31339638579221) (lf 139654889193596) (lf 31339638579221) (lf 31339638579221)) (lf 53331750412365) (lf 1925227)) (node (node (lf 6375612447) (lf 3359103) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 53332287332425) (lf 131407411994831)) (node (node (lf 8412526037914533249156) (lf 15435874311) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97322144410151951708749891) (lf 1826911) (lf 1153061708313116862)))) (node (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 14362001425) (lf 3288670247) (lf 3288670247)) (lf 125907840311491) (lf 140202699612375)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 117661971955796) (lf 3154468903) (lf 3154468903)) (lf 129207314768067) (lf 6778806309)) (node (node (lf 972878685320429704) (lf 3457381) (lf 972878685320429704) (lf 972878685320429704)) (lf 12819308695) (lf 51133264076883) (lf 68726792478821)) (node (node (lf 6509830173) (lf 12483338298) (lf 6509830173) (lf 6509830173)) (lf 139100906021045) (lf 136904298930377) (lf 811059))) (node (node (node (lf 1122439) (lf 3162383) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 53332689952801)) (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 129757741613220)) (node (node (lf 120409073868947) (lf 3309933) (lf 120409073868947) (lf 120409073868947)) (lf 1405189058262892584) (lf 121510330671253) (lf 139104127639757)) (node (node (lf 11476967587) (lf 15704563818) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 68725987057749) (lf 208915598770268))) (node (node (node (lf 1679505) (lf 3244315) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 109963242962996) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 141302345474257)) (node (node (lf 12147990677) (lf 3178833) (lf 12147990677) (lf 12147990677)) (node (lf 1482931) (lf 136354743648356) (lf 1482931) (lf 1482931)) (lf 14027448523) (lf 8121016421)) (node (node (lf 12684861595) (lf 3473785) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 122060287959238) (lf 69826438291503)) (node (node (lf 95119098552483) (lf 13422362631) (lf 95119098552483) (lf 95119098552483)) (lf 4094042145) (lf 139103053766861) (lf 210015244632158))) (node (node (node (lf 9961593105864873607174) (lf 3457321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 125356808634426) (lf 11879686315) (lf 11879686315)) (lf 936859236700815496) (lf 7181492323)) (node (node (lf 14429642899) (lf 3277149) (lf 14429642899) (lf 14429642899)) (lf 33538661720085) (lf 114912858317001) (lf 61030076801067)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 123709622509781) (lf 140203773452495)) (node (node (lf 56627600613411) (lf 16643981319) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 69825498701903) (lf 17249067257))))) (node (node (node (node (node (lf 548883) (lf 17249050849) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 17046757502) (lf 11342766243) (lf 11342766243)) (lf 46734412128323) (lf 12913288357932668928030)) (node (node (lf 1433735) (lf 3309867) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 139650460008506) (lf 12685025453) (lf 12685025453)) (lf 58829174300739) (lf 15504023779)) (node (node (lf 10805764233) (lf 3318163) (lf 10805764233) (lf 10805764233)) (lf 11363464596172608667668) (lf 123709085556937) (lf 13355938164155175485482)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 136904298930391) (lf 17248936145))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 15033573472) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 6241755211) (lf 6778560549)) (node (node (lf 1270031589472165906) (lf 3457383) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12819161239) (lf 51133264076869) (lf 68726792429645)) (node (node (lf 1008894837821505680) (lf 14362001413) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 851282596235411612) (lf 122610379350219) (lf 2039929))) (node (node (node (lf 13490266249) (lf 3326223) (lf 13490266249) (lf 13490266249)) (node (lf 58827831861283) (lf 116559507521576) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 12986944728738600452128)) (node (node (lf 29139004465171) (lf 3227973) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 16644784248) (lf 11879702701) (lf 11879702701)) (lf 15906480325) (lf 13208364209366475784230)) (node (node (lf 1946378261) (lf 3359091) (lf 1946378261) (lf 1946378261)) (lf 16711622825) (lf 990910679573102740) (lf 16980484301)) (node (node (lf 12013887651) (lf 17046683653) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 68725718556701) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 5436416069) (lf 9445746397716005191888)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 138553901154406) (lf 1466531) (lf 1466531)) (lf 14966972619) (lf 6912811049)) (node (node (lf 12684861589) (lf 3375485) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 1777753) (lf 16040943791)) (node (node (lf 125906229436579) (lf 14362402902) (lf 125906229436579) (lf 125906229436579)) (lf 1441184869865881632) (lf 139103322218701) (lf 1720444884026638398)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 12080783412) (lf 15503532199) (lf 15503532199)) (lf 55531042086981) (lf 123710025195679)) (node (node (lf 1695919) (lf 3260721) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 123158724870216) (lf 15906349229) (lf 15906349229)) (lf 129206509478091) (lf 15772475619)) (node (node (lf 14563844233) (lf 3440993) (lf 14563844233) (lf 14563844233)) (lf 846777897163571364) (lf 8265082710607389065360) (lf 131407411765419)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 8389107765) (lf 16711885015) (lf 140753462198480))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 97318121808009) (lf 15436226662) (lf 97318121808009) (lf 97318121808009)) (lf 8412670172896167501956) (lf 9371954918371161129118)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 14631485526) (lf 11745452199) (lf 11745452199)) (lf 7315529805) (lf 130307497681061)) (node (node (lf 120407194837147) (lf 3359083) (lf 120407194837147) (lf 120407194837147)) (lf 104465954029718) (lf 12544200349672429731908) (lf 15906726117)) (node (node (lf 6644080675) (lf 15033171973) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 122060556427466) (lf 17181909176))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 96218878664867) (lf 125355600674856) (lf 96218878664867) (lf 96218878664867)) (lf 118211393151171) (lf 141302345490653)) (node (node (lf 10182981046450943836164) (lf 3342663) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 6241394717) (lf 3506547) (lf 6241394717) (lf 6241394717)) (lf 16711622837) (lf 12617996333166656897046) (lf 9298226494919463764140)) (node (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196232862) (lf 123709890978005) (lf 140754468831452))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (lf 110514274869385) (lf 9445746397715736690848)) (node (node (lf 1237139) (lf 3359063) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 16040845519) (lf 8120770601)) (node (node (lf 2214846491) (lf 3473789) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 53332287348809) (lf 17114718415)) (node (node (lf 125906229502117) (lf 15033491552) (lf 125906229502117) (lf 125906229502117)) (lf 6644342851) (lf 8265136760400524181660) (lf 140754603065566)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 13422960712) (lf 15503581351) (lf 15503581351)) (lf 117111478853827) (lf 140202833862863)) (node (node (lf 270353) (lf 3277107) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (lf 120410416439491) (lf 15772442787)) (node (node (lf 972865490509791368) (lf 3375461) (lf 972865490509791368) (lf 972865490509791368)) (lf 846777897163456660) (lf 5839151171) (lf 1062978719843958954)) (node (node (lf 8191210140627843104918) (lf 12080021509) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 136903762026697) (lf 140753461969072))) (node (node (node (lf 188423) (lf 3260685) (lf 188423) (lf 188423)) (node (lf 828755251310133384) (lf 16644186232) (lf 828755251310133384) (lf 828755251310133384)) (lf 56630687899719) (lf 53332690051161)) (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 128657222615126) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 129757741858980)) (node (node (lf 102815008776339) (lf 3539307) (lf 102815008776339) (lf 102815008776339)) (lf 8120639541) (lf 12544200349672429617172) (lf 139104127639781)) (node (node (lf 6644129827) (lf 15435874309) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 122060489179290) (lf 140754200232120))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 138549740404776) (lf 129205167038635) (lf 129205167038635)) (lf 7896134315035445444742) (lf 141302345490641)) (node (node (lf 99516339626131) (lf 3195211) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840803) (lf 139653010145376) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 127008761233574)) (node (node (lf 85837127663781805736280084) (lf 3408249) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455804051498) (lf 122610110881991) (lf 69826438324303)) (node (node (lf 55528894308389) (lf 12080701492) (lf 55528894308389) (lf 55528894308389)) (lf 4228325409) (lf 121510733455565) (lf 1153060608667254972))) (node (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 117660227125306) (lf 7315234853) (lf 7315234853)) (lf 114912455598217) (lf 7181475939)) (node (node (lf 1761431) (lf 3490135) (lf 1761431) (lf 1761431)) (lf 33538661834789) (lf 53331750412361) (lf 61030211084387)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 66526963769429) (lf 131407411994799)) (node (node (lf 8412526040113556504708) (lf 15436144742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 53332690001999) (lf 140203706269886)))) (node (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3825541159) (lf 14362484822) (lf 3825541159) (lf 3825541159)) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 14631469140) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 59930162520133)) (node (node (lf 972878685320413320) (lf 3506533) (lf 972878685320413320) (lf 972878685320413320)) (lf 12416508055) (lf 48933972369429) (lf 59930565189709)) (node (node (lf 10625756950164884652048) (lf 13422362629) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100906021037) (lf 15101272265) (lf 679987))) (node (node (node (lf 1237127) (lf 3211535) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 17046839422) (lf 32438747504683) (lf 32438747504683)) (lf 98530627489893313900199942) (lf 53332555800609)) (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (node (lf 3288719401) (lf 15034171488) (lf 3288719401) (lf 3288719401)) (lf 14027432133) (lf 1892455)) (node (node (lf 837756402579759250) (lf 3342701) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622761) (lf 120960776315076) (lf 139104127639725)) (node (node (lf 12013838499) (lf 16643981317) (lf 12013838499) (lf 12013838499)) (lf 69823216705567) (lf 53332555767837) (lf 208915598770236))) (node (node (node (lf 1286277) (lf 3277083) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 116560312827956) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 141302345474209)) (node (node (lf 14295474325) (lf 3211601) (lf 14295474325) (lf 14295474325)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (lf 14027448519) (lf 6913040457)) (node (node (lf 14832345243) (lf 3506553) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 122060287959190) (lf 13503516619794991923246)) (node (node (lf 99517145063587) (lf 13422878792) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969646010416) (lf 139103053766813) (lf 210015244632126))) (node (node (node (lf 1302673) (lf 3162411) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 972888033719779464) (lf 6913024067)) (node (node (lf 14429708439) (lf 3342685) (lf 14429708439) (lf 14429708439)) (lf 11363464596172608782372) (lf 14027448525) (lf 13355938164705535475786)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 8389107771) (lf 119311441764553) (lf 140203773452463)) (node (node (lf 56628003282983) (lf 16644104312) (lf 56628003282983) (lf 56628003282983)) (lf 15235342531) (lf 69825498701855) (lf 141304358969569))))))
set_option maxRecDepth 524288 in
private def p2458583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cfc073891f134615dc2bc89af133e011c63dc11d0cb2157a48fcb3f01ce038408d85410abe011c327899f0af626ba423cb3f0696264c42385670f52255c41188e5123e269c5fa89a30b32327a48fcb3f0b1a327a423cb3f0696264c48f87a912ae208c4728847134e2fd44d180e118f6327e377899e908f2cfc07388470ac1247e59f834b1326247c4d385730ada267c64ec9a31913038463dc6eb136630e62128542923f2cfc073891f1753268c2bb8c88923f2cfc1a5899311d7039c5d4482991d61aac414891e967f26fc63d8b3f1871326e5e2853699330ccc3d84c23905a23bc2a64b3f98f626fc6118b3e9923325c3de4c23866631dc4d387b30ace166c2d089a3135e32441c78c22992f2efc4b34b3f932e31ec19989bf0f66159c2c78b3f134d31ee4df8c7b192b0d243d74c938ec62dd2643c58f0f5931ee4df8c7b101226ba63dcc7b132e32342cd89a3190e324640189c2991f20b44ba8c34991b0d243d94c558052009c0128c54990f0e3c2de8c8699170d2463b4c8998b226ba5d7c027004a0c0c5d682cf13362ebc1954c87804e00946214c858bf230d4641cb9f0a9932064ad88f298ff2d242a64c7d92ee23ba63dc34f0f5e31fc63d8b3f967e1ff44e34b3f869e039c63e87b30b3616844d189af17ea2cfc61a4c7f8ace314263ec3b117e531ee4d38c79869e31de2c787b298eb066408e4c738d5626ca5d9cbb3044d2c9e1d283a3164d31c62868ba698df1a243d24c6d827a030a635c5d90fa931a60f68c678d12319639786b698c7201c4d74ba98dca1bbc5d444d389a2134a630c44d090124064b1890097532ea44db4be9805200945f44c5f8d0e26ca423c6e5136e1bbc226899e904301f441088469037210c40d89050c0931761d88c3498b70e141ac4c59983626aa62bc8e512d6243262ac89b11ca0c0c3cf853298a70fdc22c4c5186861eca627c39d0fa9313609e837498971d0c0354c498e5e1e4a623c75b0fb931161a387b298870c1c620cc3d0f8130fe21286b496531d1c5944c3d961e2272611c5bd18462fd261dcb0f11cd30e619987ae986f083c3694c358bf21f82619c4ed0f2d30c6312877d0fdd30be3438c2d889a1b42615c20f179930a65df890a984f0ad40484c25904a243a611c8eb0f8220a44b84b3f967e25d2610c3430f61307e60e88b489a7134c3ee4c1d92d6226a60dc6090abd30664b58918982f11342b14c1586ee0dba609c7530d8d3046412895890b3258c42c4c0f92b2256c45b4c0d8fc2136c3ef4c0b85be0dba42dc96510b530262cb87b2980f2ffc44c4c058f52300e5e087e09803153426c87dc97ff20b44ba87e097fb0b941954bf5805200945fa4bfb86861eba5fcc1ed0d6d2fde213806a97eb14442994bf385ba0d0c1954bf186fe1f025f7c82710f92fb630d849b0b6d2fae3a6806a97d316f429b4be78ed21fc25f2c4530ac92f8e4ab8be192d625a25efc58b0f592f763ff87ac97b715f4309855e97b312742db4bd78b9e16c2451c82b11452f563a0879897a7226c5e8c823179f255c3d44bcd85ba0cfc1964bcb905223aa5e4c533178f24744a288e8914323ac48988a0978b25ac4724bc3869a1eca5e0c955177f25dc4ba4bbd8c3a15925ddc5930f592ee64ba882d12aa1ea25dbc98500422ed617482e7003d2ece4c58003130601f4101884110ef254c43b4bb186ae229e41688a6975f26344c283c3078202425d6c2d11757009c01283029753267c5cec44d17392e9e2128482974b01f45d0883e9747203c42c81269743204c42d8126973f23cc4ad897a919b254c4664b9d8afe15825cdc7690f2d2d7e5af889a97330b741a1832c972f161c5cac8090f592e4e42f8885928222125c8c2d1070a0bfa490c97712412e3e262806a971b16843d84b6f89762dba5c5c5810abd2e2614a8248970f0fb42528489082623544b188c2970b1ae435b84c70e8a01aa5c1c6b90d6e131c2144b7789da2dda5c0c25f0e312dfe3b0871896fb19dc38e86fe96f719dc38e8b1b0dfe2de64b3892f92ee24ba5bbc2b901212dd63fe87ee96e71a4c00f4b718cee1c1a5b7c4bd0f9d0d961b285b096db09441b84b6b8ff61fca5b4c7fb0fa12d9e2978431080610025b2c68d0f492d8e3fd8b618ede1fba5afc96b12ad249e4a2892696272c4c0054b5d818a14c25adc7fb0fe12d6617f81cd0d752d5e05f87a496ab0f2431387f696a70dbc0ca85b096a304f42d84b4f904e24725a6c5a3151d2d2e2a7853116932cfc4774b4789921c425a2c5670aba2be25a1c68f0f492d06408800a967f20b44714b2b801607645954b3d8bba01aa59dc7130e320a3c25e806a967316342b04b37907e2cd602b881310652cce406800a96631a5424e8716965f1a5434b801e965b002c595c057101a258c4184b25964a20f2594c74900d52c9e3a3806a964b258c46e4b238e7e1cf40354b2189362c7e31085ae963b1e8c5834b1b871e1efa58cc44d0ab92c5e2068a8e962b125c2004b1380fa20444b2883e962320fc03e4b0f904a25b2586c3fb07f21c42585c34502392c2607b8560960f083c36b4b0581c2150a581caf90f512c062b38af90a7e109457fcaff156215ec5454aff8ae215cc5474afd956615c45664af995f22bec54e857115412bee2bb856d15612be65548ab90ad22b4a57bc02d0172056c09f807f00d5) (q (ReplayFast.packedGroup 6 0x159c353882312ae0734050809d0dd6282c11d8cf386661ea2678c517101d33be0708ccf85ba0c4a353cccf14161a9c3758a3699db16346624ceb8a2614545964cdd85c20b8c00f46a7999e282c0eb8a0f129223940e686a70686337450f858b19d133762b38a3319ba286c2cb8ce98dda285a673c8030f5d337633b851119ba14cc062831299cb028c050871b0f31338e38e87be99c3028c0508cdf90061e6266ec2cf0f41336e1a8823a99b3162c2c08a17081a286a667cccf145e0734050809d041e08d2408c96510212d06051809d089a11f2409c81308122d0266bc19d166f2cdc03e4b9b8146028402e805b0ed22e6c66ac74f0f25334e383870109521222668c34d0475333e36e86df146e168c50b4ccd8ba6288a665c33705a20de417f4b9b814602843fd8b9a9993187451148319062015a663c0a301421e62662c6e9142d330e2fa8cc299730e3c19b8cb90f81330e2d78a2299830ec41b64b338862100c23e480f901e2cca65fc609144532f621b854c9977257c5e58530997325b465bc82512b21ea265ac38f0f8132ce23e8a168fc70edc3f148d592c623521d5c3f9097210b21d4c3ab00ca0ea2658c1bb063e0c4a657c7d30fa217b45944cad841e08e2655c4c3097e1ad2654c76d04261b4a43ec45510f9329e264806b0bd21d3a651c4c50851327e22986d10aca1db43b580ff01213276262842c99131db43cb4c738ed228ba5dbc05b00ba028c3a7879897672a6c3768ae0975300bc01889a10dce1bb44dc89b5167f1a1c35c4b3d967a2a4c3768a50967b1b7c3708a449233157c23885649137177c59e46658ede140c3cb43d388961b42075c3d313262cfc0758c9e8cb3160c2b040eb87a6264c59f80eb0cca265c32c833b0052009c01287a912ae208c44d8919060e0c0c1bb838f0f3a270c3e8871b0e8231ca32ccb3f0cb2269c1e989930ace15b42b889a3135e2cfc4c680210dd61b944d989b70d0e109435c86b5051a1d0c03580df0bca151a332c3d313262cfc19d8659134e2ea465389a30cca2cfa5d4cb3f0cb2269c1e989930ace15b464e46658b32322232cc58d07a6264c59f80e70dd61b944d989b70d0e1134368876d19450f4e3328b3f0cb20f4a332c345167e19644cb8665133e2ea44d3857301ce009c01287a90dc6255c4db8823041e226c19682cf06052ea659f83450cca267c5d986e3136e083c5d44bb3967e19944cf80e70dc62eda332c659132e2cfc5d989a70cca16644d18c630ace32a2332c659132e2ecc4d38b3f0cca268c2b68c6319532394411895718ab0cdc3d44665808e039c32c89971766269c1a2811d0236058433280e7008e0d1408d80d5023a2cfc0d18c55136e317c4c689850042112c2238091003e08343498239055a1b4a332cb3f066e26344d781a70ae202343324c638ada2fd262fc50d09013166164879698ab14346544bb3931a039c2c68047068a047408d81610abe062462c81a6975f1e64156878e8cb30d2c5d740eb967e03ac32c8b3f01d62ecc1e94bd1840e0cb25dbc9b7041e114c5db832c976703ac1998baf967e039c4c6898500420b745e68baf041e26dc36e89b303da0c4c06980dd003e1a2c5c24baf840e2f325d4c6e918be1b5a469c94511a5196619d899287a70cdc4cb40eb967e03ac4cb865907a6268c5e88c5491d7112c43ec76b0da10f4e1e98b3f01d6265c32c80e7004e009443e89a70f5225544ab882d104625d444d8303060e2eb4167899b06560ec41e289c7071e30d463189c290fb2cfc075899701ce160c2b0855f09d619965e980e7175d0f4e59f80eb132e1964013802500460d144c988eb134e1ea44aa895712ba20b4411882711de25d444d887d06060c1c3cf838f1386201c3fd89af138e17e461a87dd0a9a05f41dc83d30dca13645d94659967e039c4c689850042159c32c89a70ada15c42b989a3135e267c5d48047068a047408d81610346199406a8cab136e120c24083f70842112c00f806b01220824162823899572cfc654c6dd090610944d94ba9967e19644d38573133e15b44d180eb0042264c37286eb136e26cc21286870d721ad43c187450da606ec0f849838e361ad232cc567167e039c5d4856701ce26344c280210ac2157c27588eb13260d144c186590c9e185408c811d012203540238ca9136e114c106801f0d261db43694ca9930a1afc22c83f70a7d260e07385670abe23ac4c98345167e26344d7857b133e011c08e811b02c206240d348eb91d62cfa48fc2150659211e212854681d7247c2b38847167e03ac3d48957104623945fa89a30b32267c3718983136d262e3b486d293072cfc07382dd065a083c3778992902f26ec38e89b281d7159c07380011306269c2c48583135e268c07582dd065621541d8881710822cfc4c58029004a260c3d4895512ae25644168823104a25d447288b70a6e2fa44e187fb138e1f7c3f084db02fe18e403e829b07c9329e3d48bf5194b2f144ab491f908e2cfc07382dd06560ec448f8ca5134e1ea44ab89591046209447288b717ea268c0708119062206641bb83e0994b039c16e832d06560ad4651c98d130a26ac2b0855f0c3e13ac048491f908e2cfc073891f134e15c42b689af1346038408c865f0a813286145806a923f211c59f80e7123e2ea4073898d130a0084070811b0a8615842378048923f) (ReplayFast.packedGroup 6 0x1fa43f58b2f14760ccc1a087a9141e33be4ab8823904625a465a4b2f94762cbc4ab882312d233bc65a8a0e99df0b740708d1b06212cbe50f8571014602844e7805d00b626443d48c550f260cec5078a0b05ba33bc19587a503da03bc597874e9aab354c6a7864d1aaa28dc05180a10f5a1ebc3cb8597068e1da450b8a0b0dce28ba6aac0a11aaa1da43b18a2f176e35646adc6e3142d3566051809d084a16642414d578b361eb26aac0a301421e5a6a9c82d0c9a020c03f85d90bc618aa6a8c5cf1445353e416864d010601fc31885cf0c65352605180a11a9135362c087ac9a97028c04e86eb090610945154d1d81c2047a664cc970f8120b66648d1d147628fc2fa85b9014602844168d498f321e5c38d8d478ea235163de8d19992e1f72416c82d19923474327880a92eb028c04e86e91a3120b632685810f6619342c08cc9147e347451d85f50b72020c03f805b00b20d0c1d78a0f071e1f044b3882d12ea1f841d883b714260b943d688090c5e16a41b74d438c8a1f046a0cbe1121934fe04f809d01ee34f61a4811c9a3b1934041807f0bb2178c3174cd985ca0db2610c0db0629239604f809d066603dc2c1811c8d4f03dc32c43d587aa1912326c05d00b2193435386130c3a17ba353c8e50c9a286c2fa8a3f1842289c66c86a68e1b1c341ba4cd98e62028c050809d17aa1d443b08799145e200c51b85770fba25d441689550f521b743728333066e28ac5058a0f03da08ea353ca33147e1a9c3ee875117ab028c05087970f8e1e4a48bc0a30142200c3cb46a78dea028c050897512f220b4411891712aa347451b88030d4e2f5451546a78cee1bd466f87ad0d4e33643554d1d8aee1ea469e8a2b0dd21b7468e8a169a7b028c050808301021d043c987810d0e0cdc3d282dd141d34b6051809d0901347668e844d145d3476051809d0b1a120265fc58b0f65308665f864c924b256c4924b678e621e025a5c68f0e2123be07b811c91cb193402e80590be618242f8464d943617d42dc808300fe287c4728a3f0c6218cc32685d30b522d2c6108a3b146e15b469387a912aa255c416882312ea25a43f08cb50f820ec41db8a0f06ee302c50948e580ba016447285f30c1a17c2472c07f010634b431585a71436287c5138d1d1a7a0b9c16e8a370f4615a42fa85b9139e264450782e9003e3154288895512ae20b441188ef11ca2d9c2a64d3d869233fa697c7410d6d347603f80831a5a18ac2d48d1d0bea16e46974d3b8222042c0614d398032006c34c4d378d0e2e6a699c8f112d62522697c7a51a5e28dc3fc8d3316861a1c5b98a2b0b2634da699ca1b143e289c2b48511139e26445178d330d161a3400f85a3142e10dc2a688ef105a238c68880c51a6f030c08587ae9a6728bc50d8a1f0ad228ac69a8d33142d34d62888437081a15345a4852e9a67028c04e8d3107fe0fec23e4d318146027404189cf00ba264422e842d08f933ee3fc86e119f61eba697ca1b143e289c2b480a1013a1e9c2d28d2f18aa1ea450783330676282c11d823903da083c6904d2f8ad21444051809d12aa255c416882311de2394599c54d166614ba5b9c9cf13221a445b94d2d9436287c2dc809f013a19345a58c21146e15b469387a912ae208c4728d11018a045a695c2dd1a531a1c3d24d27813e0274692c3330239348e3cb87990ed21d04690ca2f1a3f1b745154d1d9436287c6108a370ada2d2c2dc809f013a047408b8333018a1ea46528d10984b30944ac4d1b86ee1f02610cc210c9e1eb2679c1d7060d3086041807f00ba016431885f30ff21eb25a5ca1b0bea16e4041807f00ba01646798a270c6217cc5a58a370ff230825a5ca1f0ad2039c2888b4b0a9e03144778d1b105a283c4aa8c5499e7039c50d8a1f0a2217d42dc809f013a347451b856d0a9e2d2c47780c5105a2554679811e9a3b286c2dc85f50c9e3086610809f013a01644c880ef0692039408f4c21813e02746108d1b146e0d3c08f4d1b81ce287c28880a3013e02742b6854f11de20b4471852f0806047c1a58a0b0dde34662418a169843039c50f80c5184228dc2b68b4b8a222d2a68bcc7d12a93456206852e99db028c050805d00b6200c3ee874f0ea21e4a674c5110a5d2f1e050809d068e32b248ec7510fb923a6218847c904f17642d74825868e0cb22c9cce9146619dc2b380c50b2628ec4128a1b178e163c2d18a1f142e1444206853311d2209c48e86ab100633925e3ca370222028404e86eb0dba282c6568a2e90530ddc3ea45938cee1c742c98a1b104b166c2cc8cc5146d164e2c98a37104a289c2cf8cc4904b159c2de87bd12da20944738d1119da287a2c9c5670b262f1c2d18a27143e285c2de840d10523442689c34d0f5d34462888530978f164c51385670b02336450d86ab0b7a2f1a687c6dd145d343610a86da9a17085436b4d09814602743768cb2978f2f1c29b4d078ba61f4a2c9c5870b26287a682c4a10b6d340e3fd87ce9a032f4c1834cdf8146028438d871d19be28ea67ec981117b0f84415c82b117933e625085b499eb17e43ee45938ace16742c98a17143614442068bc997921aaa674ccf5146e33f40e68cf91416168c6744cff8ff21eba67eccf5146e33f41a78a0e99fb075c67dc351141533e6050809d04752c3e587891a99ef0d0c16e830e99b7028404e8cda99eb))) (q (ReplayFast.packedGroup 6 0x38960238480985330a43244935928a24d24b4c9690f51388e023811e97732ee467a4e0f85fe22764ad889c926307ac35b483f92d624c2419ce110eae01f441f89651066383c392872300ad388602382389c3f108c35e4e1d8e721c4425c86b492d325a44ab4e1b831e0dba70cc7330e6a01aa70bcb230fa120f641e807c9c2b0a0c1314e138c261fca708c5c3072e1f02707c7bf0f7a0e5c1ca85c100ad38362ff87e09c17054c180481b903601f241cc057120e20e2704cbe111e11ec62c787b09023204400548c792a6231a703c0c50601231646f896511891ed62d187b49c0b10c42a94e038172056c0724e01808e04526ffc5b90fa937f63a884310da137ee02385a3023937e602384829bef111c368496992d625a43df4df58b461eca6f9c71b0d7937c63a987dc9bdf13ec592cb2500f937b620c86b49bd707341194de98bea15726f3c61d0fed37960cc86489bc704ec0cb4de18dc62a224acc95912b625ec3ee4ddf88461ad259dc37506da057459d4c4b8e8a312a465c9631195377610783289bb708541984dd98bb21f4c6ebc5b10b5e0a3c0ae8b6f00d537564b6890f0b861f040a686449ba7180c3f04d0b8d26342a6e8c45709be13b43c94dcf87862dda6e6c5ed0bd601aa2f3c5e70bd201aa6e5c06700d20e9a6e4c195079d371e2b48ce89b8b0dfc5404b839706370e01886b88987130c2874dc1859e1e924a4c9490f41118e23184610c8536fe0f086b69b7b2cf456c8dbb95221b9c5274db98e822b02613c041184d36de3b88db5878e1fc26d9c02d0062150a6d8c9eb012136be1e687f29b5b0a1c1d34dab93fe02426d4c6df1515369e0c885649b071b7c5444d738cea19dc5714d4982ba16d241ec963107934ce1fc84a097ab00b40b38b2897371e84699854c964f26d45938a66966700b4018854491cf28bc4738a3f14560dac51b86eb14161da45cd868f186d239e51788f314760dac51b8a2b11ca288c2dc8b33144e173c50d85110ada1ba450b8d730f7a25b44ad88e70a5e100c2cf8974966723cc1b588e50b7218d42fc8a3b0fb2202c6a448f386d628dc51588e50a92288c32680a3013a16e42e985d9144e2be450d85111b0628bc3748a171aee2f5451f87510bf21f744bd895b11ce23cc5994d8386d6347e68f8a3699f701f407488431282215a676c2d105fd2d9e1e2833086d733b41b58a2f19c228ac67d8ced10060dac5b34ced99da166c6c18a3f1b4b1ff43d64d838b72288c472836b19da173c5138d83145e15246ba8a17086e15bc51d80a30142027c04e808101061f642fc8da50f261d443c08cf50d1225ec35a895b0a7a23cc2a980e7022d369638d872f14661d4c6488cf49b471d3c6c44d838a92360c5154da18e3a1ef26c1ca2f0dbe360a6cfc5b917e1360e6ba8a1699db1934051809f00b201742f988091b3d0dae676868f144619343d2836b17692dfe3b086d086d71a3c24e85b71b060dac5bf4c49814602843b08c489b3f16843374d9d987614ba6ccc95b11cd36563b987ee99db3654472805900ba16e46cc8a3b0f5a20242f98ced12f225ac4b48cb5165e283a676c809144e1ff451f85f9186a33b41db86871b3735e45094d9990061eb26cacd9100b201746ca865b0b3617ca6cacd911b29246e4ad891a9b2b028c05087970ed228fc6ca85a1144d36564728a3b0b7217e46a44d9190063252672c8f7122625fc3ee48e5943e239451b858f11ca28dc672880311ca1eb451b4d898f021e4a6bfcb2f146d339650f88e5146e33942c38d3e99cb287c4728a3700b201742f985811a7d23464ad88d091cb287c02c805d1afe33946c488e50be5362e2bf8b189b131934051809f1b22193432d8d9299cb362467287a89b1319346ca4d85944e173c50d4ce59476361467287a7101616e44ab896b12d2193432d855f0aba03f465a8a0f1b1611346958d889b2f1ba45154d8b945e1b8c36e8a17145611146c54ce5947619342dc8d950f52255c4b5896919ca1ef26cac5671b2703dc2af4d918b1219ba6c7cd87145d35fe50f864d1b1e15942af8d7f08a62ed43d286c917a935fe511864d139e020c2c6845907fe35fa6c7c0f7143d36166c28d238ff6348a6c2cd850c9a028c04f88010cde1fbc2c287691b1b357c50b4d8580b201746c285f29b1726444e7801f176a2d926c2c0a30142361c51787690f26361434786d10e5e11346c4ccc5145536165cd86871b09361e36e86e31456285c2bf8d6e9b0b1e9432683218ed21fdc19086d29b0701fc02c8d7c9aff0ff42db8d7f0f4936063d28bb59322273c5da4d7f80fe01641728d7d85d204fa6bdc2dd0f4935e617287a499bb26444e78cdd0f4935de3fd87690fdd35d6051809d139e020c2408483082e11725b3c0a3014202040418bd516ce1e626b9c0a301421c6c38e87930ec228ca6b8c2090da535be3718ba7142d35b619187a4974f028c04e8ba6994b32942974d6b85c61e92670c74119c135a6201852e9acf0edc3ef4d658b3e285a420c84100f931ce3cb86e318e5358e3a08b689a47028c0508d229ac330a43224d5f8dc628ba488c9131221353e6a78a2e9abb006c09e8d049ab31d8c3fb4d5596f21c026a9c41f0d69353e3438a2a9a3b1c6c3c94b2f813e02741a7859b1a3920b638d86b68c9b354c6a78d550ffa28dc2dc864f144e20b450f864d0ae2) (q (ReplayFast.packedGroup 6 0x3aee07b832a9d6f0e04756c1d305fd39c66a68dfd9ce23ab46fe8ac89d0715a4288897b12fe36646408e8310d537f65658aaf14c6398464a8af91d6e0b4454f8a4b158e2b1428883391d4a1ea456189550d0e31f45df854d1bfa1f72611cc2312a93ae648886429d6b1a2439b87110f9e1f445b78eb49d6f1a2439b87cf0fa21ad42628eb582d617ba759c81910ad3ac67588aa10ad62a3a758c5690ade2a22757c82b13013ab65658a63157e2abc168851b14960edc19a8379186a3aae4bd89791302227444b882b1d530c041ac83e1028a02a40b78ea7824e033c426885c9d4b19f43a988a91d4725e43ee4ea189da115a74fc6870da13a762128a9a9d3721fc407868304953a6634386b49d2f137c2874e958dd62922749c3bf077a2cda748c7a30655394e19c8e529d1f0edc746cc8f12a909ee40c884e83ab07541bd82c1048609ea745c81110a603a2744c84d10693a1e04d80970c913a163758ac69b63288c6d84e839222153473b86429d03104c00588c89cef0fcc26785310a5e032423084ab1ced39fe2d187ac9cfb22644bb4e7b85a222a273cc81510b909ee390827a9ce3298c7388ac09cef104c46188cb101e1a042204e75915225e2739c67b0cf219d401d852f1a22103406484410016233a738ce61159639ac5254e6f8b7639b6207852e9cd70edc60389769cd3216c5884e679622212c0664e658dd62b02731c33b066e29024bbc37912ed39865658abf1cbf17e45574e5d84a61c5272dc54307ee158272cc4e109d6120272bce3f07fe158272ac37f07bd2cee12f8b3a9ca71ea457e8e518dd629342b88a489c9f11d43c94e4d949a15ec5224e4b95c21bac52c41cb85660adc0e54e4984261b6a723c25f1c321c4a722ce190e21390e04784e71c831c644b182609c7f010c01f85609c7b13ac22e4e3b876e1f8271ccaef0e3a2b826e1c18f027d34d62c98a2a993f2bbc5708a0786fe338a501c02f1b8527fe045863093f700bc016831293ef1a5c316c2e10f4918a6316808d0c5127ce04480850c6127be34a87a493d7108423d49e78d221b424f1c09d0069277e2a181690a7d262632685d71311276e07e832a93af09f438949d3929615c400f49cf94ca29842b88a6c939b010c02086da92b706f44ad49c583ae2e424c4c5a70bb6258c035498586260c4414581f292ef0b4419a81d705fd25ae344841f12cb127420049638e220a0c38c495b84fe07c24a9c691193d25462b58d34803f26a400f494f934a25424a6c9c5129d252e4d8894c929327044a54947939225224a2c9bd128d25064d08944927726644a0492b937224ea48ac9b51255244e4ca8914920f267448948fb935a241a048c991012123de4c888fa9163263c47b403d805600f2019c9870065012601088b0806b00ac0244023812a00d401140919312024200bc0170121005600a80908027004c048401f93ce007a4a8c9e3003d253e501801e929b27bc00f494b93fe007a4a4ca07003d251e4fd801e928b277c00f494193ae007a49dc9f7003d24ae4f9801e922b274c00f491393b6007a483c9eb003d23ee4e7801e91ef273400f4087810e007a042c085003d010e021801e8083010400f403d807a007a019c033003d22c64c2801e8113022400f403f807e007a02bc8b100ad002e458800a914b22c4452407d920e01f240ec907103920de4a08836903f250440f481992822062447c941111d210e4a98842902b254c40a48d792a624aa437c95310dd21564a98854909b254c42648c192ca24ea45fc96511f522be4b288d691032594440484b92ca212a422c963108921fe4b1887e90e7258c439485192c62142435c95b10d522a64b5894887eb25ac1fa415792d6055a44bc96b1151218e4bb8862837325dc0dc4895917e22ba449c91311ed09ee4a2827a8f4325443d04889929e1e82435c94b0f41218e4a387a090c325343d04685922a1a121fac8c107e90b6e44b82da908b224c16d4843912a0b6a13dc88904f506e643581b882af21840ab483b90c6055a03ec84500f920de421807c80af20ec02b4835906a015a40fc83700ad002e40f800a903b207400548199032002a40ac81500152e0634b8b809c3b1a4435a4c9f802e327a581cb0315a537460218dd096031e9c580480d804e20326fdc6891c392c9e3a08b2699630b9c6584bb781422eda609c67d18251ed61a887b49b9f010c6e74ddb85ce376a654c3511bf531563498ca8970f15c462a42c381320b0a0cfc097033d033e01280ce83b7009c0ed40e9806e03a2100c0390401080e01c8202887f00ec21f444180761102209c029082510460148b86808b00a420840238046011227dc09b09f5033601280cc8987028c2614d3f8b1e34fa629c04318a5328e0188ca2993b00c464e445d8086117222bc04308ad116e021845a88b3010c22c4049807a0122287c0a30a1d039601680e4859b02841664b8984d22e225bbc04316ed10a6018842883f300bc0fc41a7813e069a10cc041043110b6018842c885700c4215442f806210ba0fbc02f03ed07ce01781f283eb00bc0fa41f1805e07c2701c02d1c0534ce25c8d32875700c41d5480d8cea19fc340800b03b620344b1886c9c6f0b946ee4e3582d617cc719c069075d38c624d85ae9c5f13bc27087969c5b1e4427187989c571ba45444e298d1e1b6a713c6dd1549) (ReplayFast.packedGroup 6 0x1b945744f3385ce0ba44a34f2d8dde2a6a1c0cc9507023cb47318a549e6303dc7954f2f949e17d42fc8a4901ee157c2c686e914893cb619a83809e57163422685609e53085422a8ef69e371b8457246858b1a15721f7c5770f52255c5e28f1a85fb15dc3d48955177e1f842fe85ff0fbe255c60e8eeb112e2f140e7802705a23ca444b8bc503a6073c0eb802705a216ec7798ee910722c4445487590eba0a8434283ef06ae0bf42994f298a4a3ca4289852f07de22a2794c819102a217c420812705420d7a78dc83d10822c444188ef3080e149440a4f198f52255c60e8eeb112e0b443e887cf06ee16e41ac83571dfa149628a80c91975101e28984070a5d0e0664a83811e5217e42fa82d1076e0de42928f190dd625dc3708ab911322b9407b88a70aca0d64229845502421cc43a38d049e330d4c468cf1300b2016c4728f1a8a4b32541c083b71e463c643ef44f983ae36644688c110f5227f451a8add157203dc2b2855f0862163454b822510d611a6297867308061aea112c0271dd2149427c822508d13ca67918e3a9e4f134c3214f258aee1ea2791c97b113a260441583b706f20f7c790c22119d90e061688a0913a229542bb83b706f20e043d487df0fc2255c2ff85fd183a225c775830106b20d5c0648efc9a7f34fc50f4f1f86b204842d84f1d8d1e1c4a78dc3a70fa53c4e7898dd70bbe2ca278cc75106a61f443e785df074e3c5e14387909e2b1d443c84b93824e2e4c1254f138e8226d2788c677156d3b264c0882b1d913a6e2dd852310623a6c4354f0f8a261a0c4354dd98d2e09543894381930220ac4bc889712f622741bc83b713a228246768f0907023762786c3b71bb21f82785c5110a9d3c261bc819b07c10e061c082d104d60edc1ab4dd992f622747758981105625e444b82d1076e0de46ec83df06b20c0403d888f8152049c42f888f05853c1e288886a9dd70b441c18e6981960c026ecc981105625e444b897b113a0b441db837906b20d5c18083df0152049c14a8e688f6335343d88dd91dd62bd277bc01700260102775caf114ae2aac77b85f50bf23bac55d4f058602051c1ac4f038e0212a43834ef79556295c57883391d9a25545df87dd0ea23bdc56f86e50dde2b9c54c8687084a1b4c760c6b90d6a06ec7604f0190b62204125835d1dff02a40934c658d0e319277dc6890e761aea77cc6870d6d3bde3758af09d9b1ea437586e50dde159c2b88adf15ce2a647668aba9dd71b943778ae71b162a62762c95712c2307444b882b1d8937661a98dd9139228fc52c8aad15e617643e987cf1bae0a3c3758ae10e6e3bac1d34dd99bb22aa45238eab0bf23bbc54e4ec585a20edc1bc8ef89bb33b1419a8ec50bb21f4c3e7828f16660d4c5ef8e3b0bea37642d885af00ba020c51b8af70dd6151451587371a653b162ec87d306ee0b4452a8ec512f6398c7544ec58bb22ccc5058dd70bea38ea754c89d18220c043d480c50ace15023d8cd4d0f62355c5554bdf930220ac4bc889712f6227416883b706f23aa23d8c3530f6228fc6a48aac8f633b1450d89a5148e28644f08eab0bea17fc2fe85f9153a375c2ee889b0f623bdc551874d076e3bec5ef4efd85422e9277dc37905a225ec4bc8981113a225c4158ef986020d641ef83e10152051415f80cf109a21023d8c3330f613bde50d89a51d5617d42fc8a9d1bae226c2ef85dd1dee25ec5948bdf8fa20a1c1db87df0ea2163c5ef87951d2e15726ebc7d31bae1f3a77bc89d12ed3aae16883b706f20cd475587e09deb02a47534ec586a63b146a4c5d90fa61f3c1478b331bb2352439b874b00d63bae0ae81670b6a1514773c4e71a653b162ec87d30f9e0a3c1a98059074d35262ec87d30f9e0a3c5998dd91a92059c0358b6f0b6a02e46e14d49851e176459985410a8a165c263842b00d60fe46a44d4d94c6353455f4cbb99761ea258cca4d0dca2c645674eb5912a26026fec4030a65353656582d11a9a37f45258ee706723ad42ff85fd153e26ac4f48a2115921bac2bb8ac10f52255c4aa8bc5183a2efc7758b1110823b144548ef11de614bc29883ef019220540d78cca9de716fc2dd8b349de30ce475bc2d11d6d3b1654f89e91356144c28a8815039e332a75aca4b06722a7c2bb87a912aa2efc3ee86eb15822b243a88eb5158a1d4c7628ac29ddf1bac37286ef15462a945448687089a1d0436b86b50d6e10640dd894f1ddb0ba43d24eeb877a1f7c3a887591d6a2b12774c1cf03a633aa773cc87158d3b962018b3e9dc7144c28a880e9dc316ec7674e4d8dda2a326a6ca4b1c9a37f47328d4d158d3b7e51689f5166d3b763778a909dab3b5435b4e718b06364a726ce4d0bea39c46fe8a4b158e3b646c58edb8dca2b0a76cc6ef151939367268aca9daf160c29f4ed5839a332a769c6e5159d39367388ac91c9a298a766c425173a11342a1810108fd39367668e3b12f630445638ed10ace36cc7268425174e14fc6e6874d0d7a0a2c3e84e4d8dca3932768ce630f513b3e27c86429d9b0edc1bc87e112f6260444e8c1110563b343438ecf066e332c3d483df039a088435c84251c993b3e1bc8a55066a1d0467681cd0d6d3b361bc8ae514a20cdc765cccb1d9308841ef4ec786721ea2762c687185a1b4422a8ebd1d7d3b0e35c86b51d830a340f84ebf8e821e3a75eccab0a1d)))) (q (q (ReplayFast.packedGroup 6 0x21b41688381070a0edc7bc8a471412264c7ba87e112f625e444e8be1112e32d470887bf06b20d5c2e0826f106a21344378f8a9f1b00544894f8b84de3e2c0678305035a3e227c5c00501520c147c4c6a503b53de619a8f789f0702a40674f7f802a25227bccf7905a20e147828f831efb3c141688385196a1efc2dc85c117623df43f0897b12f225fc44e889712222eac1808359018a02a42a085671d0e3a227bec5f90bea3dfc7be8f879ce228727bec5f90bea3c147be8f859ce22792782c2d1070a3c127c1c96d12ce22744538bbf06020d643f080a90bfe3a9a7c0c84d019d3dfe73889a69ef33de47bdc3351ef53c16708896d12ce22744538f049ef72f7c61a8f7a9efb17f42ff82d1070a32d43df85c117622cd441c8b11127a3df43ef897b12f2227444b8f4706b13df616883850eb20a841ab872b115622744e24bb185a22ec2744ce89019d3dee7b485f517be1f827bcca1913462aa419c8f790f5215ec57c86e515123cc45524f7985a20e144ab895517c2307444b8bbf196a38441ac87e10b8217fc7a34f7792e224443224ecf8b823b3a7bac5f50bf23dce7388a48961f2c3c3df4f71814e14642a74f6f8ea62b927b6c4f70c91088e11183049ed71bec1254f699e7a2a727b3c4250d793d9607b811a9ec717d42fc8e7115713d86212853e9ebf33b475b8f5d839e2cb27adc519015e153a7acc41f0a7d3d1e1688eb70602207c054885f024d321e5e98ef090db0e044368ad714b20cd46434f2f82e61912643c5bd196a25b4608889d1b320b441c28f2519da271457981cd15c2321c55e85111b8e32667a3886a90db0e041db886d149a3264797833505a20e147ad87e112f625e444e8c8117c2225c1808cb506b2148c29481770a9e3d627adc6031eb3321c5584f2f949a3cbc19a8a25135e0b441c2882d1eb21f7a416c2d1070a1d643ae82a115a22b3c1ab868f1156225444e897319da27143df81cd105a2b32797ca4d13da26bc51283351e5d1bf6168896d12ce227443588a706b20d5c0db86fd049601440e9812701920c12797c2d1070a3cbc6068f5992f625e444e8be1112e3bac75b8cb506b217147aa885910613cbe1688385106e20f442f8d4d196a1efc2e285c710622ec675b826f176222626a6c2d112da259c44e88a71eaa0d6264cca4d05a20e1456983390dd62b3464c895712aa2f8444b8bbf0f7e0d5c3ef871b0df208f43a88f4b0e262b4264ccad3149a146c58186e50dde2b3c7988a8e90db0b441c285bd196a25b44b3889d114e2efc1ac83570fbe1f8415085ff0bfa21b46a685671e5e28244e8883710be32647aa4f2f92da0e1419a82a1113a0b446768eb706023d540e7851f10be21ac44286fd049535362de8cb512ce2efc3f085fd0bfe1f7c1c282d1114e0d5c150835912e224444b6889d1b322fa47a68d4d1412274441b8b1110be049c06583050a6206b47a44d4d866a3532789c0cb060935366cc8f4d0fc217fc2fa87df054230d444e8ced1dd63adc0e78f3d1e2521b62fe85ff0bea16f465a896d113a366416883851a9a28244e88a55107a2c442bb886d10b63d340938f2f00a2032c34d8305035a076a6a6c51b1a9a3d5e2b38d9315f13d561688eeb060203240934d4d8b7a32d44b6889d1b320b441c28be91a9a0ce44fe8a351622216c7a6812701960c1429881cf1e913d3628a80c90a6135362de8cb512da36645f489711222259c5df8c11113a0b441c28f2519da3bac75b830113fa28d40e780c91a9930063008c009e4f13642a64c838c02320c6234f1393ca28746a6cb271a9317f47934b27907a3d34588438186a635341c08a711482283c5378f1314be17646a487d30f9e29b43758b269e273c4c64a8a6c9ea719dc5354f518fa61f443a6889a9e2729bc5328a410aee0edc3758f129e2f16346c94f13941e266473187a912aa2efc3ef87e10ea217d478987d11e2e1f3a7a7c6eb14cd3d364188407102123462fc8f0a870335341a982d107022b5c56a89b1144e29344688aa10bb235243e98dd715a60ddc2fa83391c763aa44bd48d1992a23427a5c6870d122b3c79dc75315a13c6619a8379076e0b4444c8c1d114e2efc45a835906ae1f7c3f083e102f60a8426d8145828a3b2641e8b1990ca067a468ca4d15ae0cd41bc83b715a62c646658ec9149a2b5c56983b7066a1bac566851b144a27b43ef87e111a22be43a08f1891a32b5c52683b70fc217d43ef875115a61bac51389b106a615244688dd70fa23c5e78b889a9e33136c1bc87a91e3225840ba88bc96332b4c28d889911462efc4b087e116061ea42fa85670f6315e458c8a8e87031ec41c08f3b15e93d26289851510213d1e3398f4588061ae27a1c83d1622210440a88311de6101a7a0c1c304c13cee52b833514ae3cec64a8af09e7f17d479ec58f1b253cee51c8a010aee1ea44ab8c1d076e0bf617e8cca87031ec41c08d4c9e6f1cdc21cc6890d6d0e061c084389d67144455e443994b210e464a8af2887328f450289c705a20ce42bb87a912ae25845e28c1d112e20ac7758eb706f2332c18081cf01923ce421c8f09024e0d6221cc3390aee1ea44ab8c1d05a228f450289c706f20c040648ccb039e3adc775895518fa0ecc1da8f3707de2af42fb85110a9e153407484391d653ce642e885f102a207c2dd84069e6f3cb407b8f2b1e6b) (q (ReplayFast.packedGroup 6 0x292274dca4b076e1f84168837912f2225c1ab835912f627444c98a091cd6292474d858f06663cf407b8afb0c3e278c786c11b023a05840d34e9b85a20de41db87e112f2225c1ab8981105625ec44e8ced1e1209ac7864e6b99020b442b485110a9a3d6c785886b07e605dc0db8e8a9717088c57b8a5706a639ac2fa85f9149629242ec8581171616c42a0818b017a037c09f4e6b95ee088c52b83b70fc2292c2cd82d106f20edc4bc889706b204842ec85b50b62150429f83f909ce03546998faf12252bde111838115ee200c5558f85066a0edc1bc89c3147228041688e6b0fc225ec4bc8981113a225c4158eb71dd633b4180835906ae0f7c0e780a9057e3a6c7418c8b15753ece288854c9a7b03dc2c78d3c95f70d246fa43198d1e1b4c18c87a495ef146c1db8fb315ee1f8461a85f515f53ece111880307013e162fa85f91f093ec62cd8c8c9f57165c7b04f859e7a2aea777cf850b5d088e1c082230f72202a766c72f0d69370e2de826d99de3c92111c22312f622741368ad5149a2b4c37586e5159a370c567426d844609b47668a55066a3bba791c95b0e2d3bf60658d109ddf088c1368ecd1e46295276ac0af06b13b364bd8c111d9a295c55585771d8d3b364bd8c111ca6291c2bb8ed09ca73b1c2bb8eef15f109b61368e53158d34be3438d2e9d972bac33b8adc9ca709b4525822312f62604415889d06720edc1bc8eca9b871a1c3a08ed484db088c4bd8c1104da295c57883391d9909b628d822304da295457bc33517bd09b64bd8c1106a609b45c38a490bb2160c2a080d501be14fc5998e710c3603dc2b083f71b86010a136c51b06722f7a111c22304da29345698e3b0bea2bdc7308ed31b163eaa57bca4d15aa394c2c186ef15ed394e56a8a4d1f62176419c856716023bf47294fb18bea2b5419c82d106a63b1c4ab8c1d1d8a16647d54faf85ce3eb634b87a49f571bbc5474f9d85ce2d927ccc0e90aa93e1e22989e69f0b063c2da4f73842e1b4a6e1cdc305ce16d43d286971a653c8610b86da84db09b471d42fd85fa1ea2136c2231ec617e42fa822304da15ec7908a5715762a646c58f578dca2b9a790c57b0ace17e42fa8f7315ef17d419c86e5076e2bdc7308a8d1b162b0a57bc2d106a617647628b330b6216bc29f85411132048425c815b114e0d6457b837700b62ca43ea4efd8bea0b441a98957183a3b147388e609d8b1764599853f0a8216c42d780c502b602e409f83f909720c04046807f06ee128459187d484db088c2fc85f51eea3e1c1364c2585a2309257dce71157509b62fc85f51f0a0ce476385fd0bfe146c762422384462b4c71d85f5149a0ce45508a2513da09b46438ec712ae307444b83b70fbe30341bc87b185a20c041ac8357019205ec77e426d8ace1ec457d4223844609b217ec95f12223a1a136c9e91442292c54f8ac7076e0bf2111c22304da38ea705c7370fa930961c18e0a84db16e416885f5184a295452385b1024227444c98a090c6e17f42ff83b70fbe09b44558c111da109b61af835904da0a847798b109e3b12d459a4c258c7217d42dc82d10b6204841db837906b2229c459833507c11f1e1bc835885fb0ce42bb8ec712ae307417e4525839e0c0a111c22314aa291c71d857713a2264c50482d10bfe17f41db87df1cc60de429287a912ae2f1460e889719963bac1ab81ad04d60a845934223844638ea27cc23d0e25088e2fa85f904462aa454e80f70abe16343778a88844717d41c08f57076e1f7c111809b012e28d43258c251d8d088e16887c7113a13e41c180cb04463baa27cc7c718223b1c578889d0bf217d41688379066a25dc676830115ba07343a084f88f8f1d442fc85f505a222ac7908383190e0d5c1ac8af1157208f409080f70b6216dc2af85650f8e17741fe84e50b1a116478e84a09e4322dc45585fd0bfe0b441bc833507be0d6415f8f2113fa2c4442d81271eaa22847a64f219d8e255c60e8f209e7f1bbc4ee4c8786721ea45af8eea90db0ce4643438190da0e045388f3f1f3a3e627d3c3870f7e09bc1ab4f9d9aae297a7ccc86d070229c479f8a5f1f3a25e45f08f990b7229b452086eb0dde3e9a7cccf9914d93e7643683811f3a29c27d4c35706b60b640934fa794ce29742cc8f609f3b3cfc52f8a651c7617d42fc8e7114c13e6652087bd0e361bac37286ef14ce29a47c98a5c9e7f3e745328a6d0b7a0edc79f8f9912f13e767318f9c9f4b1bbc52e4fa3896e143a7ceca651f3a29b41db8fa312ce2efc79fcc350fc23cfc5304fa39f3e29927d0ca0f0026005c00a893a9f3f16f45f84f9d94ca16f47cdcf2512ae3e665f08bf09f2f15c455e4f958b7a2a7a7c9c687187d3e467a586b69763059408f486d90da2ec452c8aad1f220ce46ab8af2815f05dc05781269f2321b45d88ad70702296474e8af31aae2ab27bcc1810bee2c4274ecaad05a20e143758ae11ef225b444e8c1106021ea406285670af63a742a14f798dd62b845568cb50b723de445189610f52159c2bd8f6115353de61c28aad0dd62b841688301018a15142128f2c976321b41c08f79149a0edc19a8ba5944a26bc4f682d1070a2ec44b68967113a229c5df830106b21f7c3f08c0d028e02a4416817b17492ec61688385196a1efc25a8bb11f1605240a9835906023e3e44e88aa9f17172440f88fc9ef3) (ReplayFast.packedGroup 6 0xfdc22e4fd38a1a19c27e8c36f05020dd214ec29d0362092270acc0b06e60ac470a4fcf8f3a0bfa7e6c4a500893f2e51380150026252a33dc67b05a621aa595c1d116552dfe3478b7e9f930e5439487be9f8f19ec16988a89f8b0d0c1944fbf80762cd47df4fc3860222842984fc18d221a4c4a24fbf89ae06045884fbd841e0d1c11b4bf78a82150c0b58bf69f77011c23f4e418f4639027dcc4211d913ed600a8017007d3e9620186bc9f271d843694f9192da32d27c2c02d0062151a5cac5a117293df621386b4935b174c51189ac9ef71d043e749ad935a179a7bbc8070f9d3dd640387d29ed7178c2e78ac89eab09ac1ab4f4f8ada3c2a135c1ad04d6092a79cc1af03b53c4e2b68f018a22153c774cd170f513b1e0bd82a116213b1631a8f8a9d6f22544b94ea98a663a765e588889ca714445234d4d87fa139422b4cbf8b3a1eb264fc6150c223bda5f5c74b17d5326664c809f014619343384c99813e028c3374c87807600dc2a84b5f8cfa22a2469c05711c10e0616883831e250c664bb8ac0818f16442e78f60806b00d45388a65018e0e0418c85f50bf23cf45304319876e0dfc5328a410fc225e45f08bf10f7e16e42de871b14be0c6452e859b0a7e150406a80df141e266437686e714ce29a434386b7083e109c49d81e500d50c664bc8be117e216f452f85b906fe3eac5338ce314d6234c3b0831891a71b84534431986323022436c5c307130e243e046fd921e375476788308703031c3dc880b070113d613b87be88d31c943df40c7806a0e045378803018d10ce2dc8828818f00d45208a6d0dde00d45368e63006a29745368a6514de031c52f857714e21ea44aa8bbf076e1f8461a85f51e2e29821ecc53f038f0fe425c842a818f00d45368a411e9e00d45368e63006a29b45388a411f4a031c2ec8a62818f29b45328425018e3b244bd89cf196d031e2128ec914c20edc61a40358446031c52c833514b210cc5798385006a2b844e288a312e632d43df8c9f0e362b5c2de8aad0b7227242cd84690a7e03543708ae90ec21a3c3d28b0d0e26071c4e6403594b210cc5798385006a228c4b98cb50f7e16e456b85bd155a1c6c51f89c90b3611a429f80d501be107c213894700d6089634681e50d6d00d652c843315e62b5c37e8aad006a15a42ba8abd15360d2465f40358b7a32d44b68b91039a00d42fa82251b320b4464c852e806b271c52c8b91039e16f465a896d1b323bac51e8eb7140a0e14168830101923ce44b9882b018a350427a819b07b20f7c01a83b30b462c9c27b8a9a87b30f646a646fd94b210cc7d88af289eb3ddc65a44698b721502219cad70672370c74e40c784460e0457a8803018d08962888f3d157900d651f83e70692066408f8df50069031e1118af31c96088c57a8ad714b22bcc0638e5312c220ac4ae88d312ae30745e28aad0aee321c4aa833905a210cc2fa874106f2332c18081cd09ea11a43a081cd155a28f45028511157a1adc345868d128e03c42b2855f086216341128a9a89eb18e411083e68867088c56b8a5915e6394c4af891112ae225c60e8bc512aa2ab44e382d106720de418080c90aee321c51e886d140a332c0e78f39039a1d0421c8aef08661914321819b09ea11a6234886289eb332c0e783790aee321c436833905a23ba47aa84f506b20ecc1f744338b76148c41a88630d062052063c22314b22bcc19c8af515ae1bac570874116be255c37e85f51ce217d41bc82d10672307418080c51996073c0e68ef1112e1d0428d8a3d140a271c56b83531cc22af42ec8ec50b5e16c42a287d50b321214090815d08062a6c79b8aef06b23aa41d980c71ef2204421985170d060fd2754c1210bf60d4c1ac83b31ef2212c78080cf0dea0294699808d027d1bf61118a5915e62bd437e8aca96bf1ea42bd86e516032a6c7c98ae88dfb0ce41bc86eb15c22b5c1688b010b061bf44168a9b018a15ec1808b5f1d8d2c061bc833905a21764754890f0dd62b8428d8a05138e2b5c55e8b01170e255c4aa8c1d18fa332c18081cf018a3dc4416859915363c640678849101e3d1e2198fb69e3306740a986449e0b1094764c57f0a7d2e962c18540905b17642a046fd8bb23d82111c2d10702088c37e89ed135e2894526880315aa0e141db8335174a2a8478287e1181a1f7c4168f1912da259c4b9889d114e20ac775835907c205ec7644f19876e26bc5128f050fbe0cd41c289ed0f7e1c6c78c897717222b340e68f909e0b0cd41c282d112f625e44c0889d17c2225c4158eeb196a0d641f085c502de3d1a5d2c335076e2e92755c1b71ed52e9628d8ba497bf22741804af782923e2a37ec22315ee1bf45ef8a470b7a32d44b38bbf076e1f8461a85f51f092f7e37e8223076e2f7c7ba87e097bf146c5ef833317151bf657b838504460b4475583b71ef616f465a8967114e2efc1ac87e1186a30343ef817b0bea3df478286fc9efb3cf44f246fd85a2259c453835705420d644b6889d1f6a01f441b8b11110e217c37e85151e92049c0e78f12987b30f465a4f059e7a287277acc3d06013aae57b838505a2146c75585ff076e0cd47828f7d12da259c44e88a706023bd41ac4eab8a363aaa7dbc5170a993ed6012802706093a6e64085549a8332d46a086429717166c3d94af784462bdc5c58a471d3617d42fc8f859e7a))) (q (ReplayFast.packedGroup 6 0x255c5f087c112d216e438d8c1b8b5e13bc3884b3f8ef218843fb4b3382e605d43f049bd81ee162460d4061806200bc8078060905f0ad410c406196662724006800f0022253466089c1205e24ec010806100be00c401786bd075e1c6c39786b9167e2c6c4de8673125625bc4b38753126a2efc6b387010fbe20bc4834b33998227040308031005e1ff43d78b3f068e400c1e583cd059a02445998e2f16e937ce3df8be111693306008800f001a37cc6608912a007008400787f10fe62ccc3b8819304320cc26f9c345001e0034008903512760cdc6f98567006200b4015802f200608ec3c69004a06b0084016802f20670cfc1894df3802200340078021005a00bc6f98377062a24ec1c7894d0e82400a6f9c031005e37cc819429785460a5a0d5c1b303560bfa14bc29707bd40ce008800f001a400c3a08969129940c6800894889a3192c26884faa05f0084016802f069e0c4a756c38b1d5940b61c582ff04e309c41ef502b841a1b62814c0cf0601409e3b487f6a04b160c2a150238b7a32d2810c25d06e933be2de8ceea03f15e43d4501d84ba1c6280dc25d078e0dd25eec5a117b940661c783dea02f098c1b94f5d83a63d72734c38d1cd1303e3d48c0f07c110d630084350a993fe67fc87e0a02b1d5c41e50078dd626d4660c031005e1b94803482f847a3302011c82f0045345e3d48d170aa1404e371892a9ffb00c40168ffca02315b43d4500f8e821af2806c3ed091140265f18f249e5f17ec7975007967e26e2801c031005e1af2784c86312a93b1e1da8f08940715b468844ad895612b4674499d93320f840a7814b1a2126660aa81511a21263e2c6855e930f18343f9447b870a25a2031c1d907160bfa010c00d001e00444ce847b001a003c0088021129a26640318949100e26c480687a912aa40244e48bbf1ace1d44501402188f600c40168011001e003480789b10042253c6d9865b0a890086803900312c220ac4aa8bbf12ae225c5f0899920122724008800f001a0b3c4ce898f130e00841db837f1ace2fc47d38c0d06b20d5c1f0814f0b8a2cd47635007a00625545df900913920044007800d0fc20edc4ce5003a01e26c44cc8011001e00340318949006200b43d485670a86401c4d2850d20052666008800f001a018c4a483371331403e3dc900908f6018c31a880aa01b0044007800d00c62524018802d0ace15dc2a1894ea0170974389500988f6003400780110ff6253440089b100c62524018802d05ba24ec19b8dc3129e36cc2a285670b7233bc3d44ffd8bb2151223dc47b14053fe6606881a94070044007800d00c625243d18a03136a1b7437589b9186e265223dc47b06660044007800d00c625243d18031005a3fe47fe8567200e280c2a189b5134a1ba42bb89410a1a26c27fcc011001e00347fc89c90ea225545df8d6713393fe6008800d001e1da4495806312921e8c7fc50078022003c0068063129200c4016802b0ace40162a18483134a400e2bc89a08d3f2f8434f87bca0031bac4894fff8ec230b234fcbc511521a7c2974ffd8022003c00680630f5225227f8c6dd12553fa62e788fa88f70044007800d05ba24ec23d894f0022003c0068063129200c401685450b7236cc2b383370f52255c5f08cb51fe111ee008800f001a0b7449d847b06f226761728906932306540c783708cab185c5b1447b801e003400882dd127626744e4847b00c6252419b805f005a00ac4c88655003e16247fe81151fce3fa40d34ffd8ab203d459987ee8cab2644008800f001a018c4a4805f005a00ac3d4895512c231f44158655022a039c7a785f506461fca32ac19907c20ec432a87f293230044007800d00c62524016802b0236039c5d489a90f520c8c4aa87f318fa17d47a7447b8022003c006806312922644018802d0056159c2bc856d0aee250400f89b10a1a047c709861308f6068c5bb87ee933b0044007800d00c62524172899d1ffa159c2b68ba9003d3ff61db8011001e00340318949066e263c4c387a912ae255460e8897177e3bac3ef87e1181a1ec27fdc0e7033204527fcca031ecb1b744da46558caa3f9a599c77116652ea6016802b1ec9018e3d18a03136a018c018802b0022003c0068ba90b1611fc3d9844d12560044007800d06a21b844894ba980c60044007800d0b1e2ea43d9406380c616843d6880900c53fde2d087b29fd7047c08d8185034d018e7f5800d001e00440318ce712993fd639887109fd70034007801100c625344018fea93330b744cc4ff1929a39ae2ec88fa96671dbc04840639666017c03187b90be6166c6d94b33936226a4008800f001a2ccc4d285110ad239ac4a682e5133a003c0068011134a16f45f8896d1b3214bc1a48ff1136a10346fa89409fe7103c2048b2c9fd71eb408581131fd53fc63d18a029fdb218c4b34e6b936226a47f689c90bf22ccc4d282cf130e00440078021001a0b74172893b133a0de41db8c3512f625e444b83571cd60d627f7c4e70b693fb6030805f0ff21f4c16e82e5074d3fae016802b0022003c0068117022a168c5d4c3511752244a7f4c1870fe53f9e0c481a69fcb15f42a04fe38e761ce40354fe181c20c427efc06700ca1d3a7eec43b087a2c4a7edc3a3074a01aa5c7c7d10f9e0e8c1d28b8e99431f443e786b702d632827ecc1350b693f5e3738a589fab) (q (ReplayFast.packedGroup 6 0x28bc040807f0106255c4ac8bc517c217e482c5057974e285c8279057145d41668288db1144e16e447385d30a5e1a1c51d89838806260c3de50538146028482c85b91446173c2ec8a27147617e4829895712b22f843a88d1d0f7941665d38a17209e28bc828905312b2415e3a886e90dde28ac50590558d0e30da829cba7142e413c51780a1013a1ea4692c6ef066632b45054ba7a09e2e9c4739051145e028c04e805d0902120c21883f7085a34943d48955177e31f42a980e70fba1d4404f809d022e03545b98fe2a0a3028c04f85f50bf219a45134d258142027c04e808100fe020c199811d023e02dc07088f7042a3e8411c833914152e9e051809f013a2e9c2408483143610c420185111a4a23c44498bc512be14cc3d480c50666047a692c5110146027c04e854d0aa217d42fc80e7144e19a42dc852f178a255c69287a8a09f152435f80a3013a020c3718fd5142d413627d8648a09703842a04fd589023f542415049868e1eba823c39d05be0db2822c82b07bd410e196882f0655410612f8716a0730c4c1878167207140fe16f830f207b0e641cd806aa0770b843468313061e1adc35c8167098e40e6147806a89b317e43ee854d09b2110281ac68d0d7540c62c0853ea05f13240b5806aa00f11345ce8c2d0db2279c0788693008117a63b5861109e1179e80185e90bce2ca4802c39f0fa1400e3e987cf07422ca2800c365074a1f4a7fec50d0b22199a7fdc20d0da5053676786430c8a13dc0a68b369fdf3fbc3e08ff18c7218dc6074fef92da25cc608882b0f5218ec1f04fe98fbe3034599829b16213f8e36986d1088e08540214fdb80ae24fc3954fbd8d423f3a7dbcfef0b613ed62b480cb1f22315c6884f91833a16fc3224f858142027411a4f6587d63eda5c7c37707cd00360068b8e9ea300347ed4c9f801a327a794c00d1f692fae0068bea9def00347f14e17801a385a650c00d19412fde0068bf69baf00346eb4e6b801a3d4272bc00d1e51391e0068ef69c8b00347234b3b801a2cea043c00d010d27ce00689f29c7f00347224989801a2622042c00d010900fe006803e811300340444041801a010270cc00d1c7d010e0068042939b00344e64dcd801a395a67fc00d1b99312e0068c4a8bcf00342f34caf801a3862653c00d195d2e160068ca696530034594489b801a226a591c00d170901ae006806a86cb0034591402b801a1e8c020804319fe24541b286d7125639ac2cb802a9cd7003467f804100861e8c36b892b122a1b7c4a04db3898e10aa1b2c00d06ca23dc594800d06ca39ac29f84c719fe10ac2a08043007a059c3e984810f120d9267fc74106c933062108c3d8b3214fa47dc599022d196625c849e86cb0034042803f0086022461e8e6b0faa340c47d83650cb218c21b2c5b106ca057409f4c3d8bc63dda5d4c27f04c12cae30183bb0fc926d62fc86428f8b0e3c3e246d5881e102459544d7801a010402186dd1256018634787610da900862a884d70a9d00460068041007e0b3c1688b67120d003e0e882d30605003603089b50022003c0068cc11292008461e85670ada007c5d48345200133060108567191930f60108011001e00344a785671b652e3661e8b90804301844da8011001e00340108349068a40c24fdc68f0eee402a4e4c7730fe127064028cbe93730e2c0ec8306936311642b249a98aa207ec0738330934b0ec43f949a181fe0cc24cac601188d017e3a987de805f0af41ef402b8dba2522010c00f001a004403089b500422524015802f0dd6265411b820f1fe100b63a88712804300844d8880900422e344d84021801e003400889fb127601844da8021134a18d402f89c9206a00b42d189a91342103467f894d021316f46e38d991f21017e3d7800d001e00440848803129900b602f802d00563faa474c8e90a990426007800d002227ec49d8021134a16f465a896d12e232044888109206a007a084c02d005617e44688ffb0c8900864e0802081230f143f8403187762cda010c011001a003c4a48061136a003c006801113f624ec0188021005a00ac7b289b91f0a16542c189b113522e1c4ab8be10212045407988fb1ffa25341c78ce3128a1a3c7de8329042e33040484fbd970e25844158955177e255c60e8061136a00c40158011001e003401783b1064e0f7c15e8231122625dc4838c35078a2722084c02100be04240d3818706553e16007800d0022017c016802b023e046c7c281851fd2069a7b2c0611ec900c6008800f001a00c44a78fbd129201844da8ff106660044007800d0062253c7de894913f624ec19c8995005600bc8014fbd8666270602f802d0056355c2cd811f02363e140c2865f034d00c6803896d190240144e08fbd006240ba81ac58f17513ef6007800d00220ccc4fd893b00be00b40158335132a40d481c4031801e0034008833313f624ec010832b01ce03dc4d48335132a3ef4018892aa07300ac0178236a05f40bc4e450378b7a33a281ac327022a046c0c385a1034d401e80289c10666401a018c511006200ac008800f001a23442a889b1086210dc4a0859d08fd40be199900f8ffa1eba4fdc02113f5401e0108011001e00344fd87af1276202440189b1204625327dec02b005e3ef2802c33300c226d4015802f0dba26e480389952007083c11b4e2f8a221542660c49b0f52) (ReplayFast.packedGroup 6 0xdac6af4a338722272c049895712aa2f845df8c010f7e20f43948725077228ac51987df18921d745174ba792ea167c50b8589143e159c6848a3719aa193451d8635012626344328831033e2e9c19d8d0f94161b8c8298a2e974f0e44808896912c209cc41583e688171714205852e92eb31cc51f8d09146e020403f8083174e23944ba4cdf880614d266acc73147e0eec040807f0106342451b8cdf0fc225ec6408c1119a934262d0851b18a20d2404f809d00b2047c08e80b701c933561b58a2f19aa14442b6904f197a35921b5c36b143e15b43d48c618676415a1b5c0a3013a16241b5901f18c2285a66fcc73147e020403f80830c06335650f88e51b6216241fd4bfd878a2ff2639c8011932168451b859f142e028c0508c72999b039c5f94cc583860dd2661c4db1e4d300663e8bbf180132ce4e5809307720eec5884bb783ce0c525b9c9cb012626545888b4187721d743ef4a2392f625e46cc8be1130614ba4bac3fb1b61247616f87a4922f0dfc3df48f387220f7a326c8070c9923a624e85ae8c9b326432688e9146e167c50b87411b2d23a62d08c988d932efc48e464d999a1f3a1fdc0a3013e0fec3344593a0ae28ba1fdc609174e287a1b5c0f71a4d01762c9864d14560dac51b805d20ca25d402e8083122e28bc347869109420fec51d864d11e61b2466188e88d93245c517864d145601742c9906506d628dc1fd8a3b0146028404e86e9142e11f436488070f2d23a62b3864d122e28bc3478d3514462d04515836b146e23a47958cc491d30dac51b864d122e28bc3478d351446159c3d4895518fa01742c990651436028c04e8a1f0b4a14444744b41922e28bc5b9859314360dac51b80e701e23c0450f4a23922e28bc5b9809f013a0ccc0778114922f193466f48f787fe1162473c3ff08b91b2e13983de8b27239c02e864d0b26417c1b58a371456028c04e86cb143e12042268d0e8d97239c1b58a3707f628ec5d386ca91cf017432685930b32417a365cd23147d164e1fd8a3b0c9a23cc2a28a2b0a7e164c1b58a370d1e343a326c6870d120fec51d836b146e028c05080810106348c3a08d8887f70dac51b80a3013a020c1fd85b911ca152436588e7145e245c50d8b410d161174326896d1b3233a420186e3196519365a0868d0d1623dc1fd864d1446017404186891aba367c5094b4187f6239c66f8a2e91cf1afc34388e6922f0dac51b8a2f1ab60fec4728549010628bc48b8a2b0d161174051809d084a11f248bc36b0dba28da469c13d06e51b2e51188e50ae215b46c243fb8d960dac51b87b900ba0fec50d853f11a628ac82f86dd145e245c68448d386d628dc3438d6f145d0fee1fd808100fe020c02e88d30d96146c1b58a3700ba28ac83289748d970fec040807f0106017436588d38d121a2c25090628d971ee4515836b146e028c050809d00ba1ba436e8a17145e1a3c3658917176e1e4c364847d20ca164440543fb86d628dc3dc807f010601741fd88d319aa28ac68f89170dd2331c50b86530c6215fc8328b409a3f0dac51b83fb1a4233561b58a370146028404080830d0e1a2451787810dc6285c66a879291a70dac51b88d3142e1b8c3748d4e91a7234c1fd80a3014202040418d1f14561a1c66a8d889a3f234c3dc805b00ba1a6c3a78d0986d628dc05180a1013a1b743c984810d9228ba469c36b146e1a3c3448d2087f70fec3dc8917145e234c50b8cd519bf0dac68f4cd58146027434586ad08fa120c2ab8e3c922f016c02e868f0d0e1d3a469c36b0dc628da365c68f1a6d1abe46984fa8b17237c27d43fb814602843c987e90f310dae051809d01060dac3658a2b0d0e1a2434583fb142e162c22e847d0d5a245a1fdc36b07f6163c50f43fb8d9628ac3438689122e1abc517836b0146028404e83fb0f2e1eac11d905887f71b2c5158687145e10dc34489170d5e1c6c6708a3b0ce6020403f80830ea21e0c5fd8fa1163625b449286c70dce07ec1fd49178146028404080830f261e643fe87808d971a6c1b5805d122e165c50b905f0dbe1b2c51749178d360dac051809d00ba41943658a2f0dbe285c2c58cde8d971a6c1b580a1013a1a3c34989170d961b246848a0b20b61eac11c49178146028402d805d122e335266fcd3107fe11f21fdcf8514150dae1b58cdf143614fc3d680a30142020404187fd07f628ac34386890d5a36221fdc36b19be286c2a083fb01aa2dca1fdc05d06d6337c50d853f07f61a6c3d687fd1006150405180a10102016c04180d511ee1a5c6d14cdf8f5a0dac051809d00ba146c6f48a2b20ca200c3fe8809090628ec51f8a27142e16f48288cdf0dbe28ba66fca3b1456028c050805b00ba1a3c519874f19be351c3c9506587f610b2828c08100fe020c02e85f520a2287c2ae855f19860ffc6d884a10b621a5c05e88f6a0c716bc6d84de98d1228cc3438a2f0d161eb405180a1013a020404188030ffa202451d8a3f0f021e4c51387530e361ab42de84830f7a11644b38bbf19ea1f746f48a1ea0c304f42da505f87f610aa82ec3fb1b65416e02d8d1303ee3e1282cc6e714152e9e8278a2f174e15b42b98a1b142e352c82bca0b20a7028404e820f068a08e2292c2d30a490b6e40c82da9a4b115c3684ba7974e285c8278a2f014202748298a1b20ae34948085057a0ae414c50d8511209e))))) (q (q (q (ReplayFast.packedGroup 6 0x414438a505380b21d8c71f87150fe2414634b82b104c1400602c90010f9d413e0b48310a08301643a08ddf1941402602c84251ec21ad435c89df09920a340354fdd89ca0ff424f4499803a12641314fcd81fa0cc20e5c1e103953f1617682eb12753f063bf87f69b0f062c6c347898cd61e2433445e988aa14142f44fa3826a0dca7c2c6dd14d13df615587929edb11242ae4f418ea629aa13dc27b01993c9e1e683cb1f4103ee07d80849e0306440614ee1834619ba207c5bd0bf225442b4851112f625e44bf8d9919022f844888ce91a2215343de87c1136a103c0a8843d0e521aba76fc3511c453ab626e8fa281db03b40424eab806a296a73bc27d059939ce6b38c97122d39263a88d189c8f22a44bc87e69a3334646d04e438ad2347a71ec28b06d938a630187e102fa15526f4c9171b47325c71d4d9f897612826cdc5111b2f3fb43de4d8f94fa075c5214d8d8b6e16bc0af813e9b1301942f94d87817a04fa6c2c0590fe6331c3f74d8180b2004c7944d7f9f2a2afa6bac3ab0b6e16bc0af84c50be535be10583289acb069c0b080470235353e0b383ae9a8f0d1c1ba81c3043134261e58d089a7f1de43f74d098ef61fc2670c059002a005c009894c99bb11fc24084bf0859331e0c88b76856f0adc03fc05900fd31863cd8e76984f1444739422385de088a4edc2e913b52ea602c815b00d51b5601386d4965f00ec7ee42238fb2088a51fc9b71dbd28ee19a8eac946f1d0c7be4a2f8aea3b82515c4ef1c85289e3b68ffa943f1a4c7244a1b8d2e4102509c7731c510fb61f68fcc941f09bc7554a0b855e3d024bac4e512e91ab6356905c925706f45d448e58d1e3f02414c47f09be120a2c9c059002a004c00b892a86d70f4c05dc0590026005c00a89cc8147064c19840a194aa083c572408381aa030a040c059184d01fe00a8e4680bb2aac57a88d115750166041808100fe028c7d08059066e028202cc0a1141e020c040807f01463e841b58a2700ba016450d8a0b143e34fc5c3405980b20b3c6a7405994260dac513857700b228ec2c98a2b00ba02ec35a84030f52255c5e28c1d105216e46e388e48143028451b4a0f80ba164c51581cd141d20a6041808100fe028c7d08593145607343598828942f25b43e0405980b21c6c50b8a1b06d6289c2de8083010201fc0518fa1014228dc136c33704d902860508d08942f028450b85931456017461f4a138b2628ac02e8a0f81761ada505c54911ca028450b85931e0a28aa4e5c5bd1b8d028e2c98a2b00ba272c2c98a2b0142285c02e841919b902862c98a2b145e282c51d836b144e02842de8a1b083e01746c040a18142283c4bc40a198c228dc05d8cc70ffa28fc05080a30f261d4402e8d671b35283e1b58a27141628ec5f08cb5141e2cbc50d857514252cbe6308d7e9427318451b8a0b14762f8465a8a0f17e2284c16f87c106ee2f145178403165e0d3c50d8311018a14da414c82905fd282e2c98a2b19c228dc1b58a270af602ec02e808100fe020c37786b7141607345fc8fa1066e1ea469fc957183a332c6cd4cd785d61e92668c19b19ad2ed617f830705aa033a517c593145601744e5c0bb0d69263617283c506511f165cf8c34864b0b7407b8341065902ee2c98a2b0e361d0402c8a3a813f006c09f409d8aee32da049c5bd20121ef202cc0591a9d016e4ab8be10f89016602c82e514250166041808100fe016451b82dd1f4228bc50d836b144e15dc23d8083010201fc19b8fa080b328bc02c8019003602ec05f82e30b2628ac02e809f013a016c08a811706a2168c0f88b8280b30b74041808100fe3e845178a1b06d6289c2de87c512da366444e8a2f00b2282c50d8083010201fc7d0836b144e16f44e58093131a2ed41a482e51a7e0fa46fa8a130a2215a46888a17070a3d34065840b066a3d7a02cca2f00b2334407283510142027c04e8239064a0452517cd47145e352c51b4cd18b2628ac050809d19a1357e2fe8c469ab703848194a2f9ab628bc6c38d5b1abe16646ba4d5f9b1a356e8298d4699a307b46684d51870a1efa6a7c05d0f49352e2cd8c449a8f282c7d88a370dde285c2cc8d4a9a6f06f40f94d358b321502698c0e10a8934b612f87129a4f0d2c2cc80e11c45348e1f083e705320b0a690ccc90fbd347e2fc85110b7a153470487bc9a1f09cc13c83e698930d041874bc78bfa3db22c9cbc7146e1bac36e8592978f31245e38a0b0dda342657d8a1699b70d0c6fa4c498d36016c51786e10dbe282c50b834719b631240fb85a31785326616e8fc491a315a44684c7392f632047854c498142027411d81bb047128ce11d8239037607da4bac3fd08b10fee39887ce86d728cc624836b1436326450b859112ea027c051866918e6020c03f8a3f07f618cc684844d1b1d34261b58a1b1932285c2c88d2c99ab053c1f04c9998c2326451b4cb383ce1ada64cc809146531863778d0e9893202451b4a3386d6286c2ca8c9892eb0dac6a88a1a8c9b1f840be854e86d7193451d89750ace16242cf8a1f142e14441b5895717c22e9c5e2840b14652e9e1c98b738b8e1f02519c36b12c220ac4ba8589143e159c2888c73147e193451d8d09146e25546008bbf19aa18d44e58093131a2e9c519881f166a20f44348cb316e6067c3ef8a2f053631841f2436b92ea167c50b8d09146e) (q (ReplayFast.packedGroup 6 0x46360af918b831a04fa8c4d03d0629461e7188012a30b0ae472e9050a3072d448b485aea303004c2739060a2ff2a6c3718ae898430b8c61050fd85a243f28bec5730ada2a228bbd177155945ee25c83f9085145e65418a6d05a20d628bbca9b0ad62af23e3c2d10f8d45d65548a8315d62ae45728a6d05a2144473ac67d1cea017a8b9caad150e2bbc55e8ae914e22bcc1689171866e45be33e8f08a2db045c18e811ea2d700d45434bad975a266a8b4cd3307f202226c7cd8f14b545968b285b29e833d0453451678e3a25a28b2c15b0a81458e32886530f2945861fb8456a2bf2bb43a98ae683eb07d4148515d8aea2ac28adc03f2085056e05c815aa2b32b8454d86df15d1455e54a8579154d45565428a6f12ee295a8a9c06700d20eb28a8c38f14cd453e1c789688aaf155c22b514d95321b8c573514b878e0f2400a514995462a943708a46a28f0ae41588712a28b0f341e5801482b7056c09f514395fe2a5c55c856f15a5316e1688c5a81cb046c08e816101c94506553867d15493d5e5788f5714ad44fe53b851114e944b68968aa29edf3dbc575513d95b61d4c56c513b9002199a89cc34d061d44de57a8abb0bf22b52897d12f156544d656785f9156935ce6b98adb0cfa2b62899cabd15ae272c5565131957217e45694afd95fa2b727cbcad71f2e2bca897c5f9159944b62de8acca2570d2c187512988ea12fe25f8428a24f01ac24a8e3ea24b0b7c3898733195e3e8e81e8fa2a2471a1c2b0855f09d623da86dc01521b544861d187490fa1447e7db8d330b692f4e2a2853f018a159c5e98300a23b1d943b38d80a23733a455751198b22440a88bc2d910c544563b987f6a2271e8c18951118b06412a887c583221e03842a084c519fe3d440f48316a21f0384812510d8d0e1b4a885c44d0db14426313862500fd441e2068d9c86d71a1c1b5510585d20b9c01551038d0e4022880c0f31bb543fe0c782e506ea386c1408262a173189c31290ff042e42e43d182e721d21b6a85cc217066242e42ad8a1ea1ff0ba400982171f9943f61c28d511d6e0d6287dc2e70109384e07b85890ac6384c3f783cd16ed43e61ba82af06612d6e3b88b5a9edb15fc7b650f784160cc287ac3cb079a005a879c20b065d43c62a281050a7d43be2238b1ca1db0b9c10389a0a1171df484550eb81e60cba874c453008542e64d083311f9a42e486290e1007d26861e689a0a1cf0e3c1f050e588aa373c1e083c32111438e15b86d6960f1a1c58350e188a61b6a86fcb9d21bb03f486250db8026005c4a350d981fa1592144c7970f1e0a2416650d790de20d286acc4b0f25434e24e905aa08b41144b950d185ba0cfc6ee50cf88a611540098042a19b005c0098015003d432e10b8e570ac9432616e833f1add431e03584270a7d43163498691007d430e369821706d5430626f8456a17f16542f08540a17b079c18950bb842e0f2c19450b98efa1dfc6c050b793c6169408d4663823604540ac81a70cc61fba85ac3c50fed42ce2888b9a84c31c5438881c904c140563ac90148f9b36dc3f8876f1b010f6e3e683da9ac3037418843db8622037459443d7841e0cb21e8c5710bf216f41eb87c107a240444aa895f177e24441eac3d518690f462fc83d107b6358461a43d78b7a17e44b6896712e230445df8911202230d41eb8644a16316c42d78135092a01aa78ec38f116e25b44bd901907c22c6c65a82731fd2053c78e50af87be307e60f82fea15b165c6d250ab8fa21f3c2f58f50a153078435c50a78fa61f3c852c7471ea1428e3698ea10dad096e12d8014a1431dfc3f843a18742427e1cf806aa13b1f4c3e783a117d5426e3fd9002a1330d144c645e7900e179a6aac67719c61c746aa509794921bac559509586762922365c2790d9509c613a827097832f046b350938eca1d9c009509181aa34d2847d08f149e1b9456c508f8dba1bac528502f95be1bac52b405980b240ba81fc059207d179e02c85e6a0070164801503b80b240ea006c05900193d4602c8f50993f016464f4f2980b23ca25f5c05917d53bde02c8ef69c2f016470b4ca180b232825fbc05917ed375e02c8dd69cd701647354e5780b2395a722c0591c892cee02c8b3a9c7f016471f401580b20052009c0590025005e02c801699ff016467f4c4b80b2312a6e7c0591b9d32be02c8cae97ab01645ea495380b2254a653c059194d2e1602c8b8496530164594489b80b2226a591c05916452dde02c8b7680d70164035436580b20d92784c5111e124042846c76b2117112c36c508980b201fc0098017002a010c36c50878ed2262c368844b010123be1a288eea10b1cc438a508380b2176c2eb806aa10303840b28540a0ef0d040709076824720d40918840a0ff0d1475d507d8d161a344a4507b851a0c527bfc059002e3dfa6d5c0590c42188c6d550798fe20adc198503980b207b45fc86b9098e40e281ec059207941de7f0831320eb0a2c839c16b07593c66147828d062d1abe3218f190d5d41c62de8da0a0df0ec43fb506d80b20d943894f8d80b2005c7c6506b80b23d443a08dde998f016419686d7198e1b4a834c4e920cf16dc5de85af20cb057c6c34e1b832a386a2f0c0590bc2179403550638ade32f282ec5d70b69416e38b87110566098282cc6e51485415e02c80150026005c48350518e22) (ReplayFast.packedGroup 6 0x2a2c2fc8a8ea5df38ec52d42fb85f614ca976c5c10e4e1ef2675c5370a5e032c67552eb81121282974c69725064ba400a50d3803a1a5486952e98ece096a973c1dd04aa0a42972c76700294b8e34a849d12c54b865f88a7ea5bf2fc45394a1b892a286a96ec49502d201aa945c94f0b7a252a780c2ed25163c0400952db8ea21f7a96cc1350b6d3e8e16f8fa300d5237e7c88643166a133c323c8df0c8d4b5e09d8fd125392cee34b82eb16754b56176928aa5a725b478e8031877200c2968c3c307824a22323cb1109f6066c32352cfa10642c2966c2df207a4ae2965c733092a142421085d709954b2604b809907c94b1e01a8a7ca58b004c7c652c39ea21f52960c8dd09f54afe8f98a190aee289295cc36f06da04d495c52bd8e520e443df49658d2a259295dc5fd0bfe2c4459a85c307261f0295cc25700d533564b0882b12ae2f841c98cd50f814ade44d90b091e70b044794b73872e2dca69bc27f1a6d00c65d380309333171c4cc87c0a56b17e452652b3871a0f8214ec29d0e0d3ff62e78ffca5634ac40f7889b1c154ac614587370d12079c7a8849520b54abe5e6868b016d4ab60f7889b0fa94aae6b38a74a55324d44be52a78e82174c7bb52a58b322c1282cd05914fd4a8e0af85b6a54322ac4bd83570fbe00b611e802ca53f0e1416883568e171c2c1b9529da10616c294dd29515313dfe1e483c700263dfa94cc4a120c14a5e09a83aea52b2a242de8a8e9eff0f1c1e48f7ea4fb49f458f4f7f8b263dfc3728f8ca52718845b05291890a1c1a8dac3c3078200525ffcbbf17fe44d402f91b4a51f0bac1ba82bb02760052469c2ed11a5324664887dea4f30b7c09e927916a14a362d885af026a1244035528b827a2d447e8836f0b6e420c8d3816b097617ca944c0131efd4a1e00a8017002643342b98940a0171d9c80551a78ba2469a71ece3d03e14a164ba8564a507126c3b28710a5031c94596527ba1b249ea93fcfd1210506e60e782d303fa06e293ec4970111496e24b80169b1301a46c45253a4b615dc929527ba4e2159293cc5b7097640f493bcc0b06e60ac41315275980228fa939c28b075d49c6345868d007d49be00b813b0b6d49b61c78a6ca4d717e454e5257a4ae0862934caf324462a0a933ccb514d549963b18b0ca4c7010c01f8562a4c32b546d18a7aa4af0abc92b4b6d873e2db292fc61b0c3e005a91dd23b15a14976310924f002d496e544857b1541496625a87bea2ef2efc63e921515362af45748eb322ee32f290ad2150fb9427e3ea841b213d455e8ab8a94a4af0aa4148525584160aea929c579151d455e5538ae3156e455c928c5111979306e7778c1b23d6005a927c7fd1b6d49360b380c2a47b0bac91e524b94a21d4c52952498a223a92923c5af0b6212e409a806aa48b04ec1ba52438d26335a920c39f0fa948fe52c86e7153548f612f8374a47716f455352398dd6294a91bc13b0c1e16ca91aca930ae62ad289dc60d227548ce53e8a430dc229fa918c8d1156927fe04789fea45f085c194522da3a2447c699915d811a056a667c2dd0686333c3d281c113093ac67588a8b22ba2a72915d1ed154948a68f88abaa3db47b4573522786920caa4c3c5b51dde35f23ffc7ff130d48965698a9715e6450c55c9131186a2e7c65e4da39b462fc2911cbf1192e359a910c7c106fe32d452d521f86fe0e3c52d521d81e63602882d1050f49040e19481030661486e1db8a72a433165482552158fc248548dc521780fe360419752158ea6482a909c4eb08b14846199832ea41f02f401f520d950a29ec2de8a74a4170edc53f5131a2622bca759ceb3155946b66b391ad14f5482606f8540a40f01ac902c0df217d306e24d8c1aa40729ec2fc8a76a4030cdc53851ffa0ae38ec86d51fd85ba44aa8fdc35d06ae05e4093424b86ba0d6414f824aa3f347c465a51f7802604cc129806aa3eb2a9454e8aa120c62a228f9ce87144947c655885bd153947be05d8a1f139902de05b803ea3db16f456751eb8e220acc38b51e98026164c00a86dd1229479e0d388fa84a71dec1298712a3cb04e404250fb85d243ea8f1c6dd15cd3ca6794820b23c30d1419451df8fee476c2d751dd83d20c3a8edc4e91a6547661408314a3af0e141ae425b8d2e096c38951cf825e04e48e7806aa3ab0cc48e9c0ef007d47462d791c70b69473e6ec8084a39b2aec5738cbd1531472e1a08328a3932adc56891b91869471e0c7815a9e53004c794807f06614716539857b14f5470e56e91c1952e1bb452a51658b6619a40c19164a37f0edc53e51bd838e10ac26285aea3770edc54251b9876e2a026e2c013027d36868c587c11b42371280bc3c105ca405a8dbc2570e2d46d655b85f915a1463e0ca918e9c331e9417682eb1c313c467888ab2a367017c89a511d9b02447424d8714a3130b7c8c451b1832236028d7c01d232228ac0ca8016a35b33d453b4eb786fe3adc65a51ab8b4e1fb438851a9996a29b28c8c01b093a46428d3c5d500d5469655585111575468655391a11559468e3a886daa343017c552519f82d205ac18a519d867e333a8cdc341199d46660c8818d010a0ba40614eb79d6e0d5a8cbc6e514ad462e5f88a7c885f131421781c70856176c2db801b2315465617382e90111464e56a8571157546468c685b6a31f02340c68d330b6d))) (q (ReplayFast.packedGroup 6 0x25e473d834314dd3c7e1a78f1f0b7a0d4401a93cb1d552f7e5ef8f1ca3eb1ecc8fa8acd159e168c36f8a8ea3eb31dc8fa9261a4564f328fad26123ea2a145558adf15ea2aec89b8a6f0cea4f3e28893c39c7639ec4bc4f1fa78629d454e8a5f05a20dfc1db8c3512f2225c78f53c3950e2ab45708eb314e20b442de8cb50cea3fb29daca7515462a749e8837f0bf2170c2e08de90e523b52930d26115ce2ba4915920b25c2259c5df8c3518ee2ad2930cc7724c14e969e78adea4c347d454289c3140228e45558adf15ea2aec89b91bb0cea15a42888e3b12f625e44bf8d99190221ac44b89111cde01742a682d705b23e44073843b087a2fcc5cc8819102a0ad442f8835079e02bc1bd816d06b608fc42051f5a4c24834914912d0b7a170c2e08aad0bf20dfc6f487290f663b564d18a191062216455692290bf238ec4bc889712f632041db85670b4648a494d91f5086e1e7c76a8552a4c31ecc2d193b5252a4e924b2cd8920e616e49e1896515aa27b45128acd154229ec56b9261264e19d41bf83b72446136c4b689670eba366445393d525e60d0c3d9856716b94f561ac886b02f6144440d53c38b724f3463c93c327a7163c62249659e7a25929dad3b515c14f3e36f8a9896bb0b3c3cf8b5d06214f2e9e8899b142229dc5438a85227e29f42b485f9081e48843ee8c3512da1d741dd8d99190219ec7a6939f965e15324b2cc95191a1eac4b24e9d94c24f3c53749658b464f2c2d185670b724f4474e82cf0f3e0b444b28a6114ce29c49cf8a5c92cb168c2b38d8920e616e4188830f018a04140b480d30a622e642f988e31b3206ec2628c7d12da01049e48965140d4f469e88a749d3b4f4474e93d3252a2b7a9e9d3d1252a2aec89b895115314e9e53e86e114853a765708eb3153619d42068e9ca52b4a5436f93a6a7a32aac5568a9d279f17e46d153cd94fe2b9c57491351b454f2e54393a5a74a29f26ddc4c909821e6259ecb3d1b754f2689b91cc81fb03f482153c79cd64c6c7a853c595361bb452c53c3806a29fa74ece9d0a5d4f065538ab711a22b429dfc6e114994ef640191211136429a852d0a50fa54eee1d88ccc972707445c953b9802624529dbc1d7066a2e329dac6df153518b6346862ca76707bc8898f190d754ec60428089010e34124b2c96526f2116a9d7c34f1fed4eb605b8984a757103454d535180264d429d4c1bb00814e9e8978da2a52b4a549788da2990b10dc64253a594ee29d45398a7b241a4e7a729ce5314914e769ce855ea7470d0c4fb82dd199e1e948218695016d4e868e4875323594e7e2fc8950a73b15744ba9064a7372af43a98ab6a7333d045385397952a1d4c54d5395a27a2b829c9caa70ea62ab29c8c5d1091a16ba5bcca7f15b22b8c573871d16fa2de448b538f95321b9c52b538d95121b9c523538b8bb2375a98dc74b26354e265b19288a6db4db43fa50658b5e41942db4d9b8b7a366a783cf0715714e1e3a681e50d754e166658a6aa70713a4250538197d61f5435d828b074d4dfe6be919500ce12829bec1ed23394dee1e587f6a6f3023400d8497027e16da9bbce0b0b620a2c9bac15d00d52e4e1ef83e1052a05bc5c9537391361f2c9b8c1e923f94dbe53f86e314e54db62e7935aa6d7069433453698cfa4bfa834c4ed20d147de13f8b3084b7096c8fb80869df7176c8418ef71df609fc38949638936258a9a3c7f305724d1a5a3c495168d4d9e26485aea6cb4d4c3f8533d87924b5404252838d124a0a829c7630e5e414c99e878ea6c72a948f692e09b8b060c0ac8dc4a6c316f4552535f897616da9aec7630e5e401283bc2dd20ed4d6e2d88545031a056a802c689228e1c4c49586ba8e93226c3a49004a6b30bb493f52a389364d549518b20a627126c9895085856242142d383faa6af1fec99d5355995e4a0a9a9c3cd07964a4c94447cd85ca1f324e2c339138941e6555856d15751f361e287cd20f14d4600a801712290e7e84d889b0e920e7c5b4534da69a2a4293fc5a924fd4d3e91d8aeca69b2b64551925115654d2e53f8a7714e644fc65e4d059b8a005c682534987961fc29a3c3cd19c1281e6d0920d225a281c91d534586f20cdc1688bd2a6870f1c59d8086a683255c5f0891712ae2f8458d8a5a9f1b004c7c686eb12294cfe2d8815b0a894cc6009801726614cf699d86210a1d414e033806920a54cee3b187ee98371a5424e8c1aa6634cc44a652df95324a6c96f53398fe24a4c8a253378c3a1fba829d05300d54cd655d922917e229da999c94d25164cc65f88906a65f0f248a58017265b004c4a7532ba5be2a62994c0f1007d414e24a9052a64f2fc453d532581be34d2991c171033d4c868e8854499fb33f402f531f8f3e39a2751ce7b1d454c7609e8088a63717743e7423185160a1c1185319866e29a298bc3b706f20b4495053158b3e0d2c06e81a51c454c4e4b192cea62326f42b68abca61f05840b18310a61b2f543e7530b815a033a984c5150199412e2cc904aa22f3b8c88b880e94371ccc50d5307800a0b5c0d691faa60b0d741da8126a60732bc974530185620dba97fc2d110c54bf62ec8ca707f61f3c5948bd502ba447c2a24fcb802e3f2a72eccaf0ece397264dcc9b12ad4bee5498df115294be609087c6a5ef0de419b83dea5eb29dc1688a60a5e729ec1688a64a5e3) (q (ReplayFast.packedGroup 6 0x3e92746c5f91be10d5643684f91e2a45c427c8af91d1a29a44cb89d514d6298433e851122de29c401a9399076e17e410d8d671d4a25ec4bc898105ae0b64640883f105623442a6843d087620440058853111a236c0748cd300ee066c121835505860f8a8b7cb631e4e2daa746d16f09f22be419b87a912ae255460e8bbf19963a341db8e3b23664722746c1cd09f245cc55a8abd0ff62d8c36e8ab30e823cf435e868b0d1a1fbc5b58e8d003d45ce1688f0922e619cc6b987fb1e7945be27c8ae5157229b4575851105a219f4454897920822bcc3a98d66a08313e47afc7fb26a62daa78ac86d09f22aa45528aa1153a297c5c38955177e3c5455683b723413c5654e8b8712ae307466581cd0ff62d8c36e8aa30e82410435e868b0d1a1fbc5b5894f1d1b1dc48c7801290db13e49fa8f5f0dea11ec3ec880b10da3a345698ad514ca0cdc5818c111e293a361db916f15e22aec5378e8d170d45be3ec85bd24423a746d1896d2262304419b8f249ebf13e49fa93f727da49849f493a112f22f8499a85111ebe4bcc9b44f5f876e45bc8ba83d114dd11ee37a84f915f221b49fd8ad315aa26bc4f68a25159e2ac453292f3066e0dfc581847b1e12255c33f8be1183a32d45d38ccb0602171413b80c91ebe2032941c72f25054fee9fd8a6914da29c43b186dd14ce1cbc9418f270fed4fee9fd83370f52370c4ab8ae7183a332c0e686dd18ce2b7a9fdc2d115ca2ae457885110b7a408c6ce896d08063c1c33986751d9a2b72436caf915522aac4d18a1915422a7452f833706fe2e1c168896912ae2f8460e8897196a21b417f83010b8209dc40f883110be213c43f9307019e4fe6054824aa7ef13e48b993ed27eb2a0c5428a7b241a29dc52d8cb527e72f8c5c353ed89f22be49f493ed22e32b4c5678ab115a229949799170a7e33fb491053eda2de29a45368a6f14d629842de867d0a2248846ce896d080636646408c1110d6280c79282cf018a0ccc731804727ca0f34793876f0a06198e23e843109ca154407381150cc6069c0b285b2a7cb1fdc19587710ede48728b7c2d127ca0cdc6e18ae7157645bc57653e585a22b9455c8af115d614449f29022a7d32be45548aab154a268c50c8aa1153a297c5538337170e11ec1bf82d112ae1c8c3928be1183a2d7c43683010a323a229f1c6890e6e4f4635a93e30d6d4ac6344873725621ada75ac3b71ace3ad43e353c59ae622a29a5c0bd03da410a9a3c7c91c3e3d42931c4e50901375e9e28ae09a0f200c1fd85d324c513e627c88031bae174c68387cf165205742d85129900639ac3a08f3d0f9e1a2c44d828b050e1af489487989baf13e44018dd724c739fc9314dd79006375a931c5dd0bbe226c59487d1050e48fe3cc8e2d0a1d3cf698d8741194102fe2af86890e5e1e9435b80bf037e498a27ccf3d09f145de0f691fc99e31464678503b83ce40ea81bc4c50d693b7e2d18ede997f4fa465f4f15876e0dfc45b896d12f60f7c48b87df057a1c6c78a4f238b42311227ccb9509f132fe344872f0d6a1adc8bd8f2292cb202465f44f989f22b544b28ae715762bd455585690a2246ec6428f4595f62a624b2c4f916ea1ff43b7934689f313e49158aa5159e4b844b39261156a14442b48a7f12ca1ff49f387af14d24bfc19986731e8913e627c91f515f63ac44b293ef206e29ec53b8a870bf24e845cf934aa06f259457d84f927de47d4758834305ba1ecc76a9037135e28945588ad7151e2b4428893a1086e1d4c9b4897b1ce6488c16c8c810e461c942e392510aa2207c301885701d140de2de9037157a4e6c91150378b7a3ac48bb868b0d1a413c81b87c127da4cca81bc5bd12da4f746cc8b5d206e34448a9815d080603149d9806aa2ef14442de8eb12072288c9d0923e9dab3ac45508a9d155a2a241bf83b70bf24e84642917712f21e7c4b3890b112e4f444368ecf1f4e3b529f7c6890e5e1ad435b917b03de079c82d53ed86ee034c18844f995f647d474584f912c93a2e7588a7b241a29dc54392210bf225b4640934a89f33ac41bf803506a21ecc9f584f9135e27b455892f314ca2b5c547851126d21cbc34486b7262e0734745536995ae4e845688b5f12f113e62de922112ce2efc27c86730d124e8475992ff14e113e62de922112ce2efc9b48a61157a0b441db922327423adc3a8872f09f14da62de922112ce2efc4b68d990a2240dc20186b50e5e4e84577936914e14fae1bf8aa1153a2ab452f93d1076e17e42e185c11daa30d46f4826f12f2225c94f53e98d121cbc35a86b722f607ac0f0905a9d1710dc288889d190221ac18292510aa219fc34080c902fe3a2a9f3c7fd17f54f9633e8fec9707079c5c153e3a2f64f868f5892b0e2d4f7e3fe9048a09f413c2d853dd92da259c5df93a11d662bbc33e886aa7b71a246bd4f45971a36740e68f449b3b367491053d98f4a06fc35b53d786a237d29eac5a31b494f3621884f308f125961a48964a797290c3768a729fef294456c86ed152525967fb896495ef3e9c57b8358a09f16dc6c484bb20e6413c2f94da99bea36a24b2c96523eb1ff464a4f1f879a433273dcaa316fa2a9a4b2cf3d23ea0ccc4b292611cf62b544d789ed144a2b345508a7b15ae2ac433a83b70a220d3c53292f310d63c7273dcf1f150a2aac56f8af5157644dc33a85111c76) (ReplayFast.packedGroup 6 0x2a845568035076e32a46428a8898c31e6c17785690b7a48846ce8d4112da00a46cc8c8118c21532481c6230c421ff433e867512061dc47c482ab1cfe41063cb84c389861e42481c7fd0026005c00a8945120624527fbc7fd0ce6360c6b9876307f61cc48d587f088f700b423d8ab5154a144453f85f51fee4f0c574500592f238ea7fbcab514fe2a942888acf1d1e2b9c6c18e2527aa3fda3dac013002e1ed27c4c7fd0ee21fc2654c5a3008e39643188193031232a259ec013002e00544a047b5802a253a23dc02d08f61ed45428d83150a389491947b5805a1ed423d85f505de2cf401a8e251d172aec9e78af4967b00b423d87fd167a360c6d287af0b460d449c74b3d805a11ec9ea93a51c4a2cf23dac47b1556360c74587b49b07200c89487ac8f6b200c1778aa3006a1ed46c14e8b9d1644a46d24e8b95464f546c14e259006412223dc7b905de11ec5a68afb1d152d3631086230ffa415c3d0c771269111ee2fa82d108f61e84484851110d63a3c4bd8e3b15ad24263dc92291b462af23d0c2d10bea2ab450c8a9d1542268c6d18e3b1bd20edc2dc84b50b8625ec4bc886b17c2225c28c8c5b1f4e048441885b510b2139c093816d0c6111ee23d86210c461e843fe87630fe2240c484851123f22acc4b686df113a2a2c4bb87b51ca5242616888631d1e259c7e58b1b05561c6c3c847a18ffa1d8c3d087f0920739fc82947a18ec6342499c90f5265911ee16887b90bea0bbc8fa93dd266a00d41a887a108f61eca3d0c7b905de4fac3d9447b8ace0b442888e8f173610dc5a6435585161af2016c355005a13e423d92a715b911ee1aa802d09f22b942e988070dbe2a5c22ec50d0b3e199a016c4f915ca11ec33e8aeb0cea2b74340867f0ce62bc4541837906aa0b4455489fd146a26fc39787a108ba2bcc98b889d005a17142e38860805b0edc911802d1d6d117639784f915060d543d08af3262e227494182d105de099c51d90d314aa117465f88758b3e14347124861906220d4407886f01920c04182833503b51e8639788010ec61fd43c78711200a14348bd447b89f22a0c578837905a22ae45548511146a26fc43187a112ce226444a87bf17e22e9c23d84b50a520c04182833504ee207c41a885f10de4c1c7c4447b89f22bc427c8a8306f22aa455c851105a2218c4b387bf17e212d438d8ba710d625ec1aa8ae505de11ec56e886115e60edc8ba8689254121861bc851105a2218c4b387bf17e212d42dc8ba7113222a44788861124e1e8444a863513fa28d44df87d920822a5c21b92510aa205fc07386e7120601ec26d86c703f621d413b8fa719da0ec49084875966a207c02b887510be24fc057872b23ae091c10049038c0e240c4848b3510420ecc7d350418a1a167c89d447b93fa28d44df871d0e522bac59a847b15e6359c71d875d0c06320c588447b8ec620049a987f486ab13e457290410cfa2bac33a8a8305de0d5478a937f0fb21ee423d5387819616fc298504189f22b4c55c8aa90a222a0c74784f905de4104578537f95e24f8c56e504189f22a0c8208f1491bf00ec46f46af804a1aba419c75910650ed62b883b4a3cf011c8f340fd803203f285cc3cb21714dde31a8222a1ff065487f5337a1f64dda8a3c7311a05443e1a5910e9f9b0ba47e64c318ee64cdc34789c918621fbc3139146935b201c89089ad214d451e04086db01760ac438c9147097a3f7246fce8711bd1ec626d87b08bf7025c2fd46af9d0e1aba0a6ce87029913662b884d8a3d3005c8f44f01827a3c027f4c0991fd1318601d8c60990b15bc6424eb785a23ada641c43d190503f617480fca4ef0b7c93b51658b9e459285cc77f217143fe04590fe9f6b16fc7da4e1585be38529bbc2e526fd3bee3448efaa5471884951522d8a7a48b28d7c695235d419e30e9066a64b176c9924e5d80ca3972928c56b24a14d0e3bd934283731a040dc51d785a2475a8c0d18116a146468c888e89a1b1a4c6864e138c26384a0e5c68d0395149619c85249caf085c72b4e458d2e391285ec68d270d40362ec853e8aaf13ac2ab4fed85c242f224cc08f09311296252900c946f1a1c51b4fc585be3f1232cc3f90cb1016614780589d1f0b442de886d9fda32d21dac3b50336303a31ec09701320f9a2fdc19b0c7a4e7a21cc5fb033619121aac4f915f221b41aa93570e623a3c4cd8a1114fe2a0c53a8a7b14ee44fc52d8a87170e17e419b895712aa2f1460e8bbf18fa15349b4843905a60b5461a83bb165d10e636e8a7d0d1210e435a81cd08060bfc2198dc6a6d30ee43ae87e4a2e31f743628f089d1f13e4436835526ae1cc457c8f15006a3a3c8b88ab114ca4bcc56b83370f523c246088673262d45c68b88a690dba299c34484390d6a07ac211889b26ed45c619b8f2512ae25544b08c11183a225c5df882b199607348b8843926d245ce8b98ae8a6d30cdc775837905a20edc71d8d671e12303496489e50f6145ce36e8ae0a2e319cc98b8ae90cea1adc5704e8f95422a7452f8aad1d1e2e1a78acaf9137e27f45728aa915a62ae45368af3226214441688379076e38ec4bd897912fe320443588971222234433f868122f23e440578f5b1cf10d5643684f906aa29fc5418a7514f629dc5408a5b170e255c4aa8bc5177e3a3454387fb0dba29f43a08e6b0f9e16e444d8dc70516)))) (q (q (ReplayFast.packedGroup 6 0x164c3da8015219a2454945895127aa2cf20dbc7fd249e1fcc1e48fa1036e33824c1c54d0876205446c883509121c8437f47e3871e1f8c56889031be11f8e2de8cb512a2259c3f18bbf26d124265509393154e0e3c67a8903992e338a409c49b25b24d523f1c5110b7a15a42fc8c830fc60b4c16a88058bf215a42de8511196a25b44b88d991902244473789cb17ea321c74388130c8d1f8e4318ea512ce499a3e2cce10026164c3da807f1b02005c00a8fcb219a0cc448a80491162103c62e447b811604ec2d885b7097638d46c485f306e605a4780823f09420074131423f893a097c04241b78ffa493c3f98c9322960f246b980130f6a005c8668011122a251494585110e3a365a057c5bd178a2f844c189ca805b06dc569802d14da2a0c5728ab9155211ec89880af0cea19f40538add15d64ac457840af94da2ae4579913115ca2aa42888af9076e489471d897912f632042a682dd15a62344073897f12223e444c0882b1b3209ec57880af0e8208fc3db868d0682410a3dbc7410d6e41ac956423fa78e4dcc0f693470fa902be21d8897155214444fe8a35137e2b7473788a905b20b5c4078815106221741bd80af06b609a411f83e303362cba23dc1b7005a29b423d85f78ce635ea23dc1b7005a29b423d8af109f31fec890889b214a340a23dc02d036e2aa45418af9157214445698a6d13fa26fc3dc827b0b7a2fc42fa85f712da366478389cb1a220b6416b8403018a11ec56e834109f11abe3448ecc89f30b3c5ae93b3075a0574827447b8b7a2fc44b8891112da36644b38e6f081a102488b884911ba13ec325819d019906de01681b714d213e49de92610c42188c23d4405899e1aba0dbc405005a19d433e81b714b629f454083431bea4fba053c5690d0219fc33a879b06fe16f43e0896d12e23664640891113962fd46889251190e3c2c32180a7095a3a02202c4f90bea00b42028acf154a2ad453f8a690f6e27fc5748dc91c7625ec6408ccd11a11ede5528acf14fe13e42fa8ab514d209ec57387f917f5101627c802d036e296c1a18a7714ea29ec2b4913f277a2a149068b4d13fe2a1c6e48bf301ce23442ce88f0836f00b420281b68b3b2f145f088a91a362d7213dc5690b7a14445f8896d12e23664640886b12222fd44e58d11190e3d9416c82d71f2209ea245c8490199101627c840509164ef440190490069122e4ff8dc90bea122c5f980e70b3a2aec56a8af523761f1402e459d97e6039c64c8343121214446fa8eb10a9e23c45f092df0dbe1ecc73f903b020a4df410c448b94e2299453785bd1d39101627c86230c424f9c202447b88f6360403f8b9888f70f2c7c444059f423c9c7c441b7805a297c0db93bd09f21014551847b0d124fbc39792830d6a1adc31884230832079c0f7819303120214035834f0b46034408c447b95560d0c3d98df51da910165558aad15421a6c9da8c5084a743249d141b78ffa344c9ea938c805b06dc01682530c1a2a0c5548ab90a222b942fa84050cea19fc3408add254e2bcc1db837905a227f451a89bf15e237a46d18e3b096a171c4bd8979113a2f8444b8fa710c110169e18af284a706dc57284050cfa2bac33a8add0ce62a0c5548ab9005a17d41778f151b5611ec39b82531136451a23dcad318c22bc2205c34521e510160db8aa915a62ae4541802d05de3c542888e8f15e236ac3b887fb26c90fce8428b5a836f00b42fa81b70c1e182c306840507e629fc82b86750cfa29f45408a7505de102c23d43f387e6174c4028d8307f635ca1f9c79d0c1a182c30786350bea0fcc24589b7145a164c5748ae70526482c6d18de90fc217142e3897917c2225c7d3929f1072221c507448b8bea18d430683f305de19d433e896508f711ec2ce8cbf23722adc2458a948b3b46fc5598a9109171f845cf925088f72b8465f8aee88171cbc4814405805a06dc30685f5080a2a9455a8a7f279e2ba2202c02d036e1834305860f0bea11ec53b913f20ae2a1c53a8405138229cc6c186df14f910161498a1113362764542859d14e610dc2b592512166320c4788c8105a60b545e2897b08161f846f883bb10422c4446d8811091610141fa459d8b3a2a1440489030e361edc58d8967177e48541a3872f274d11ee01681b70c1a17d423d88050ba61f4c17787cf051e0e9c0b182d11b061cc457b8baf0fc62a2c36f8ab28fc7144444488a9112625e49288a9b272e1f8a5d7c59d1fa52bde55186e12092291a23dc02d036e183c305860d0bea0b4431a83f308f6287455e89a713ca2aec6d183b706f217142e38e3b12f625e444e886b17c2225c28a85130a463e9c1ab8305106a06b440a447b8a220b44745888910c622a4449896712f2494448b91ff0e3611ec481c8090a1a2eba23dce3b15350fce1688a1913462ab455583791b460edc6f48e3b096a25e45f0889715ed06de01685f508f61e6c3ce890313ea2b3c55289b7156a29fc2b48c2706f23fdc574920b1c763ed44bd89791902225c468854d06b20d5c1f98f5b015e06dc73c4c2792062ad455285f515ce47b45678569136e1e6c65a896d1a8231846cc8c810a9a133c61349038cfa19d4177890314fa2a0457d8cbe9207240c33e86750f3a1e6c6ce8d831a0e35ca6cec2ef1b3a00d46548e7f197e4f74576902315a139fe56f8ae1225a4a526ceca75153a) (q (ReplayFast.packedGroup 6 0x11ec70d81932499119e3d3802d00221d442338b750c42188c927875b80fe36041728b6688cf24a43d3802d036e00446c184670eb629c451e8a050b7a15a42888c6d12da25c46cc8c811222272c7a68cc30872100c35789c115de10dc3aa8cfb0aa11d6e3a8875b0eba2cac7a0872f0d5e2c347e28c6e965717e42de85690a2232d44b689711b3232044888f4d190e234421c8e8719f5119e3d3802d036e00446c1875115ea457c6fd86890d5e1cbc941900b0d6e2c34388871319c210a44ad823f05da32a423d4011802225ec4b68929036e119c53287a7005a2cac69c8ad6965728944f689af0f4e00b459587df132a0ee458882e51b062b5465a8b1b174e12d459a872518de2b42666cfd104c5119e3d3802d1a2a341c3d3802d036e34546668467002225b449490231a353456233801112f6345467a8fd698db408c57a4b499b0606da233c01112f61e9c01684671a0e33d45384467836e00444bd896d121e24a463693df1b06144469d90631692119a69dd023226d119e2b48d3b0b7a272c23386429a771f7457a4c6d802225b40db87a7005a31b468ac1b7002225ec3d3802d138217e41728afb18de4bea636cccd27ae2a6494d8cb4904b03bc9384011990236644948511036e1e9c0168011104a299453885691b06234453780e70b7a33d46888a23018a1e8c345868d18da24ea412c0111252209469d81b71a2a24a269dcd3b149a1b9c57d8a8e9a770e3c2de87c112ce2efc67a8a590dce2702412c011125206dc3d3802d104a345668a8d8315a9345628885691a2920964928c810a2234ec1a387b30ace168c54784371af2154433988249a7736644e5840327ae1abc2de8569071e249464085110f82259c5df8cf515362bbc21b867d0aa2209641286c6802324a40db87a7005a33349ef8d1b002234e692787fd2526340c7e54d1b94ae1b9c9ea8a988023366468385111396100c6d287fd25261ebc68d86730f461a2c346886b1a72004268acd831902345269cc13d1a75346e35c86b51d86256c625914b05d604d41ba4d1595f64f22683d24f0ffa4a4c7d08d038c460f243f949298f4e00b40db8929154933363fc8e6b26360e82647c567188924a652f8aa11b062aac3a48aad0bf224a44b6897b196a2c6c67a85b90e364e4c60d868918ba3bb494549298e9224a49c98c278d1235e2494caa11252291c3738afb151124a66c18aab0e922ab467a897917c232d42e085b91c222c6c50c89a30d361e9c10d8c8f166a309c494856f0de5323e38d8725154e1a2460d8eed0d6e07844a74c278436249464085f91432268c3d38b35107224a449e86f30e5610dc6098553104b07ec07388248e93493c3fe92930e921ed431187f2975f066c324482585ca20925a6cd391dd92bde65a8c9719e9260e1e488048fc71f8c176813d2035201609d923d100924261e3914b0792005c9dc48058116188c99e8803893a49ba3f1c77b04ba4d0c34a849d0e311d261e3932e836f1e9c01681b70bf7200c3a49002836f1e9c01681b70bf61f8c506899714d2298452f8a6514ce29bc538840f186a33d41d88f4105ca126c6309061027a38d41b747e38bf606dc3f18adf15562b5455d91371f6a144457386750ad228e450089c315ea1334047808d0f4e00b41728baf0b7216ec8c08c6122be2bb43ee8ea512f625e416982d5190220fc4c147e3969a06dc57b85fb121214443f18acd225e44b42b48cb512da366464089cb269a153420185030b4610c423c47e3899a023c04687a7005a2014567867505ca309c2dc918118c21f8c568875316f61b7c2428a8f0dc229342fa85b90b66380c09a81a71dbd318624d876513de2e0404448058a2216f42b48cb512da259c6cc867b177e2012484c1b715ee17ec3d3802d154a2a84551890909361d941728b8113de0224830813d0b7238d465a836f12ce0ec464745fb836e1e9c01685fb0c6227fc0c78193032a318265fc2ed1c363f446a780c298c30b941958d47066117ee0db87a7005a17ec506899714d2298452f8a6514ce29bc538840f186a33d41d887511e820b9496a8b3b13de24ea2fdc1b70bf62b7c5558ad5157644dc7da8ae715ea1e9c01682e5175e16e45a88c6112f63a345768c5d13de2532630c5b916a22aac2dd82e50cea2aec2b48511147228044e18c810cf621ac02e854d05aa039c21d880f1062099c946894d236a489a5d7d137157625447a245fb8bf62d3655a8ab3069236a22fdcb4d036e2bdc28885fb159a44bc8968569196a25b44b88d99190224444e5934d0a9a190c20185a3279917ee28887a7005a17ec567922b0ad232d44b689671b3219ec5df8c01100b272c7a68c35081a0ee440245fb8bf60e3c1728baf15a227bc61385b916a24a2c12f91b506ea2cec09d92e498bb1f843ee83b10ea22cea613c511196a25b46cc83491bea3ac468a8a8e975f0b943a98ce31aaa259c11e8bbf0dc21f7c52683b106ea04ec79445fb8bf215a42de8511196a25b44b389711b32320433d8bbf12222fa47a693690c8617ec3224b4d836e2bdc3d3802d153a2a945508aa312120b944f78b4d12f22f8458d8cb50e3616e45a8928b25d2097c1e19244969b30d467a83b10ea24b5459d894e95ef2b845568ad70b7a32d44b68d99226610344e0cafb153506de3d3802d249e1ff494981b70bea188c92e8ce10026) (ReplayFast.packedGroup 6 0x377c1e188e4929b17cc131816b11a5252e27484e51a19251e9af8d5c91cb3bdc0408b770da5130637f92a90fbd01066ef85fb25aa01047ad887d24861302020c5fb25aa377c00f89cd0ed61b442288cd70111007e34886930d0e23944a3894b129e010400f8043129a24542de85f91c921b624e6c5fb1bbe130400e82eb18aa005409d8fd106de0dd40e186d708ae27340b585b0939b336c1d744c18bf64b546ef89cd1f8a3f5c7e983fd24de16dc3b681350da617cc15484c909821e4a7ebc5af0b6204ec77b8f4b87fa010a4e6d2d51e961d8465789cd026a2f627e9c5fb1b12377c36b86d10eda0adc131813b123a38d41b84b1588a22c527e2c04100861b5a7d6c017002a34e27adc6910d2634e27a5d2d51a8e27ec00b80150086438c8f74f45868e38da78acaa315662b848978fb29def1b5c15b86d09deb13a427286d09dbf1b4c27686d686cf16dc09e83671cfe1e9276ad39715253b3627284789d3b0bac947836d06ea0a1c94b4e8f8cfa1c02745c49109953a1e345868d010d39fe345868d011131361768c4c9cf71bb452b4e79859a09f4143836c8ca319443cb4e6b803a3b0a328c6510f59387e39786892015378e1658e2c9bbf2e540084da98d12095c77b87169b3f45ec6cecd6f0d6a12f40354d9ba34e42c26cbc0590d6d360e59983e09adf1ae414686b49a8f200c09d92d5247a0212401c08b011a200a6a0d39315492cde4dd89f914622cda69dc9b313e228a459b4d39808600fc2b24d1f85ca3aea5c9c7c717260d5a3a4c0f706921d2475d4d1b879e485a68cc2c9041608e268ad36315cd344e3d183309a0f1a3466b4ca9a6020dca639c695093a497c3b3901c98db1e643c782ad05993186345868d129d2f4638e8a6a973303fc6c04b6785d63eb25a4cc4b0d692d1e28f83008023322c0084af784c60dc250dc5b71b3e16c24a8c3b100bd24c617283c11add24262ef889b17d624c246fc55d12ea16ba421c3c1078601fc19647c581ee2f423a4c081065911ee01f80410659044e20e86b482173bd43e040f998e637c2008c7a7005a03e408980f9156a00440858ab30dbe0fb666d8a8a81f32bdc1f6914907da2bdc3d3802d01f2493c3fe92931a06164c9a886e1258903e600893bd01f214441f68af71ae61e9c01682df06a60d0c23d8acf15d22b9c915856911bd11ee1a1847b277e11ec2888d7305de15a43a487c50b7a366c3de859d12da23c46cc8c8717ea272c6888409018a02ac4c281a905b511ee566856908f50fb657b8011277a03e46b987a7005a0b7c4848843154a268c50c8aa115462ab49c98aa7155617e467a871d1a3225ec4bc85c10b86246c5f0883f0dbe1efc95e8e7b06ee20d489c88c7039a0fb435549098ffa344a421c51100220d349de8af701f235cc8248bc30ffa159c4218acf15d22b9c91588df8b3a23c44bc88d1277630d2421c01115ee03e49de834d20921ff45e1856708f6210c36f8df5151d210e3d3802d06a6004457b80f9277a0d3482487fd1786159c3a485111ae60bbc3e285bd0b3a25e44218df522b1210e68f86c319e91f1628889c315ea44dc5008aed22be3a94746897b12f2320441f88d10a9a1c04058843b036a0b6a3a4c47b0e922b4438e8ad48e9311ec2888d7305de1d2471c871d0e4e1ca42de85f9137628c42ce8951081e23c4486936911be15323a4c51113862bd489b8a3915da457c64187dd1d4a1c8438f897b12f225fc640883f122223442a68f91016210ec41a8831108623540da8cd288f714446b98acd15c22b7c9ca85bd08f633d207ccaf70f4e00b400882df277a1c2407c87e30e921ff4649876313de4a4c3f885f50c4624240098ce10b264a2c4a893d512811c2616f869704be2d1c8928765002a04ec1b98a1b207903e60088af701f24e8a129c2cd0f2503e65a4801115ee1a549de87a7005a0b7c3e280f90782094a07cc0f921260d3434a82df0026460424d87092272444c02c80b70e2a0d845f9470981f2004c09e849b0b6e1384849834d0d2a0b7c5b388d306221c2405b879304522e625b3c0f9002604f424d85b709c2460484982df061a0164061911d0f260d841148c9881f30f0c07c8bf28f8b31844a38087010a1f125a4c0110f4e24740164b478ece097489248058fc600548a58804961b2d1c0354af780224f9c08549c18e86377a494c065104b07bc5914429a07a01ac09a927682170044085842888f716744bc44298f4e10a40164467a07e1d0c70f4429868640ec6bc868b05be10a40f68825208510a62148743068640ec8cd86bd01a613144f9918282171e9c016801105be042a214c34f036f0b7c81e903f062207bc06e806a82171a241a18eed13de1cbc81d8bf922b500463d3802d0022042c089d24f0ffa4a4c68190cc821700445308ab5036e1e9c0168abd1692042c3a8939b0d5e1cbc6fd8b0d15f610a2085cabb245232d44b38bbf0fba1f7c2fa83b125aa0b941a4832b24e235e2008c1b70f4e00b4494801114d2119c6d2924f0ffa1ebc949810b0226164c31183c91bc5119e56785690a222ba42338d8315ce48ac65a8967177e300461a82a51655119e5748acf1b062b9c9158af6802306dc3d3802d00221d446c1846708f62b5c92787fd16ea4a4c3118fca88f71d443a98f4b15a21cbc94186b720161c443898fcb04fe04ec11f912705da))) (q (q (ReplayFast.packedGroup 6 0x2de63718a5c92772504102935b223a02fc4a0893b040a16bc24292110fee1d4436e8b78928308142d885af026a25046cec1c72306491c6258224928308142d789410b6204ec09a8b51017e44946ce8e7f0205449610285b1027602fc89290b4a3571b748d551258ede449288fcbeb00d61f5414586b6928308142d7808f1a66022c99f8771078e1fda190c2c722bd08ce1e387f2840b183431082050bae143c84185db212602fc311823325122a5c5728771058e1e4c6258bfc846702fc3068621040a175c28790830bb60c843b882c720821e4c3f58c4b05060aec105908e840b18343118621017e424c1029289228e452c88f841f084e143c8e88c4b02663e744a44205817e424c4a0911d0c3a18348a19225127648b488f841f084e188c31081030c1a188428791d10e36312c3598133010e08140ae82e1062908168a693410f520ccc7318205059208ca8e8c7710f260b1c03581331d0e4f64043493b9a6215148e880df01aa3674345868d120e4d1449d5225817e46068c09210a4471b74571521195b246ae3718a90a3031b743748a92928302fc8498941228e188c849862112824a24683914b1dce107c8308086a297151406f80d5189641f683e86b4a28f3ca454b5013952e1b7c5724f2995ca2ff636f8adc928302fc5fe8ee720c23ca420f8d0712813ca605f86230c420f141728f291b7925068098940a24b1dc48f450d98dc62a625fec5450a7e43c40888bfca04b0b2c11d828d0f253d6e175801504b2452c1b64d258dba2b7a328c34b207110be534838515cd0c8631186210207164c060c6e3167902fe060861d0206445419091910ca210bc9ae8539017d1946060810318621a3c95188010c3a445419091910ee646f432885db2106175c657850f0e262d5613e87928ca34d6c88a442fa22a1a3c59085b1031a2392190c7730d1e1874328931316aa4222081c0c10c3a040c34387691bce21f489288e48207030430e8769224a030430e81030ed2379c190842f0bae3f4c69286911eb6286c05c90249fa71874047845521b2252a692cde70102176c30e86db08a6286c6be87a48643040c06087691bce18742d781c726b5040e06087690c3a19445aa908908aa160c2ae40c181821dcc3478103064244548c892a31a490c8606087730d1e3f4c8c09146818346ac060868706421e92060d1ab020603042e785af038e4d6c40087f281831da490885d90b72424c8a18103018241dc5e7d1c322aa398c5e740c1a35644948c680c0a24b0234892518d8fee0f2c107908909ca1b62060d1ab0fee040c83285b7231a030490bc34507ad48468d581030b5e071c9ad9026a3f3338c54051ef842e0aea8d5c6230c421da4844918108ae085c36c51818d223dca8aacc1d17c236848aa8adea2eb1bac521511d8ff64bf23bfc77f041a1b4c88e86d8a2732f8444b8b1b20bb1f1c5424fd38c42188c05d4b158d222c5400b4db5878e4d64043402b85d600aa081c1031b6a071c7e986210c4633248b087691dee42244f3905f010e04f482e4db58d0e107c6838db50f493f4e32891bd038e44e2081c1031fa517ee34885fa9fa7194485a83c505ca1df496b875a9b6b0bb47e241038c42188c30687691b6a42243f58fd30a8a0b9410b8102a2bf143c3c9515b95d62b7438e8af0a2b31ba43758a449fa7420c2eb85a904a20b1c2878fd306e145262238478a28f18843119002a2731a442fd926e9b6b36d4844512985be46241cc827f06e544963fb818d143616dc1fe89e6a23b1a4422b50f38ed22dd2850c3cb214107d613281f49297363492d894b25d5438e3108623002d42ce310877909364c4c2db86952639429600980170079424e3fe8d56a10b1a24804505381aa150a827c59b18a140fe8e88540a037071c80d8714a03b1b9c539501b838e1ab438c5017929a3bd42db4ffb8eee3fea801c4571ded3fde10783471faf331c6ee47ff8b6e16bc0af93788ff3377c0208fd70c460f2468191150ffe1fe49218af782760f24311808b199a0b7c2d88d5d1b122bda7ebc0411bbe1ff492792931f831da48444a1f803a005422b877f143d27fe3bf8087088e279a4f9d30f034d19461e38fc08bf71df422886d08083377c02086510d221a4c34785fb0276065471945fb972a17ec6ef86510d1e1a4c34887a3008227cc30d874893e718c44ff89f309d61384277813d23021b646668d89041e0b3480b8fd380b21e4a66bccd71c6a4a62724c89b1c6938ce045808505da3332664cc55002932fe66487dc8ca301046ef85fb129a194400e82eb18aa0054307813b032a386c91e8cbe99f31c6c77c4cbf923a38d466b8cf88ca3377c020894d0bf62474328876116fe251c89381351c66183c65f8fc5093a3bbc71a82e51c3538ce4728e33211119466ef804121fe253447286511f8a004c1598c4c8ca3253400d80171c921db415488090ca116b62d684009c9318c48748ef6997f064c0ca8cbe999b33341ba4e338eee097438c8c4d093a010a4e6c0131f890aa615682a90da50ace15782b30da5253627584ef0da101065ca8040928f095c39a87128083377c2fd80410d261a3c00f813d16a2251c2db8d89011e12344a6401f9eb6007a4a3c13d128e2d42020cddf139a010410a8ede9abb38d42d84cd780ce38ca4e6cddf00821dac77a86d10b6e114498e40418082) (ReplayFast.packedGroup 6 0xb1c10691250db20a342358792a24b08340238234849f0b1c3d48957049e4554279820d008e1e4c1468234a1b3109447d91e708de3c8478d43218182424405f421181823d6c05f40c18c46188405f90930642109420b80c11b5601fc00a935100861b7474e8592818302fc190841701821dc40438211209602fa859c1ef0d793a763b486d89843312c61f432198420302127c95712be2f844888da1064103063118621017e424c0608425049e36ac9a886dd1f82164a127c0bf0182105c3b880871d3a084684182c7049e084278dd08f15ba3c6c52a42118796084415d503f8796084417383309d3b030405f8417010e3b9c2cc903f0ee2188488e83c704b2084474e40c18c46188405f80c121c600544c5c043214a166423f40c1817e030474385992011030605f81030b4e0304849898b15ba2b94370821314a9262e060908f04270d140238d1881830304102898b0426021a83dc2c924a9414e0238fd49313188c3108697002a1dec4c450358c5a260c0094f5b8b32414a794c08d09363632767c3cb21ed3ade9168d349c8313941fe8a1a827f019c2488085027d30f60f3903498434a9405f4bfda07a3d6a5ebd2c31ea241ea4b5c4b10956190a3ffca8525fe29ba335caed0cee2b7a190c64315a908162238400820730f405f40c18d221a4c04340bf817e08143b180c10cd502fe1028763020602fc344872f25063af438986b70f260a9c49540bfa12602fc10280c126ae2bc43b1810315062b74190808d16aa2f5c2dc85db2106175c53691a9195e143c4b68793113a0b2c4bb8a548643424c05f820501824d5c578876302062a0c4b585b90bb6420c2eb8caf0642126c3ff871514da08f459f83b11d6d0c86190928892d70814060896b020702fc060820521264b3c3f1862d0206267e4c19288817f030410280bf0ec619ae40087ee84b7251c96740bf818208143b1866b133e2f5c05f86890e5e4a0c35789291bf61adc3899265253a096c4954bd7811a2d542ed90830bae32bc6ec850f0f2609f414382851662308404240bf933e19ac1028763018225ac2ed9083195e02fc3ffcdd9011e126c3ff80890e2a390406d893b9256476205fc66b017e24ec8f44b5591d216bc2d88495025e32bc8e7499f840a1d8c33592250d121cbc9418ebd0d6e1c4c3c9892b0592256a49dc2050ec6030449d87f692d723a48de933e9277464415591bd26b6176c2eb8caf22bd1cfe3748ad88d5b0b2c3c9466b817e424c10280c10ec64b3c31680690e6a143c3c982cb1efe1fda316c77909362e04859445b91ee314c35a41038bb21cfc92040c1a1260814310860d0ec602fc0608dab15ca2a5c37386df14aa2b7416486890e5e3af43c940c1840a0304081842fa3561b8c37286890e5e2fe452241038182081405f8a930dde1ba45288c6915b1030610286210c1a1d8c05f90930c5a447430e914308b6188c2fa81030d5a10bc86c80c10dea0a4c371899f142a2a2c5478a5d14e62e1c19b837905a2255c4aa8c1126820ed46ea8be1183a225c63e932b19960c042e082771ee220e440f888710be09ac09391d6885f26dc4fa8a2d15262ad45678a6915ce29fc21785930cd62e1c38d895712aa257c6088dd525d2307444b8c7d1222021c6658f471d9e029413b883110b24c1c40746ad983625ac38d91ab0cd72ad45678a6915ce4d045c3462d8bb6420c2eb85a7195e143c132cb550e29040e31186210fc6040a119c34106550816119820504ca173c2d78bd7100218b42828d3326da1dc46e285950cd508ce102826517ae04ec2e785af100218b42858505094208cc92d462d8b9e165489d426584ca081405f8bfd2249099605f90930d5a2a5c5728bfd04ca18b42ed9083228e312c49481ef0d7a1e8c91683130dce24ea6bec6e714a924ee1a58a548c5b081405f85af0b6234c491681c70c5a45a41a0919b05ba4d2a132d0930d5a2ff405f893b1572450c5758af115ca19f454b8205075235f42dc85db2106460c09085b70dbe2b7462582250dce295416581eb0d7a0a44699808f04c935f684986ad17fa2a0c53682d112760ea4578837f017e2ae48a18aeb15ca19f45698a97146a26fc102851b0b5e16c409091830b82170c794914b0972107c69991db011a13748e8813f1afa01ac6258019014a099c3c98835050a0b2c4268a5524ae033c19a91d506020ec444c88a722f1474684980bf0d5a2a5c10285b11e52452c2d781331f3a45a28c1ca8314da0b441bf8ad3146a27f44df91a927e2259c4b885170a32229c48891d722f210e4122824710223de458884f70c852ff61028bfd1b3b237c8414bfd8d5a424c05f8ae5152e08142d785b1026a36748a58bfc927708143fd938a8d5b1ab410280bf127644962c1939c91bf0f1446f50779bce1e0c3f946ada24a24ec35685d920ed44e616581e90475449635685d9127602fc84991430b7225068a6922112da30443d493190dc60cdc52e493b8d5a420c1e2820511bf0b9485a8fd10ee21dbc09d875a8d5b081405f86ad0b06237a356c941040a16bc49d922d038e1ab472acd7b0d62466a356d093128224ec10285af038e34cc26e84b907f2476c88e91430b6204848ef83b1266e3e743d2927d0d5a04cc3c9806b057a0b2c73187a912ae25845f088971056417491091251caa296a892d1390f760f7a82ed05d14dd)) (q (ReplayFast.packedGroup 6 0x3a1c4e0892917fa10a20b8c083029a187457c81710b5b084c7684171810617d430e8af909ae03042028511029a117c149895712aa257c5e28c7d12222fd47d98f4f190e4afc2fb85ad0b7a272c321864512d6133c27d8171164916b626b861d0182020c2fa8af9080a255463e8fb31e9e039c218814d15ce1b7456f8621179e0f1c172903f0f160cc404382af083216b41ba477f887610f416a82d3165e203c21c819b11ba16ec82645f797c214445678ad114ca2b5421d8b1b16be2dcc392872305aa0b4c5964405934628644f08aa1154e45045528a5f15560e3c19b8b8712d2255c4aa8c110e4a1c8c60e8c7d1baa207c418884f080a218c2a682d505a6169e21d880e880b1e7c28c9028829b135c041861d029a00b45b680830bea187426b88fb09f2053401685a705de10142fb86e3152a29cc54c867d04f517de1778ae714fe17dc13d4405959e1b8c54740bf92ae25545f08c7d25be345483180be829b020c47d84f909ae187457c82930bea1dfc20289bf13fa2b4c55c8ae5152e2bc42de925111e232045f0890f0f8210e41c8814c880b135c30e8b6d0efe23ec16f83c7010613e430e84d715f218842fa9181080a4044199903b128231341b683751d0e021c81e85a91d7a1d0c20e8e8a92830abc4c644058a22255c4aa895f178a2f8463e891122ae02fc7d991cd0b7a272c3de86431a2225ac231872508091dfe04184d70efd23ee30e84d701062be42fa88fb005a169c50f914d12822db494d934f23da16f428884370cfa4bcc5cd4a1f8ee218843fd904105562d6a47dc4d70c3a17d4041877f018223ec5698ab915ca2a5c578926d24a216f470487c091f7187426b8b6d0106187457c8a1f11f63b4250fc621143e2f3c04180c10bea187426b877f15f2255c4aa8c7d16ae02fa5e7c78b1d0d2db655a86e315152d5e30e85f50a2202bc8e64a1f89ae451c26b89ffa11e23ee105909881830f1c060909a8eff2aa42d3cde11549135e3b884d70d0e3dca26bc0830c3a2be42fa85a709f21dfc62a89ff05c612f447d8add15be281c26b896d067632da47dcaf911f60bbc50f8aeb15a62ae45788a830cee09ea50fc21721763a7419984310f52262e4ab895517c231f47d9933491f729d4555837f12960ccc85d44bd8ee20f1c09e8c4d18160a9c81e85090f26016425e90608eff188430e877f11f645648e0498995522a9c53a8aa3148e2aac19d837f22cd252e5548aa71546459c55548fb95ba237e76e8a4e8b4f169c62a89ff0036085c1e582e923a91e2e00d8083078e04f41768b5b19ae32a22d3c0830c3a2be43118621143e1dfc2d3878b07962d6c8e18bcf1da248a44ab89550a222f84503866b0ffd20163748a728f172aa4551862d8dd6291a2d3c3c705ca085c6bc869123a913c65548aa71546297c55583370e3a453a26bca4f07964342256cef3166a12b43214477a5fe2552132c67725fd030644d85a916d902fe5678aa1151e49445584083817e020c30688011ff9020e278908301061d8c2ed8caf1bb24b8c06080bf2596169c1328085239e0b8c06d80c303221fda132c4d70b4e02fc0418763212613c484185db195e09946ec92e30b7211dc88e92890026360467090a520ae010c5f88bbd12da274c60887a906660cec89c92c48b4f020c3b180c10b4e0f343fb45a78106424c05f80c108ee13c42d3911d0ec6420c2ed8caf04ca376497185b92512004c69c85aa84cb140c24d82648b573e847e5933127e643322d3d0830ec6176c6578dd9223a424c316825b1306095c84487a300fe429438a87f70b563dfc1b982cb24e608d2278c0bf209613c229ccb3507663de2278c083164211dc060876316aa3e846c0918711d200540218bbd219a44746708fcb21264a242d88121170e255c44b84d720ae41bc62d44d78106030446f92ce88ef0304041876326f5040e15e83e68183020c06081032106169c72e40c1817e030420b84252126188c31080831b56004c00a84d726a10a0e3c582a70e25040e05f80c1082e188c0419091264a4c0c04340c18c46188484980830ec6030408185db2106262477d85a7195e4b8c72e87151b5601fc852892b04fa08d47c640c18c46188405f8083223a1f8c402903521c6262a041c0bf05061094060909316ae48b4041876923b61dc43b785b720ca371478d846f808e23ea041c2831b3a14e42ed8b57245a02fc2108417084a030484987f7231e069c1e5916d1a0a11bc23b8047232a13c478d85ab2116252c19380829b3b02fc1418eb716af0a0c0608b5723b636742d74b57818242d2190c6dd14cd0aee107908a8507040c2eb90830bb60aec06080bf0506312c1128d6f1eb61a2c9d84283817e166408185d70bb60aec14180c1212639c41908d05079a1fdc3f987690f0e414c78d43218a06120c23c8047064127ae0c686999c8216da190c44b1e350aee06080bf050616646ce85af0b622d4409d925b057600542508043214a14244f542bb8a063b32141c0c1049f1dc49bd42118b323eea060c0c1049e02fc10886210c46004c8259083058e02fc212877107962d3410b86d9057611ac1418792849f0c842ed8fe7223a030400c86210c46004c00d8db52106084429e85b9017e10943b8861d0bea424c127869916ae4362127d13b049e29545368a8315ba4edc578424f9cc6093c7288afca277) (ReplayFast.packedGroup 6 0x2c40888db16221294122875516e10dae0608ad51576093c67083cd06d62e1c4c58a6e86d7093c060808309e2075455d847719c20f34288898b0979075623b808301822be412780bf03aa4cd44b6876918221fdc3d483cd06660cec84485191491075627880c108ee020c57c824f017e07543b487f707620f3484485fb131216e49a785bd241a17dc526837f06761ea44b489610e361c744158acd07be1a1c1b582bd1ba21b424c4c76913124154695922117c63b424c4c24f0ed202fc3fb83cd211217ec8ca8083140e25b46cc8c1114061ea406283330a323b44335908722b20cec527466b8d26261228cc5fb232a1fdc1e683d7231a41920eac4f1018211dc0418af9049e02fc3b487f707620f3467085fb0a321ea44ab889703aa1a1c6959017024241720eac083049e02fc3b487f7079a33842fd851907622bb43358adf03aa16e481785f78fee0f348c68b1e8a330cdc19d8a6f14ae30ac3bd91d283ab2a1456a8a01138628e428887a91e12255c4ae895512c20b5c5e28be1105639bc674899d081a102496f9117057620c40ea8a5689e3030423b808315f2268c50c89e115422a745558aa714ea13c4552914116ae17042e185f70a320cdc19d8a5f0a73291c16e89888a330dfc3d489690a321c9429c8fee96af32e45f88a5f12da0b7460887a90dba0cec5518a47131307b4328919b01a63182278c083155629d412780bf0ed21fdc1e687b516ae16e427886871dea2c7a278c4f1131a26225abccb917e2297c4b68c110f520cec523898d985630dc27cc0ef218911de04180c1049e02fc85a83c505ca1da43b7875b15ee04ec0b883751aba0e6c0de81c303922c8c4c6833f211d0e7e0f686bc82e304ec1e4836e818302fc7af824f017e05c40608b6b16c63c7a0b8cb6b16c60f348a290f500262512060c0c1017e2d8c0b8867d010602fc127839f0a222d5c5b684f922de2dac1e6905708ee2e1a5b6cfcb079a2daa5abc3c516d50e7e5b58b63079a1ed20b8c0bf01062a94567839f0a221fec27c916f02e22e1a592c27f04c52c5e6819388943f07b4895427b80fe09ea4c5c2dd01e608ca4a0c03b006e38bc4f24265a19a004c00b801520ae4d447d0851104ca25123f1c13b220233323bdc69304123b7a310c0172005187654b840d15b916b65508b171599093e05f824e8b4f03dc5de44d7959e1b7456644ad94ea15dc53d4471888a1a121dac15b0b610ece59181eb00d509ee16e91ca818335dc05fc0830c42188c05f80c11f82377a060c6230c4202fc00a90e3002622c402480331f96187486680830f6a17d46d580c10b260ed4670875b20ae029e05383b304f50ed605f86210c4603042c98dab002a438c00988b1009200cc7e5861d219a020c3da85f50eb6415c27c8fa107670b442b48fb5170e0cdc1bc895712aa257c4b083b5178a307463e891110560c047a78fb3019210f467d80e90766214c81684ac829b3e845e692c4818302fc31086231f8102fe06080bf029a3e22202c03719f50fce3478ffa829b020c6ef868f0c46188447240bf8106187457c83f3029a03043f1802d079602fc55a9229157632e453086e52192292205fc0830c3a2be41f9814d0bea03043f1802d08e20f2c14984d7080a02fc3d486e30dca0cdc2d3842f14b9169e5ab8b6d014e2f3a05fc0830bea187414980c10fc62be41f9802d029a11c41e584d7080a14444ab8955131602fc5f08c7d1e9e039c37286c10b4e3e7c5b645a7949a22a41678ece880b29ec20286dd170e1b9453e8a5b18d2290a202ca7b241a28444ec895712aa257c4c58bc518fa244421e8d111e9e10e420244d795f23454573922b12da32e46cc8c81182229a46888f4f0f522c941a090c9018a039c85b44718106187406087e3005a2a9437186e50b4e2a220a6c14d018110167b88cfa87e70304347877b1ee505363bd87fb07e5030631080830ee203046ef8f890ffa0ad415587ad0db241042388c88818318740418af909ae0534060802d080a250499a896d18221ea419d82131491101626b861d01060304016814d15f217d44a0840505de16b450f9011164a1b945e78b5716da19f40538a80979f2d5c5b6827b0426290a5b6c21314ad2d5e1098a4c964b0cec1098a50943f0bbc4ab895517c231f468a8f4f143e2b445408aed014e09ea50fc5110cfa22a416780e7079608ca3ffca7b15aa4c9c48b82d7174e171494045ad934628644f08aa1154e45045528a75155614643d4833b0b4f084c523451986fe255c4aa8c1117c2225c63e8dd5122e1c9439188310a3222a42a682d905ae169a28cc8590f3e1464678824723f51016041894109ae1874060802d029a2be42fa84050a2216b425ec95712aa2f8468a84bd15a229ac8118aec897b19f43ff84bd13ff16f491049418ee21fec9a4477f8dba29f225eca6525fe29ea0b8c95512ae29a453f82d125fe4f143398f3c8183053422f861d09ae020c57c82930bea03040b889fd146a2bac5698ab915ca2aa4578867d0b7a14443bf8a6d097a2b74838896d12e2366464089111cde3ecc3218439087a37ba3bfc5bd15ca2ae451a89fd137e32d44b6897119023c1c488877f1f6505c604180c1029a135c30e8af902e22ad49148abb1972298425e88fb8dba2aca0b8c14d09ae05c425e89fe8f172a942fbc6dd154512f625e86230c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a24116836886cf020c59f877909362fb45908f29026636242f9936720a108b612780a7251208b409c80c1005a02fc3b18b551ab246bc27f422d827200b412780bf08aa02ea09cc02d0b4e00b40608139014e0dac2248455152e2b9436f822d15b904e6053802d049e02fc94483b501fe2ef42af84a515ca41dc1b38add08b611142368a1b21f61af409c93a913410d9e053802d017e1b7c1b3436b817e4d5c05f8b63014e00b412780bf25120ed45b5436981ea2ef21b3c4f1152d0306053824f091a0da40609283133d03061b4848d005a0d9c0604369891a029c016824f06d6267c3bc849b17da2cfc5c08135027a0da42fd894886d7029c56e848d005a093c05f80c106d612f457286df08ed12f605f824f005a020c24680c1011a35d42d5436b95ba0dac22490128183029c12780bf01060304944448d814e093c05f87fb162d11de3428a9686d711542299289057704ec50d40a7805a02fc053836b097a41a46f382bb045a2ef493d8d6c889f1d143c9422d817e41a4046824f01061124272844f09be36342d785b720ca46546c48ca30266312c3c986bd059a08b4114832c857712f405f802d014e0dac2d390691bce11dc246808d09ca0aea246c08d08aa3f4c2469066897b029c05f876f21690d9e2fb80bf06ce341c24b84bc8bf732bc59845f78ede379a2d5c4550efa2c5468684bd849e02fc041808916a2362413192791c92234a1b5c0a7017e2d8a15dcb4d1b19029e01680bf049e0dac05384bd1ab206444c1919105762ef427fc4f108b10aee05380bf057513c607a898e897b02fc9ab80a7817e093c016836b076a379c3f984a50f0603fc5de855f014e116c222846d143643ec35e813927520cc2053c02d017e093c1b580ff177a0ed42528083014e12f42228a1b0272010c876908e897b1e2c4c591ab159e2b9c98c8dc314d1129605f802d049e0dac81383b58322063434c8bbc86d7004c7d640c182762bdc00e8a1a814f02fc5b5402d810603041b580a7005a1dcc34784a509360ed2252c0c106d602fc04180a7005a0aee12780ba814f0dac06080bf0576029c59f847789361de40418f29164216dc6c48133195e4142053c0bf049e030405d808305760dac6ac83b1232245141e690cd19c2415c3da80131f96164c458804900664a2c1bf80a70b563fbc16e833308f50ed64b1871914161b4a05dd1150ee61a3c1e680ba86d7030412780bf05760f1459f8d470eb50aee05f9357018109963728a4883ab1b945234171824e0d72060c0c1049e02fc04181d504ca2b9401690b505ca1dbc94482bb027635740b842bb85be2bc4575808315522b4c2de824f017e4a2457b813b079205c41ba8377073608f40de81c90f8225bc3fb89350ea23a3c591915a84cb02fc127808315f203040ea8ad315722bc455485bd204e09941b58a8317e225b46cc8d1119d203141e692891a56187415d831b21190aee16e83cd0c3a0aec335908684cb02fc06090270762020c57c81d515722b4c5548af10b7a093c132890d08722bac2888a3513fa26fc5368cb512da259c6cc88a7270e3d341b58a83079a4a7c9448245048e090c2668f4286d702fc13dc769216909965788083155216f45e28be11a2233a465a87c10f7a2fc4062840314da0ddc38d915b15060b7c18a81e703de49e483e41d58106030457c80bf08ee07541b5826524522ad499a8cb912da298460882dd0f521b74199833b156629249f283cd076909961b58477017e0754278808301822be41278511094a1ea41998265097a13fc36e82dd011a02fc13d903b1af639fc1da80ef20850ed604183b503da362483991fc84f7023428880bf010635cc503908f235644b42ce876f12da140c02388f11b3209ea27fc4bd099a1ea42888083136e27d4567922b1a2a29fc27f833b12da259c478890d14a2366421c8a0319d203149be8d7315b2218c374840905b20b5c0058819119e215c22080e90aa112f63d493190dc63b4404687a90666144405f833714b6299452e80470ede0dfc2de85030f8225b46cc8c8104f7280c67480c50806198a132caf90f520ccc13284bd05ba40ec2fb898b04f517de1e690f5002611ea25ec7a9263212f42de833714c912f619b8f2706660cdc53593e50cfa0b3c9f8426595f21ea41998d73140e25b44b3886b059e12f413283cd27c912f62fb86dd097a4d422fbc593097b0f344c544a589e214441b58477017e0754060808315f2255c4ae8955097a2f844938c7d05ba34545038941094a023427f85b90b7a0ed428cc6e5149913fe0418be1140e0b745e2824f017e280c67487c10f7a4c9c3b780c508060ddc38d80af0fee4df428c83111cfe0c746c480c3059a04cc3c984ff0be512965e28bf517c2144412780bf010612949a785bd241a2d7c33e8a251f960b641e687ff0fee10ec3a889a90d8d12960418be1140e093c05f9327015e1a2c3468a1b266604e4998436b83aa020c0608af915762b54573836b094a1ea436e8b8706762b7c5378a571af64df40698e7e894b02fc060808309e2075455d8477150a0dac2668aed15ce19f42888ad515f2255c4af84bd178a20fc454891105b20b5c25285b91a4a14642018533018a395228ccd7b1cfe16c42d78133091a312c859806a876b0ed49be44a59402270c51c8a0319d210e406284a515be4df48cb44a58812) (q (ReplayFast.packedGroup 6 0x86c0a2404387620edc4e98906805f25244aa8bbf139a3f2c00b80150026010c0178751167d010e1db8b3c805f27347e5894912c220ac4aa8bbf08f64a24021859300be093c39889ad1f420cdc6d888070ba61f5c3c88377005d2cfe00b80150026359c59ec5e7120d010e4a48955177e005400b8013008601fc96d86d8939b11ec944803d167e25545df87d9139a360403f91ff0fc20b941d88330965b0e748bb49d385ca0cc24e6c017002a004c2fa85f9165925662fc8958929f005400b89cc929311ec944803d167d24563ef8eaf203118be31790da922720245dd447b869218bc00b8015002611ec1728d1a8c5f00b46d8456f8bc6150201ec567002a005c0098043007a15bc2c9862f25121b743718b4c8c5f252459e8567002a005c0098043007a18bc66e856f0b2624543708d4b122518be4a48b3d0ace005400b8013008600f4240850d1f9611fc2b78d81084a36946ef894f0c5e15a42b190cc929315bc2c98017002a004c3738c8f122515be2b38015002e004c021803d1b0201fc36c8b57219a274c4a487ad10121e1c7e584810ade2cf24e9c01300fe00546c080170086159c4e98b579b9a1b5a5a6d351167a11fc24084250a1a253c2bb8fca93a7005400b8013008600f49438c5f13a52cfe3d4833b066e0512598c5170d0622a2596cd3921990d361a6801e9643161460b4963955a16f457a40f185ba40e201fc0f501e2332401f44c392c60aa43b684c2963f156c0c98ef693e70d3c16e8d3d1d76061c4f94b17960e114c10786871dbe41547e68fc505ce376c0e58b988bdf131418a919f0a7a17ba58ac4ed09012bde20f854500b21aea4ebca21005a28f247dceb912fd18a64c785ad805a26221f6c34f003f31e400f436b842a1b4a00fc621275e02f43d9900f19ce2e2c00f83ed0b5a0dac9358aac86d7403c1f68ce7275e007c89b8621017a1ecc5c585ad0ace0bbc66d836b225e17fc2fe85f925e228744f2933514ee275c206896d12ce0edc1bf879f0a2a36645df88a71ace0d641ab8537028e0a8473345ad8ace2b54550932712da366463c8ab119d2336c2d643ed803e2e2c80793af0ff231e4730401f9716007c1f68c7915390fb6807801f07da31e455e43eda75e02f46738b8b003e18a41f68d9912da1ef447d8c79266923ee3108ce717161fe44c4868f123918ae7ee871087db188405e87b319ce2e2c00f86290ace31e4559862b0ff2446c20683ec8c57368c53b462998f22aea00fc62119ce2e2c80780bd275e336c00f8ad515562bd447d8dc711c62efc71d8343950a1fe4564401f99b615243108b8b201e02f49d7801f091a0daa00fc621275e02f480787b317160d0c00f8967177e30d41d882dd17e6377431544639e5e15247d989cb1282118c220401f8c424ebc05e900f0f66159c5c58cdb0686007c6d08b7f0862368c2a48a7d14e629d489f840d18fe371a00fc0bd0c42339c5c587c106ee4ebc80787bd0a920b7c3fc83110c520374069801f13122dfc3b08e451e9638fa1a1cad71b462bdc53d4105a11a360205ec34317160d0c673900f05ba31442dc93af0c42169c0828ff707ae2c5405e90c4820b169c3fc82dd068631446678105065a2fcc58b8217031a0f3a58bc5a70ff20b741a185b9065a2fcc10b8dc90b612c561eb85b10b6a1564273860c95ef1fe455f4a1b9562144455049d79d622aec55991f1153a2a2c8839334935317e461a8b9f1f650dae1b58a87226630ec5f849a19d6600b44c1428988ae43040478288933f29f48fc8a84931f38e457a498995822b2438e8ac491f72a642068ade91a7142c63648cfa79629f2144c76b05111886467868711f6006c1a182dd1fee234c74f910d1fc6114c1fb8451042e278c35a86210342312a469cbfb11f61e0c46949838b562a7a4b1c2a91911251604782cc91f71a1c6b58fc48b0f18542c3855e91a71a1c35a876d0ed62fe44948419083a005c4f1806b0686068607981a101ba0452467c34f207520867e88d4f06dd060e0b18183034d00ae1d0802b06dd1ffe8ee806a8f6b2b843da87f78dd22bca3dacd99155a117c1b587f70f6a2b5c5d98a590ffe4f4c75947ff8a5e16f47128af48fef2ab42ba8ad70f6b117c7918dd68efb377c565477983de01aa3adc1bb214500ae176802a8eab203c1c688308d0b0e3c5ef466380b242aa318c4210a8d18ae0828c9919622612311cef5094118360c985f68883208446785111e16153467d8007088117ee47d8ab48bef18ac01686308be716ac2d385308b57144455745a79afe2b2227fc1df040e08da25ec0ab02a22cb208fc0e3069e166c840811e88eb129435a808f055a11d43c744a58d6a38b43cc847588ea3af2246c7f9159511de2ec8a7888b747dc86943b592f63044808436b955a4eac57040bf8c3a2aa2041c73513ae1e42016c02d0c1a020c05f933a86d307bc35b414d8a0237e20a2cd8100fe053205dd115079602ea09fc16f0289020e05f9293010503060f58b2281070da405f813f005a18340418017002a03021b4c13f017e340c949875a86cf1c8c3928834849f005c0098015128908b6553856d156d04fe016860d017e1dc43f740bf900200b2041c6231b5d00b605f802d010643cc6ef413987fa115a060c01314363634009813f0941029e4498550805b093c05f802d014e03041b5813906ce) (ReplayFast.packedGroup 6 0x2e5453d40e58b1e03921a8c351148629fc57d901c9da303c49be903b16ef1a2c042466396ee198c80046fd8bf225ec37e8dd310790d4653c83511d9f2e2c6ef4ecda09e377a75cc0db18dd3ade53d8a850d0e29f43478a810e3a233c75c8a5b163625b46088eb7150627ac53c4eb994e61a1c53e834d0dd22a0a467c687119d3ade3488693066e3c943748b8714ea29cc53b932917393ace06d87a49d63083c0a0833089b7136c14d883c9d5f0b8c18a4c9f864a39041058c9e918b104c46284fa9643185407a8b209d3b40444ab8be10b8a27cc25987bc805f2e9c0178831006240543ef4dd38776374a74dc5f50ab6468c3ee4e8b8bfe2ccc3224e87868a39fe2c688b086070b5406483029cfb1a4434980b69cd715fc8044e6781da04ac0614e5d8b2a15047ac80d49c8316246c9446588c2119429747b19dd61ec2072c08901c938ce8b88c2298c31ee472045f38a3617ca503c7b9140d26a62b489a8897b009425e47c585c64eb2141c2ad05050b9e17387c4969704dc7194b3f8ec22cfa4e6c2e518c11dce16e89cc85d31dcc5a54141a1de036e1738140810b036c042413182620212095c12b010904de09b808481a3034404240d581aa0212069c0d3010904f609e8084817302e4042414185d20212052c0a50109006e00d8140803300640a04a9394a21bbc5494e558dca292a728c3cd0101158e224858d0ac5211e0cc86688bcb037c2f288469617011c5854e49825a48f218ccd09079a0c626b5cd6b13de0212720c917241938fe4b18ad69c733bb47d78084826704cc0424d2585ba3492717ce63243e25a2611c5110ada308c8084e2585da31ba70bc5110ada3002652c5c512c220ac60892d3107a2c6468749f38ada1444652901085db0bac17641c58832452207ec7a3065a071482140ef81de410a072c0f70692278c07e89f301c93826070919a98833a6c4bd4b778fa617b470b49db98820bfa3a4cf1d071e383a044c3490b1e364c584845513b6065404487a30e91276e4ed8e088113163c58484551b2606543a48b7705ce0ba40444e09a1d2156c6ed48e5832a2392701c0e11fd537be5678f3b15ad379e0ce86489bc3071c69984dd008e498a6ebcb6d0db127ae6a5804186a237d41a88ddf005a01046eb8de113d630dc1e787a31bb93786047820d0da61b6434893d308ad375e6ef802d00821db45b689eb86a200b410780f319ae31546e489ea861b059c145830d074d37361fb894c9b2b0f240094b6187221f025adc62516c128ae6ef8a9e93931a3c4e487731b2a06542fb8a2b09d63432444c2d11111195632a804916b5329e39887128bc729145248cbd14a115be65385e3261a15ba6e2d2ff1cf9370e046808b0f0136d632a8b5b0f4201226d7ca4305a229026d5c3b714f1369e5268c351491030e061808498b32db462c801296b72d6c6818b6a9b3b3d4c5334b75802617dc3b88b749b1b1b7c54644a5950e0b445384145828a1f3a23ac4a508ea1ada6c0ca7d237e462c1bf90449aeb294c38e8a4e8eab107c35d400f801e26e43aa83069adb1adc35e868b19461f52682c2e11a0923ee47d8e3a9acb298453185f9005a29c26aeca71005a298a6acc68901e12ec606e8bb0970700743468b829a9f107435d4d3f883a01aa077c0ef24e21e9269ecddf159111d623a8d39850a0b32171c2e105c60212692c0dd06820c422f7c5ef0fa9035e06b80849a371d341b444bf995631b2235c46b097d340e30b8d029a2b10c45834d1189de17da3bcc779061d341616f82e320b60fe40424d038c32004a176c2ed010930ce22b90c1186533ee2758ce98326004a3fbc7f71e66339e1a284f8814f029c44444f9841e377427c83d699c330ac86884f989f2331a3fbc20f0d221b5c2238a9b15c21fdc10786910da62db436b844719c20f0c5438a9b173238941a387b315ea263c48b896d0b361ed2670c20f0d221b4c5b68cd7868a43aa667c5db241132de76f86d7214645847354cb1803a00649d486b699431d943b38012830f26e4181800f060e0b541c68ff2830b061c0c28330991f0b7c1b94c878dba2ba263fc7ab0abd31e60ca801298c30f048104c5f811a023c1e74c55963a0f5a313c627002531362ed8dde81b303640424c179bbe2b0a5a8c8e916a202125fece03104108fe34492830e5e387c4a387110e26004c893823f16a24adc0b48f0097f71d741de87de97eb111c20b847897e749a45784be38d22114c5efc55d0c22158458f855c979f17848634bcd8d0e25364a68ef6811343a436d8081010f06546d34085810a02240438012977b04bc2da4bbb95c22ece3748a9a9733083c5a64b6d8eda1dac0094b57993e15925a6c68f1f252cfe3478e3e967b2bc465f8af293a700b456349cd86823aea4a7c74117f1252607085950add241e0d1866891df0744002800f05fe054474448b1808e364c07b88ef03123592317d055162e083c5838b7703220cb422990fa8b27420c990447b8fba0a943f043198026185c69f4145898a328203fc2cb0f3101261e6801280870c6452540158d16044a009c47b2512004c96286eb26a200542c98687129d00ce39283950f7d00be2e280178e461ef200ac013258a11ec3729288802718bc00b80150026360403f8043002e00540098033009222c423d9289129230440178ce1028a093e19b8f1c828b))) (q (ReplayFast.packedGroup 6 0x1b3c8ad449781661ee424b915b07da02f47998bd0892f15ec6024087879a1b6438d83cd092e1b6c34c8565010e1ee410b8081221213843c7808910151b6e6869329064e1a4436d4699810e15942b0861122c60aac0094497879a1eac75b84970aca1a642f4c6110c2a004a24bc3cd0f721eac75b8d0d01fe4ca43488f21002617a424b898883eb34347c3932903e91eae1e687e31a1a02cc22f871b0f72210c8ad83ed17a23e1c36886d91e66036c9948e91119e085c2b08e790f561e42421c3cd0ef61f8e10786d88ef73c7c0594699842e344c79043cd8f721a648ad83cd1c7202cc367c6ef0dd23c6c5274699879a022471c43cd8d320f341f68bd10f721db45b68eb71e6602f417283c30fc6262234cc3cd16da02cc40490490a2f117c4f180f30b420d240d1811c879b1ee43b4898f16da1db43a880b322b615cc3748f4283eb1b6410b8b5682571ee48ad812b0ed6023c4c780b30ae61ea44aa8bbf1ba60f3461b8edf0da235d410a845103ea036c28b43cd81661ee48ad857302561ea44b0882b057a023c3d186930d220f346ba851703e90f3634886930f461dac3dc820f0db213ac1e6920f07a71a644c443cd841e30ac1988bd107624062095c76b0f72334419b877b186e2f4434891d3185502ce38d87b91a7a3d2c7988e391e9a02cc046808f0ed6062c1e9844b0a0634344f387930256456c1e688010f72263c15e80a50f4633446ba8517079e212c748834117a1145e166828704fa0dcc09e8988879b1ee431487b90fb2202a095cafb1a7902ce69e8f4d1e9602cc348844713ce3bdc3b4812b07da259401a80bd05ca0f0c913412b8f72111c4f38769131e1d443488ef71e6238e47a58cd122b60c6c75b850d0b3e04ac23c8bf5080634cc6ab89f30b7248dc4c4431b8ae22ee2095c7b91e6238e47a58cd10a1a167c5fa8d5706364042059cd3d016604aa1b8c3c316950c6e0b68f311c721ee47a58cd11aea18a40fac95717c2368425a87bb12c220ac4aa8bbf0f72267c71d83b70c0233541ef82bf1df504ae68580db1e9604ac0698341130904ae7a6831b1a16036c7988e390f723d2c6688d750e362f441b8832b06620d2410b83a922b6004c1e6850d0b3e068c23c8481021a145c4ab90110dd6355c21080c3031e04ac337866900d620042dc81f5131e0af46c045178f7245542dc86690c1e26221e6c7b91d6e2e1c4ab8be1140e262406a91e501850dc67988e391e961ee41d88517243e3adc1b883cd131e30d401a897917c2267a1b8cb6d01021b6218dc0db0636210c195431b9a16036c18d8331042e2d2c009431b863603ae1e18dd68167036c69e8f4d1e6238e43dc8f4b19a235d438d8431016614344b2915b01d60d045e885171bb60cc405282170d9e004c3c7879310020af4166898f04fa0a1c425813706e1212e375838f15b627c44d98a2914fa46fc6c087231e3a0b4480c889d215e22d46128b311eb9145e3dc896522b6167c2868f4b0e3614941e185168a4b2db47be80128a2f0ec45e8838f0f7235d40d18195079a19a44c785b9244234844b386eb114e2b6c53e86f9253d03ae3dc80db086202cc4b2915b0b3e14347a68f4b19a235d438d832b065a1b3c36680811ca21e4c47281a30786263c15e86690b721bac6c040b39e9a3cc471c87b91e9633446ba8afb1d6e1ee48ad85710f52255c4aa8c11183a2efc63e8989005a263c76e8c35184637542a9854d076200dc05980eb02fa03a428b832b10a60d04425881117a2033c2924f4d9e9a112c22380f31992474a7a6c0f31a162db44f391d29e971c6c1a28473841e42340a08ddd07ae06440098b6d0556346481584730f253d0e3dc8f430f5233440798c2b066e2f427a1c955177e1f7c1d88ac1237e0b943f14f3d8c3e186c009473fa3561cfa79dc7911c5a1e02799c7b913123ccc1778635005a00d238ecad90e3a2b8a799c7b91e5327ac4c445ad8f7216b2793cb950e360fb401a87fd21421da48798be70f1e0f342708fc098631ee41a48b8b18613c7e3778d749e370d1478d494d8ac2157407a90dd129900fe2298455007d3c6e07b8f0198aa0f5c22980da9d6f3adc5664efb9dda2b6c3948b369ddb1c9438e8d3a9dbb15242fc912f1d6f1c74568464d8c06193271ccab70e3a2aca6abcaa70e3a2a8a69eca950e3a2a42668c33319a2295c19d833522b629bc00f8df513c6047c69e4cd1866635d419d833522b62f4400f8df513c630c408fc0e10b36355c08f88091fd530c66ef898897a32f445334a239a061fd20c5c5030f1d006e3d48ac68033006c0c580188037483c0c5801a9393190c32284af19a1261e663832888c7162458443519862272205ecc8d0b46159c6c88a8506a23ec453a80bd0d7e284453985a10b1e29ec53b913f1c7229f43438c95130e1ff44b6896712e2288c5438d991902244461a8c010bf20ee42314e3994f636445428fb114ea10344e58d9912da261e6c88a85017a0d441f692208b271a3c71c40bd817a3b744898a74817b3b7453a835114f216e42c98d91150a29e476e8a7506a202f452d85b90ce61a1c3478a7d13d62a0438e8d8f16363adc4b68597123614fc20186aa8b271e9406d898700ca164c1fc8dcd81be15124c3c98707f2166c29f45939dde164c6e685ae9dd706ec0f84edd8a363b7431a8d9124192ebe2ff8bae9dbb) (q (ReplayFast.packedGroup 6 0x1ac601680ef14e20c5c2dc874d0d6e07ac44d91a721062bd448486b115e5242601686b508062ddc4b68d9927a644ca3a6c02d06661a1c2648ecf15e5132601680ef24010c5e0728a5906722bca077c33309923fb418b81ef03da226c3a6890900b20c2426286b50d0e03ba18bd1131b2e0c5a264c16918f6079c0f7806b099213145e886b498f705a41998c7b061e1e8c5914c7b80b21adc4c7c68b0d1a034a484c3330e9a40f402c907522261ada3a6c33305ba0c42358c02d05de4802008c4c5080616e401685d30bb22b5c55689090f461a1c358801115e615dc4c78a710e9a2af490089f2931f3d4418783150666031464d87a88e9b174c01685d912121a1c0088af315ae2ab42bb84030b720bbc3a68537178a255c90087a88e9b242444d874d044a17640628c7a9213226c01685d9155a174c56b89091a36039452c8a7115e60ce42bb87a912ae2f14177802d15ae2bcc2ec8aad0aee226c3a682250b72100c29785371342031463d8909131e45aa63dc7a30d16328c994858d018616a42af498f805a176455685b908062b5c57985770a6e031429789a111361d341128d790f461a2c63d4429805a18d46468a7115ea258c5f087bd0e36263c21488cf8d1a32ca214c7f9005a202c214868b027a233c6c4927688532fe44948c6d195610a2646c02d15ea1fe45798aad0aee258c65c4c7f9c36351a63dc13d18634ca40614c099dde17dc2d74c059ad21af25fbd0330ca3194481d8bd18d16034a5e6c53d1a612ef616b886296b31e8c1678b58942f05ac0b38bbd093a030a495d22f243a0caa32cc5070846120a24fcdc70ad2100c32193cd1f6512363448f370e6e4f8435a865908461064047892b093d039650b8b95091a03941a48c0897730bb43d2448d891a45aa50bccdb01c907960f2806a81cb3ec45ca8d9115ea38fc3be83ed14e20e3c50b80e515362e546cc87b522661a1c2018ec1196d1e66070879881cb03947d88aac81cb2e5428d80e496ef32d45384b578ea2279a5a9c0d50a81127e389871709d2127a598c36d07862bde1e08012940f023c0458632933f1a1c5fc49158f461a4c34880850cd5244e3b0871291cb1a6c72586dd17322ba2467c8cf195216c42da84e70025233e09d8b5289eb0e5427a8fce917b0cd415f83b90eb22452425c68d0d1603542a147998f3207bc5fb85430622107c171479986261e6418b4843819e00149fc4817856639dc3c946d39d861ae435a81bb0f061b4a3f7c2ed1a511e663d18af705c51dee3bd853d99fe0e8c29e477b8ef62fac07183a50a8a1acc20f8eae8ef71e643bd86b50f571a345bb47998a8a1dee21392c28a7b17b467f8beb03de14f418a87a30eaa0b8a29eccff03de17b45f5853d0d7642f45bb471d9e56163407a8bcd0ab91b6e68186268d9f0b9c64f4661857246c2314cf731445189e6ca87f28b0f1ee401e915b010e30c201ec7b9007a18a222bc5171eda13c400943cd8696380a01ec087007a423a14ec3bb1c1900f622b803d12aa2efc5a0895d124e255c41f80871ae6205c1e686dd15b628a489e872500be37c46b383bb0b0e20c477d8fbf10fe135414e8c128b0f161c69e83cd102e115c36e8adb0e4a27c4514803d12aa2efc5a0895717c237c495d8eb7174e355c2c88660807b021c84783450c4e161c69e8d570d9e15dc75b850d0ace011c2b68e390e36021c3ec803d18f6189c6ab86cf0ada03dc71c46cf8c4e355c2c38d3d010e1ea48478333066e2f443668eb707a239fc71c46cd808e13fc286859f10ea120c1fb80d323a6046a313c5871a7a021c84786cd0f520ccc19b8bd10b32189a366c567010e115c36e908f0f4e161c69e86cd15fa0ab61a288b0807b159c3c787990902370c27682ad00791b362b380870cc2423a34cc5b90cd119862c38d3d0a1a011c241841708420d1433080df01aa01ac10382cb1c4119862c38d3d10ea011c28687d9010e388c0d2806b204a084c27687808c4f349c02380e1210244e47f585e12431161e04387b908be161c39f915a8c4b0eec6c145ad86823f822c0c5811919161e3dc8f2908be021c6de452581aa046a28bc6250c4d125e286879888af021c38e43d3900236dc68187ee81670e4c3ef8d211302053c45e40878f7202cc0958d75010e125a1e6c7270e462b6a144c4eb09ca16ba043c12b0b5a021c1e680b308be0fb414483d30d223dcc0098457017a145c01a445785120f34059845f010e04ac1e986911af10f4e22b8d0d0db23c9c10b80bd06e30dc4009428982561ee41e682891a1a1b444f387a31e4e02f44c4808f07da2f443dc85ad131e021c71c87f9027a244c7db8ccd1d6e16e41d88cb5192e30d2144c3ed0256021c3dc85ad0166117c22884eb09ca0a244048035017a26242db9243027904ae2d680871c720f34059845f0e3630dc3f187a30d22374422b812b068e13e2043c3d3010e114c06d85251cae00fc1984525810e114c06d83d301fe0cc4366852507da161c5e88eb71e6635e405e45258f72456c043845301b60f4c07f8331041e1dea24bc6ef22b50f4e04387b908aa125c009818d032a0f4a24bc08708a6036c1e6871b0f72022c10b83cb0556125c01f87910a4a0cb463f880a8a4b115401f85250f2219842af4497810e1ee41e5898f0782085c1d8845301b602cc2fa855b065a0ccc24b8eb7172e) (ReplayFast.packedGroup 6 0xc046128fdb0e9a0d72067c1150232167c4f140ad983a0b441c28305004a00f444b8be11aa21f0425a8153019e1a6c0568171103e3f6c42f88a90df6220a1aecbe11aa2225c16888a9076e1bec94f417185a22f840d78011112e3e9c0b883b715e505c660e8cca815b30741688385060a2f843e081531aa200f444b8523015a05c41378fa706ba05e47534171815a148c0a984b5004a3a22067cc1d05a20e141828be10f82054c01281710a4602b40678be1070a1f046a884b5035e00f444b82d11092213c42c881f1f9209bc7d38ae1068f0d741df812682e30b444548be11aa2161c37a8c1d070a0c143e08153096a009467681af002200f444b82ef068e2b744f88ae11fb609bc7d38e6317320d7456c80a90d0219fc40c881d10be221c0b8434797c20e143e081531aa212d4012803d112e0b447e48fc7103e20e442f884f110e210c1258be116e60e143e08d51112e0b4429180c91152049c0bc834682e30ef41df8a0f02e10d1e94f8c5b068e283a135c26b253d06be0168011158e1eb45f083850f82354425a8289100200f444b8c1d05a20cdc66588a917560c0461284f51f7a06bc33988351fb62d7c34186fb06ae0d741d880a9102a27d43b486288f5b2f841c287c11aa212d41448635005a004401e8c1d05a22b1c19b8ccb17560c0461282770e9b148c7c543f393fa26fc5894289805a00445638337005a0a245f08abf1c2226ac1c287c11aa212d401e8c1d172209dc4188859107221c40e68011158e2b0438d8897260e3be476d81da851300b40088c1d17c22b1c6a886a51995004600887ad17c235442c3889705121c6c1c287c10b720fca214c27721ae10a21f9cbdd0ffa42b464987630fe20ec40ca929f047a1c5480d84e720622dd2008c01109922b2a144c01109922b2c0088be10f722f743a64011899200b407287b3188a00b407289eb07e600443b08b7f0512436c7778b550b4612742ab47b38992004460e838505a220bc6ef47ad8f6600b426487ad10461ee42cd85a11c7d1ece5f08cb509921eb45658bdd0f72166c2d347ad983a2f841c287b905a21eb43d983331aa21f045c883010e3616e40e680c50d6e1a1c2a08ddf1012169a441c35706ba05e477f474d8b4e32d2264c89717c22c6c1db871b253e08f4264869b0b0e1d343d78a2b17c20b4465a85b9183a0e14417c59b0f6615041998e068e9b2f8428d90230e9a377c3d7c68f12251d3660e80431e462afa264cbe1196a225c1db8c5b02922c6c25a871b05a23e9c01e8c1d070a13245d58b91060220e40e6893d0e561bd42c38ef90e9a146c2918ddf1cea2b0a3a6cbe116360b4444b83b71f4e32d425a803d18b6052460e84c9175620e45c8929f10e206b40ed821b00ae23fc317cbe1196a225c1db8c5b02922c6c25a82230c6a1722264cbe116361c6c65a8333066a13243178b8b148d18be5f08cb516361c6c26483330f723c8c63b93d717162a8c2d3874d1bbd13261998be10f72146c81184c91e46169c5668ddf15f618bc3a6cb0720aa3a641fb8ea089930cd45ca8a4c868f01dc093403d93ae0d1c50c803d146a30745f08b1b0e3613246a58a0889930edc038806f00da013c04b804b009a0e144bb833514522e440e68c671df22cdc67e8a3e807b2f8401e871b1aa100f6510804f009601bc038804d00da132469d8be1070a35443e0803d0b72306c038806f00da013c025804d0b261b7451f44c9868e2864038806f00da013c025804d183a2f841c282d106a628846a887c10e3616e43a68545066e10945c88a15039a132435b474d818a0c140e686b70d7a1a2491644c98d0e1b8c51f434797c232d42de8a25068e2e5451a4347944216f451283470a2226f450e4347868e0b441c28be11aa21c6c51085bd144a30745e288a90992032418281cd0d4228a44de8a1d0d7a15b46fe44c985a222a45f08d5100de01b40258897099221744418127141e475a264c2d11152013460e886f199610a63508f38868f2f844eb8d5100de01b40258897183a0e141688339076e0c0494f8c5b0192148c09388a910be221450740ef805a27a2060c2dd064a20bc75d4011805a039400887f7013b3ec46ef40118b7200b40778011013a03948248c450cb600b40608a8701ca0d1c57a842914e22ddc5c6896d039a4f4c5c58d990efa3b948994429868e18847688dde81833ec43fc409d885202748d381eb0e8a1af4201802d0b9e2ab457980ef0b7227cc4de8abc813b10a4008802d15e603bc2dc8ad7013a132484180c103d61a1c35e8ae9084a1ac63718a9a899300b457a8aad1e4a255c5f08b770f8207b41bb91fc885300b4077801115ea2bcc52c84c915ae0274358895717c216e43e083770e9a1ebc17284291c3e4a0c86d83c318fd1ebe57a8bf1150d1d3601684c915e6296404e86e50dde2c02358c7a91e4a15ec3728b0115590276008802d15ae2bcc57a80ef0b72312c35885db12da027455644c9805a173c52c801115ea16e4264802d14e22ab45799311197113260168af30f5e3cd2008c011113642f42ef85d3005a13243a681ef03d609fc14587a30d1645ac09e837292131b9452c482587ee279a3d7c687234e1754412474d913600446b746b18e361ef2060d0830bb60302264c01117d61af2077c02d01de29c418b83330d6213245798c4b189a1a1c3d78783186d)))) (q (q (ReplayFast.packedGroup 6 0x28d462285a1009628d400f8a09188a159c04b8a1d13ae0bf451c87d9144a07e4036890d076213247a28a10812f007c504804b146a3114025858f146901b604b809b00da30a461a42fd8096364451a41f7803e28240258d4b146907c6226871c823f15fc21289de813320041e98db70ede1b6a037c7ab0a890136098806a80970134506804b01321ea44b0882b0c7a0de4508811f1472179c0374099803e282404c8a1d0ae6285402383450ada2864037804d03e228b41079119195a08dc14281f70d2605047eb41f1803e282404c8a1d0ae62854023856d1432159c03786dd18e228a204cc06f137a2882037c01f1412289403785670af615c450a82ad143901be0268a0d0096007c5048099012e1ea4037896100da20ac50e863d07ca0de41d88a1100e30b9483f406f80960bf2026c01f14120cfc02681f1144a012c0378099012e026c4af8961122220ac32483e507621dcc0368a1c80df013402587a880db17e44eb404f867e3b42026c2dd003e28240268a1d0ae215b45128145143101362b3801f14120cfc3678a250af60132025c01f14120ccc19c8a250096159c2b8857b143a01364588a148097275c19b8a0d06722894038806f00da013c04b804b013601341ae8a1d0bf219244858bbf06d20d1c51f4369803e282486883b10fc10d1e19c8a25012e026c1ae8a1d0bf219244858bbf066e2834199801f14123a3436e834686bb0cdc50683390666007c504807100de01b4027804b009a0c941078a3f0dc639fc50a4347945235645184339866607c419b8a0c83e3007c50482dd028a07c41a3833914522e0c5e880f0868f007c3668a0883e3007c504807100de01b4027804b009a4df469d833903e2466a19cc6e9142907c60f481df0b3e011c98a811b00d6474c2838415090505160708d5b03d242fa04ac67f01b5007e036806f009a01c4025804f003e28fc04a86e51469025604a84d0823f0e3c31e4095803e086c04a8a0d028a0ccc6fa89e3023e06fe6ef8a20828b0254506801f0436051431e92c906ee0dfc1d88a1105be33dc64c81bb0432023c1578b30828b0254506806d00de0134038804b009e007c51f88bb12221b9c50a896518a228943dc80970136159c0fc85970c9600b42d3409580da01bc02680710096013c00f8a3f012a1b8469d4095871e0cd431e88b517c21ee4036806f009a01c4025804f003e28fc65a80950dce285204ac5b912ca3eac6ef85a6803f01c4037806d009e012c0268095166e0d1c167801f067228340a28a351b2228e41c784290c7a0da445b81cd1c1d051619c8a0d003e0d740a285231df228e438d838f077d051619c8a0d003e0d1c16781cd028a28e41c78c1f0c79051619c821b068e06fc0f8828b06ba1e8c76186b3028a2da440380351af228421aec04d00e2013c037804b00da0d7233fc4170a7d0ce616e8346803f0d1c19a8a0d067228d4199801e86730ce416e8a0c868f0134038804f00de012c0368d291a760d1c04a804d009e01b40378071009634a459b8d9114723bb46c88a3907da10a450646458b32440a317cbe1163518a65908b6d185d148e0268071009e01bc025806d1a5e0d72268cd91147110a61c78335077f37cc31e436980e201bc036804f00961c6c77c8eec86bb1bac69d41f98ace289451e91f30bf2163c50e4095812a28d40fc8a290d5e1bbc50a84190b2507e61a3809587da07e404a8c6514510256506835d14722d340fd8095071e2fbc45c83350c7902560eb8099012a0cd411341f98d1e086c4ad836903f20a3448943bd8e5e1eba1b4c21b12b61abc35987ae86bb0d74514868f0e6e1ad41b48d1b1a0a34a21b4c21b06ba28a434787371e6e256c489435d9b220d1e3758a34862f105c2a1426ba3a6030a0e7c68906d106be3478ffe835b1344322417995ae15dc556417195c202b44728af282a7242457440e584ae0dca056c0ad1e46039205ace61093d02b60728c450b36168c05a80ad12da364457a8e3f196902b654d80e5015a1ed205aca7115960fb46ef40ada0921df403bc687160e4154759878307ee387201ecc4b0e8a4812008c01105de06bc05a8af300ee00d431a8c1d070a0b4418b8301015a29640e78ef1138a2814013803d17c235443e084b502a6207c7ed88fd02f21724341886080ef05c410d80ad004e00f444b8be1070a0b446a887c104ee12d440f842910be22a41358077000a06b4982424b8806151a0b8c1af016a00445798c1d17c20e1417787c12402309205ac0b504962f841c287c1183a0bbc9bb8e63044605c41ae40b584962f841c287c1183a086c05a8337184902d65f08d51070a1f0425a80ad04ee009c01e889705a2207c214885f016909ae0568897253e06b403b424b97c200446a883850f8212d40568277004e00f444b82d113fa0edc94f8c5b035a052441c881f106224f447e824b11523b8c03b821b0c5d092e13b86a10df61caa0bcc0ad004e2f846a883850f8212d413b803d106206bc16882ef115200d47718ec4816b22a403b8005035a0d1c1ab4077815a2f846a88277070a1f0425a803d004e20e4443883510de207c42f889705a2076c671824b016a049c03b817904d50d7661282d1007a02b40138be1070a1f046a884b5085222a413b8635183a1d341804171815a2f846a88277070a1f0425a8027007a307416889c50672) (q (ReplayFast.packedGroup 6 0x47c19ccbeb0671279634591d301f916b616e85ac93c3107c17642058d220812413c5f5104e2b1a4a2cc6d247e2514287493d884e24f24eeca8b0dce2ad218fc0db063e030a4ecc065089e0a1459146d38d0e1b4a4ebc4311d3d01261e580488463081c11849d5861a1aea4e8c6e51489272643e8b6d138b3dcc0094991a5de29c24acc5990a8d250697e8db891bf0b9446f801288cf07b419f8466927b1d0c35e48ff82aa1eb247ac8f50326200c24e86951dde420c12b91b7051e264247ac193003a04ec477c08b05ca237e1e18ccc8393161c3de41938276064c94e82ed1fa207240c88b6705770354061419383920bb40ca819324fe237c77741c985da023415d819502760dd45a581c90f4923965788ce315b9237e09d836f1fa2125491e8a1700d522ee31487e083d3036c0f181e90682474c82140fb81f6030a45cc7250e4618f2458c9d32261226e0ce819b174618f2271c4e3162922165618cbd1519220e36d863c87e71ae431e401f803e0fca438c01f1fb500de01b801f1ff1218601b801f1391216600f80371949136e00f803709b51bf600f80370df91d2600f80370e9100be01b801f005d210e00f88ee801f007c01b800e9083007c01b8f5c830f007c01b8186897b00dc00f84bc849f007c01b824e888300dc00f8440907b00dc00f8ff28d0b00dc00f8684827f00dc00f813e86cf007c1b34405803e101241cc03719e120de01b801f10c120d601b8e80906700dc88b4831806e007c9694647806e007c323481b803e00dc40d4031806e007c018482f803e00dc95d4823803e00dc675481f803e00dc78e481d806e007c80a4123803e00dc091440f803e103a40cc0371fd11b5601b801f0da9205600f8b2e9023007c7df480f806e3d22406c0371dc51ed600f8ef28f63007c01b87b087df00dc00f83ee8f67007c01b8e928f5b007c7c547ab806e007c593477d806e2072005c03700151d3601b88188e3b00dc40846fb806e205236dc037101d1b5e01b801f16211b3e01b801f10811ae600f803710791ace01b801f106d01f601b801f00f91a8600f881e8d03007c41c4057803e015a33fc01f1069192600f8b348c7b007c4184629806e3a0a2cbc0371019163e00f80371065160627786328a4731843de42db806e0b6a268d15911bd13263748a9889271d8c6848319144510a62f08fe486bb2a0c53b8c2314e90d1e348869301f50c5e6b0806a83e7034c994811883834ca42af40ef9da6293203ac1c101a61a2c0f9407397d64ab201dc2e30b32038418b403987621f7a01bc0ef00e627f401b89e5068e274401c89f51e623cfa01bc07313fa0d1c4e8833b007627b42b88ee9006d00ee03989fd068e27441ae8075085200ec4ee442980e61bbc4fe435d8dd627c21a3c03913ea01d403989fd068e41543a883451e363b444f289d5085227b42ca835d0ae6440c4ee435d807227d41a390550ea201d41a28ed113aa01cc4fe83370d0e1ea41ae8954885301cc4fe8959170d0d765df8d6706b90d1e03989fd13e20d1c37489dc868f00e44fa820f02820d1c225844708520d1449591d30d26331a214c03913ea050490b4347807227d410786d71a161b643488347068a31521a3c03913ea03b45b640c78c2a2db203ac34700ea27444f0803913ea255463e8f1b018d0d1e03a89d113c201cc4fe803913ea0d1c4ee85790f520ccc37489f10d0e0cdc07889d4868f00e44fa807513a2278403989fd1e622794808803913ea01cc4fe833713aa0ab61078c2b0426423490e407593c201cc4fe803913ea1bbc37589dd13e201d415689551e4a40444f6862913c90ab603989fd0dd627c437789dd13c200e44fa8c7d03e2031e03989fd13ca15b44a0409d96da430a03ac073067627f201dc0c713d100de01b803b0aa617e4077407380e62bec4ee40739f6201cc4f8807513da1bb479189d080eb278403989f1081a02744f280371b2228044e5834711c501ce15689d513c202744f2807500e632546c887fd101228045028b2b13d90d1e63e88d101dd0ab601c862113e9027601c808913e900e601c89fd068e02744f2842905590b9e1a282e6855b02744f2858d0dca0ab44e84429937a27a220ac6b90d7a1e8c346868b1896035c18a43d38d1635ea1dfc33f0d9d0da62bf8c3886bb35e44ec4039807227c436f86e113ba4f5c4e84039807203be0778a0480730da41ae8d910fb202744f2803900762e5c01a80bd077e304c4fc872f0d5e319c4ad86890e2e0fe471243bf813a27945cb89ed13aa28044918be1196a16f42c089e086d31afc76689e886bb02749e989e4813b02744f4400d83da003435e43399ece07ac67f409d813a27f419c89ed0ae200b4502803b006e17e42a9889312be1b744f8803911ea249c60989f90e5e1a2437289d117f22e1c4ea43478dc6277219cc09d13fa00b45028549007200dc01d834713c215b428889411a2e1b9436e88f513a227c44938c1313f21cbc3448bf906710d1e04e89fd0dc6277406386dd13e10ce619b89d4813b1afc04e42fd85ba05120fccc8905562f9a0fbc133018506fe16e820f21a20cfc6158cc71cfa0c42096d17d151615e454e409b9aca299204bc25f04ae04dc096849300d501b66c88ac680971714736401f803e012c51a81f7037d007e00f8a09009628d4036834d141901b600f8a090096) (ReplayFast.packedGroup 6 0x342c5f193290ac107064c7911280e70d3c5728acf11ce3c944aa8bbf1586255c5f0851b1c7617d489a807315ce47b45f840738e8201cc3db858d0d1a1a2c0e04073970601cc27e897502bf4ca42b24073a78e16bc2db87cb02be01cc6b6434f869e305a473c8e7154a0ccc0208ae50676294447ac2dd0ca319449be48e7809e0d3c528833b15c918fe4bd8981182220ac3d4863f07c1234e10388c98426004a42cc0dd131e2c8a3ebc70916a11e564af891112aa2efc74546718a1a201c2cf86710332069459487950fae0af45c7482d83d63d9a414c425109639aa00bc5c1002d202637d88d882733bd409c466b8d261a44069866a8ffb01a4469411d834603cc08e4041972a47d402046279b6e2d6c28b86268ff323242094621a172145a020c06d0a36377c3fc83ed017a010401a4343824e216c36b407780ee259403b93d723ea2bd47d8862107da29bc111834280ef01b454c8fb100ee2b7c73d80419bbe2e6402047878f0e067a310cfb10c411e9e40e863c89a7134c35c92c08f0f1acc4344743832a020203bcb9500ed1b4e09880c280ef47d464a8fb10c420fb403b803506851a663fc806c8c43377c0364525a6fa410a27ec68b07f21ad2170c2e1176d11de3a19036879b220436b401982ba006211bc0c90196220a108c03508ed04060c987a7020215c42b38aff15f20f343d38af904222bfc20b856713be064c0808571189608da1e6c237055710944258c3e8423064c3d381010ae22bfc57c856704221bac61c8acc84231e9c0c981010ae22be457f80df01aa08443758c211599084610d868d0d26423a0c9c193020215c42b38aff0f4e2be452682ab008e08442a380df00d60d96284848284730d148e9832c84231e9c57c819315fe108403580df020215c42b38a4d055615020c9c1010ae2293455f806905561e9c57f804715f2159c10881931cb238c20c9c56715fe1e9c57c82ab00d208441b282391812127416587350a82035497392e903260ea2108cf61079a30242508d3307fa08421e6c047105239646f085ae86cb159c57f87a715f20aac7b08047079a4034416841701aa0d946f08c091cb216ba1b2c06506ca1a5c12a8dd90f9e4d5448987871fa90f360808571157d0aae1a282aa858b1b7456742ab8f4e2bfc023856715f20aac7f582c5018a16e41e682cb04750f363d38239139e04042b88af9039a0a3414583cd232631ac55f43cd866e0e3c62142c58f4e04042b88af921062afa155c0df02ca388a11cc1010ae21e9c57c8aff0ace08e452681a7808e0d2c0d3904a84731e9c57c8567160a04042b887a715fe2be421282378dd62b32118c0470696069e5d883cc82031e9c57c8aff0ace069c84b84252206150c80488e70f461a3408681012085069e55787a715fe011c1a28af90ace333c1188207034e004c0798b0a840f011c1a282ab00d620a420b8237040e474c2924237846e0a1411c42ab884213f42414231841608e416282ab2106025419441a78f4e159c57c8ccf034e159c57f87a7068a011c0168abd15f2333c4d388f501e629dc08d83cd04620edc06289cf25ea2aec19b86848b47396430685f703120472118c047068a1764416900d264a108420b8b2900d6035411887d48b430d1471145698bea397c7388a9e869b14442b6901112aa2efc63e8c011ba60d347a7847b088210140588e32869b40444aa8bbf1ba6255c5f08ba712c220ac288856d18023a7431a85f5069a06640cf866910ce16e45b08648869b2e9c1a480310c7a1f7c26d83e486930e446878968821340444aa8bbf1ba6255c5f08ba70a2215b46008c111972093c58d83b910b102d605a8965158e14342cf8345008e21d41098b0b034a068c00984ed08964094561806b0cb2041e36e8ac0816b2a7c4b28ac701ce03dc55789830ada02d4525834510ea1b342188a63066e345a05ac965158e2a7c557856d1306039c286859f06761ea47898d1712ae17d42188bc508f2120420181070d3214ba057ca4b00da399456340899d0a01b60578ac100da292c57d8e4c80db1e9c0368d4b01123c8c2d340898112352c54f4089a09227d45648f23157e1ff40848ac3069a298c65a896d12e23664640891101122a342d18f31016902264fa8ac902122b0c1a68a63196a25b46cc8f23157e02bc5608575081a022488d4109815e2b049eb8d8c816b02d455740af992a02bc3fe80ac815f32544fa8ac90b42202455f80af0c42298c36984031f62022454f8109155d02be7d88c8b192a1f644fa8ac90b42202455f80af155e30d44bc8be112f632047308a9f0b4e260c2b48cb5110a336c53140af876236ac1a48fb105ca31dc54f832b155e039c46888f1015e2796346868713c91bf64ad8e3c8b4327e45318bc30ace07b46a58a9f27ae2a344fa8ac90fb226ac9e986210b422abc4c18ac3157e398421b8cbd190a320c6338e4319020ee456287250df927e66a58a9f13ea2b243ec8c4527a6159c2d08aaf13062afc2d38e61196a259c5df8c0108f62caa4fac7a700d927c6397871109ba1e3a045c08f011617da4f6c169074a0c4243bc6cf10ee0802076c1a301da045a3adc6870eb61ada4f5cc2d1b162e743b58b1e9193015c46449e981b64ca482148e7884a11fc24184df11ce40221a7c59b069e1e6246ac8d50c7917b606d8330867317b419c49e79e0a))) (q (q (ReplayFast.packedGroup 6 0x292c3f18ac28147300c14a408789de184c24c8087149601b456387510bea1f744bd86eb0dca30445608ac3018e0a52043c06d158e021c3a885f50c6a26ac0518a790fba36ac4bd8979130230445f0882b03962b2407880b306fe2fc473983df0e361b2c25a82bd0f5a407c24b8a8c8397028c53c804901eb26b453140a380da2b1c3ec84ef0ea217d417285e7159203c43ee897b18221ea42b380f501462b0c6e187810dba1b8c2c08ac1151a43dc0e5850d0ab64ca40bdc41908f1028e10780a316d903d607a817b158503d60368ac70dba2b043b385e90529021e3f48acb0ca6195c3a885f50c6a01b456389ab0fba25ec4bc8c1117c220fc4038ac901e203d456086dd257a1ba45618b6d0ec2021c30a8ac503921efc5578b7d094e0d3447f40f580da2b1c4038ac901e2193c14a85e90eda2b0c37186e5151a292c78280f5153d184e15c8c7889332b2c3b88d02891f14343c74097853e184a026c25d04ae025c009848f09320132309c7010e061a0c25384d511aa1222302c06d158e1bbc37286eb151a2b0c3228ac08ae31c9c3244517820e2b0a237c06d0dde2b1a22bc06d158e0cec17e8a4a87b71b8c56143ad8dd22a32078c06d158e03c419d8a4a81e30f6c1d68ac103da0ccc07843ad87b60ccc3dc806d158e1a6c37486dd151a2b0c16e816908e64344615820f1fbe0644193908d1cfa004c1888f1912620eb21f3c6dd1585069e2cc81a687b701b4563833714c50a8e2cc88d283830a8c43b40f1838203c214ac06d158e2abc14a8a4b06761ea48088573153e1b94546864515850a560368ac7155e0f6c3d49011052a15cc54f874513f90f6e0368ac7066e298c1a1c1ed10b24df214ac06d158e2abc3d490110ace04042b98a9f151a17847b041f9925231b20bdc4ef041e1ddc674833082df2afc0368ac70af62a340368ac71d0e0402024c37905a20d4c0368ac7066e01245658dab0296359c71d8c0d028e0f841ef8b3309b60a6c42486b3120a05bc4ab8457183a225c30283010f621f1c0ce8f8282df01b4563804915960d4c6d5814b1ace0de419b8e3b181a051c1ef829b07c22ccc3d4851702de00dc37586e50dde40445608ac3151a191454f414786f20b4445b88b5113a225c18083570f8e0a840bd80a9028e0d0a0b7c06d158e012456583531b56052c6068e3b1ace0de419b8b330a2e05bc45a83df09b60a6c432888b058601440cf416f86f20b4444b83570f8e0a8409f414b86f20b4419b897b12f2260444e88971056332c18083570f8e0f8481683df0442052c14a816f111d01261a9806d158e0cdc02485f507b62afc40086131a062abc22b87a90ae62a34237850d059207e476d8a4a80930f9c0cc835300da2b1c19b8941159200444ab87a90ace145c55f88010cde14142868049151a1fd437187691585145e31d83da87cf0de41a9806d158e0cdc2b889411592004445a83e7057a11bc5578517153e3c9455f88011c25145e55783530a2e2afc1ed85f51ce115c64ab801112822b2228bc8010afa184c5ed8d850ab911be0368ac7066e115c5c387a9157e159c2b98801151a143433287970ee2340c770801288af29e44ab8011159211bc2fa894108ad138644582c288af01b4563833714f20b441bc8957183a0c044b0882b12aa2efc44b8acb1b56180c1ef83e10f8e052c40c80a917410f6e53c806d158e115c55783db170d115e0368ac714f20de419b846f0f523c942b3857b153e2a342708899177e38ec56584570ee2401c56186dd10522b02270c2d100da2b1c18080c518722b0436e8f31158511be53c83db92ae25540088bbf159238ec565804394f21fec0368ac70f4225046da8517157e2abc1ed8be70fe22b0c3b1876f1a222b1430681890cfa262c53182d1066e0de45c38f0912ae15c454f8c1d086e0c0454680c50b3211bc61c804287b71fec4a080490fda13845008a6305ba429c1a083db0f1d28064a0804909c21fb41d8806d158e1fec6da8abf0f42145c5578a79066e0de45c3896110560f7c15e879692832dac5b180488ae3255c60e806d158e332c0e6833705a20de4180896110563b1c31a82891592255463e8897155e28042b88f710a9a154c4c189410fe20ec40248357099a0914202494180da2b1c3b48ac30dc61b745468ac112823d9a500c63500da2b1c3fd8ac9170e0a244ab47f9878a0b943b78d110c1a063c3fc49fd85562a324fccce311932b140b4c06d158e1bac36e8a4b17322b0a08bcd1702fe03a207ac5890f7201b4563851b0f5215e454680471e622b0c36e8ac10a1a21d432c84491192162430a80f5034619a408b81690be1016e2b685c5066e27cc3d484b300b527d63d4895518023a741f949e1955632e4554496596da4432193c327198d244e3b08792846b011c11a91250412004c06a80ec91cf0b8c6b5481793c22d6238acf590a8214fc06a80df084e1a3488f43c985ba2d0a155c59905550f1e2138bcc86c30f241e380130ede1cc45b184e70e2a0d843e847f9a1fe33141984001800e00043fc47b78f7a1f045d38279096621c22c2c9ab153e1714324417387be05cc1f342998b0a1ae44b0882b12aa2efc4ab8be1096a1c944d585c70d4221a40208ac712021eec7ca802f0c0e3c4c99183e105320f9a2c2ca9f0b8e26ac45c434f8b0a0d3a2b0c687077a1d8440b434f889a) (ReplayFast.packedGroup 6 0x8ce3ea837717a505d60ba8ac91596094c119427b8d161d5212cc8090911094e37a8019009229e41e287fb16d6189c3fc87f0846705d4564804914f22b2c56287630ff60d843f8418185aa1bea0bac12b159601b45638019157e006c561834d158205d45c380a3155e159c2bd8829151905d6565801b15860d34560812b00da2b1c4ab8be116361c6c37189fc82571ee40368ac700322afc54f85a704d9042608485fd0dad04264ab895517c22efc2c787dc820f006455f806d158e15ec0808f05151903d6238932881771c941c38968816b11546eb40a380da2b1c07887a8812f2b1440e87dc80870a9404b401b803618840368ac70032040402180b514c62b241c780a314f20b9407887a912ae2f8469489f9158102d60518a79078a0b940368ac70032006c310810100862b2407887a912aa31f455785f5016a2a7c7a780e7046502d60518a79078a434404340a380da2b1c00c801b0c4204040218ac901e21ea44ab8be106a60a24531891701461fac1a88d2b1311028e00c8043159201b4563801b0c42040407887a912ae0a2453182dd17c2022c86880b48087010c3fd8be68087006c2fa83c50085006e0368ac70146083c525833b1aee028c1078a4b00322afc0368ac70176255c792801a8177006456480a3042e083c13d8a7917c20a2453182dd016b00645648bf1122e169c38d8b43131219143b48a371df23a7c0f78e9704a5028e13d8a790ed235dc8868ac9158203c41bf80a312ae2f846718917158a1c6c05d8a1309ca0ba2051c01900da2b1c37587a9013305bc525402182fa06047a7401980da2b1c051851b003204ac0788259158202d456588010132124c53c8ac506fe0c6455782950ada255c4b0896917c220ac3928ba717e2161444680211a460f841d887f50ed23b6a010c12b00da028c12c8ac106320a544ab8be1174e146c05a8acb013229e45638bf11002124c56280f106fe2abc2b689690e4a1614433895518fa16ac31a932300423d3c0ba8298816b02d412c8ac1025603c4051806d158e041c561834f151a407c377895714962f8458b8b0721ca03d205ac0b5158a0964560812b00da2b1c05189ab155e0a544ab895517c22efc70b8dd3005e0e44234410784b22b0409580f100da028c31a8ac713561b8c3728a8d1496041c18c8aaf052a042407a846714c50c6600c8e40820f00644b68c111c82041a05ac25915820c64561806d0146146c56383ad0dc602d454643ad80da096456083191586395456340f592c220ac4aa8bbf0256028c5d380f10a3629e46d5837f01e90c6639786890ec22e6474f85610a1618aa12cc12b01e201b456380a3135609643d4895712aa2f845df83ad06322b2c95e8e171ba600bc464431980da2b1c09580f104b21ea44ab8be10d3600644008099063229e41e5c587122d0c6618c87f2875b01b45638aaf069a2b0c1a783ac869b01b436e8ac684b301b40518ac70ada15e45578a8d069e0f9a0fac56d140626e429984b1081218f437d82d51cd103d61f087bf07be1f0436585851031028e54f81f5069a2b2c0518a6300920f2a051ca9f03ea0d3456580a3151a00640368ac704b22b0407a87a9052a159c3718bdb0aba00fc56140f5953e07d41a68acb0796255c5f08a9f03ea0d3456589ad1592200400c863513560dfc5f889a501e907d60368ac7066e07d21edc6871af10d3654f8259158201b4563834d1496013c531804914f2179c56480a3151a00644d58e71068a0a54608881f076238dc1ed434d80da2b1c0518ed884b3028c546806d0dd22b1a095c34d159103d64ab896101ea2f8441586cb0f7d03d64ab8cd517c249643d640a3953e164428680a3158210942418605008e292a051c06d158e0f9c54f85910a1a2fd406d8ce7153e021e3028a4a8037181454f401980da2b1c2fa80870146006412c8a07003603d40958ac308de2b043758a4b10ea33ec758446f81e201b45638aaf0c8a2a7c4eb8c22825701b456386e50255041e0368ac7052a041a095c12b14c603d45258457867e1b32095c0f5003603c40368ac704b22b2c00c8aaf0bea18d44d58109153e164436e8ac1052a42144aa8ac5177e37c207ac06d158e2a341ed801b00da2b1c0788019155e2a342b987a912ae2f8407a8a631636021c2378a4b1732415409540f580da2b1c54680a3018e43443778a4a818f2a3403683db158d006e0368ac71592006c19b80f48037115c5648259159617d400d8955177e38ec0634457959201b456382591596006455780870bea15b42b98a9f151a179c7b58a791c7601244c08a631056115c338401b80da006a1e5c09914f1096640086191a06185c00c8aaf0146021c2fa806d158e36d43e68493159229e4078837f0092298c8648a4b0c0a2a7c4c1856d2022308c4b4895508621c6c2c38c7d1d3e123c44241f588ae298a0bdc68f1af102ce3c886570f250066051801914f201243b98a62803317a405182e5003201b456390f70662292c10b8eda803318442f480a3010e01b4563855b0ab2006405981f504b22b0456193290dc62a34286817a80330b94598801906e90d364d68a630092031e2f38a788147028c1e580c68397067c60740c781460ad404781950c66031c53c8049064a298a063c3c1014706541d880870bea340c2f48db1159613ac0518ac1016701b456386eb0dba)) (q (ReplayFast.packedGroup 6 0x6f60de8b2486330f341244309852201d2174c9dd14910a962ed8014852300b400a42759fb20052129c2ed0e1a2ee2118c13d002905d67d8869882df05ac1d7416985ca27bc5b39328826f2b3c9188aa4825704c41b9410983360eec1f04099817a2a0a03ac0ad15e501b63d486e902023cc454d40638e2e1c4c2748b3080930cdc031402b85960a4200cc6490b15005600a8ac5009205a4560401580ea298c0158ac900da2b1c00a8019157e26ac078801900ea298c0158ac90256181404c40f1871e0cdc65c87a912d2170c2e0895518221c945df881f0c920a741dc8108809301246138a78815f1d4404bc72f0d1230fc044c7111d5a1e3a043c6971a5900ae0368ac700562b0c36e8019002a01d4531808912aa2efc0158ac3009229e43ec8ac1010e398404b87df07620b940368ac720fe395204bc015158200ac561804914f21d4c6138ac4810f00ac561807514c602244aa8bbf009229e400a87e10fba37c41d88751158a0b9462e87310d121c4c7fa804d06de37ec1d0402b809229e401583db158100ae00a87d9003203c47308aaf015e0ee40368ac7157e01d4531808912aa2efc14e8957183a2f1419b89ab00563c4c2d58e171f8e1ae436781f510aa0324074402b802a01b45638019157e01d4531808912aa2efc3ec80f11cc21f740248a79015e0b941d88087053a257c48887b9153e35e45a186930d222b1404b875711ba23e43748a8d026e128c375802b1496483c758413789f6190c6f385cc81e302bc0248a7905ca0ec40368ac720fe292c6948e64818f0b946bc8b430d261a445a5932921960cc2057c019157e005403a8a63011225545df804914f230d43f08aaf0bea028e07b82e51b26159422990e51d760cc46ed8111063e04dc72b408780322afc0368ac70af62a342bb8a9f02021814043408980da2b1c19b8019157e3c945c387a9153e2abc2bd8605151a021e5258f3113ce145a03ac087149618140368ac700ea2b241a0804914f202240db84a30d36021c525833b002a006455f89ab153e169c2bb83d101263c943ca8aaf12ae25544af89610ee62f845df891110560ec45d38d4911e600bc43840758682012453c8089036e01a404382df00320e743a582530622313c03a8476811302bc043c341009229e416f82ef002a01b45638019157e05bc04381ed1582028c56480f10f52255c4aa8be1177e022428d81a70ad21f841d88ddd018d022656480190111028e04381ed1582012453c839d00da08c45634087803205bc1a0804914f2021c4b68c1101462b241ce91fc810f012453c82df1ab6021c18740898b4e02243e04087809229e400c8377073a2b242d387c0809301b4563804914c6021c564817506660cec5258275054a0b748ce8bf700da2b1c56086dd0dd22f54561847315190a960368ac70092298c0e1806703da2b0436e86e915862a34594847284eb01b4563804914c60b7450f8ac104631b740df8ac283870b747a88d250ffd05d60438ac900da2b1c00c8abf0092298c0ba85770af62a7c54681a72096292c29e8e6482eb05d40368ac700322afc0248a63010e2b2400a83b706a61f644d58231153e1ea44ab895512be25843ca8bc5112e2efc488882b1ace38ec3a88e6103860b741a0832504ea067414a806700d2128c505826907be0ddc1bd83110c7a263c40e906d158909a61db881907ba216c32482691f510a561a082dd1ea234943bc427587c20f94325837706f60df426d83110c7a0314255853683872b0400a87d9003201b456387a912aa2efc71d8e610bea0edc6b3804914c6021c56482dd01ee0c9413a834103862b0c144c215130a2f9406941c386821f6400c8e61064a03dc3a886bf00be030407e8ac50386329a13ac0f700da2b1c61583e6846301b45638019157e005428d87a912aa2efc2b48e3a82eb16e40368ac700322afc0248a63002a0edc0ba87e112f6304479287a9153e4444080417580da2b1c00c8abf020e0dec2dc804914c60edc3ec89ab1cc217fc2fe86370c721ea44aa8961177e20ac6b383e505361b5c3da9111153d041e1db863f1fe238ea043c015076e01b45638019157e03c400dc37f1fde1f8431f8da2802b005400d8ac102ea021c5314015820e005456480f100da2b1c0ba8a6300322afc54f85a71e4a255c5f08bf1123a29e2083c0151592006c560817514c600643d186871586041c4ab8be1010e169c3e08377131e01b45638a63062a07b472a4087809e021a083c0f100da2b1c00c8abf1e4a028c54f85670af6041c3728a8d0462292a00ac17514c6006c56082751ea20a5400a874b05120a62037c53d084e01ba14cc68d0d0e263c8e983410a490a560ba8d7b14c500567a8874b00290a263d182e30612353a13acd631595094e1ce82df062a03744c78beb0bde1aea010c19b00420f8200dc06d158e2b2c00d83e683e72f1460c852f0a6e1e6c28a80cd109e1a8413a82790d5502260368ac700322afc54f8577135603c46bf8f2507220e4c4ab8bc517c21ef4393867f109a02240d6c52f261214da044ca6301e201b45638019157e3c944ab8be10f7a0224525834b072226ac1c9872700ae238433f884d0c7a257c4888bc50f7215dc201840d08122a340d680470332094c0d48005019a17cc2c681f3088a11fa129cbe10f7a1c9c406869f097a32ea022c96b0089) (ReplayFast.packedGroup 6 0x17bc731804706660ff45328e8714c2168c1e88cf5186a297c3a883b108c61a5412d801487fb05647318213008e0ccc08e850d10ea0ff47d0902509d6366c00a402d82b200b47318213008e0ccc27189910bea364c04d811d0a1a21d47d08483088613949c8928322ca10b2271c5ef2632398c10d897b12f2102c6088be114ca3a1c91081930b7a16e42298f6114bd102e1fe8e6326320ccc4bd8979130236645f0882b0dc62974023859f023a3e8414885010b3e398c0238159056229842f78333240239640a684810806110c272840b1702474c08d80c501aa297c288856d0a65118e06d83331676474c08d80d517f9102e52d921f24420edc48b85b90e3619a40cc8793057a0f8a1fece6326320ccc3718a5d008e167c08e84e31f410ac607b8e4108c617a4105840b0bb60ac415c87a301b60ff438c415982b20052302c2ab14b905d6109880102e9056653585ef2632398c199802d240218143088b79008e21d4286859f1faa120c30584e509da40948d385b30cd20564035842306411846530847f14ca3a341e8897b14be304437184530be22972302c9bd1d0e2de22f9cc370f4613e22f8c2ab084a16644ef8c4a8bdf29bc19b82a0856f13b415b878105720cc226fc56509be246422c45db81ee17661a2832c8b4b1e8c34982170d2216922e6c68b0d1a4ca22d5c0f70815169e9948b388b4b4ca4198404180823dba2cdc04113c1162e02088b08b0b010441345818082274a2b4c04111c9007e020801e86bb01041ae456180823b2a2aec04117e5156e0208b3c8ab301045a240bf808202fa29ec0410c3914de020894a8a4b01048ad451780824b42285c0411e0d13be020926c89d3010457e44bd808245e2253c0411ead12660208f96892f01048a140a180820282249c0411ec511fe02089ce88e301042d2440f808229521c3c04115a50d3602089be863f010457542eb8082202a150c04115e1097e0208a9684bb010455c423f80822be20f9c041160505be0208aa8827b010453640a980822b9202cc04115b90066020829115a62bc455480750b7a0064054856700b22a0c6d185f51b25016600c80a90ace00540208ad315e22aa42de829100ea016493687c112ce2efc6c985f51e7a31cc62e87e104ba04f417683b106e9016616f870900b231cc09e80d31861016638482df00b21f5c6508d89081d02a6020801915a62bc455485bd052201d40f985f5002a02a43a88ca117e6351c09d83b10b6e16c469084950e1e36247d1926c815301041488ad315e22aa400c81f300ea00542ff85fd0bea16f44df823f12da259c4b98d99114e20ac02c8a8317e60edc1bf816f054204845f685b717b216c412f849505c636240d4806b028602a436b82930eba0a6c0098ae507be0ccc07f891e8153216c4078127015214c2150c04115060d641ad879f05b20b5c150852f27b6007c2048adc84bf16dc5ec85b1092a0b8c6c4806b01ae4ca40fb416f80822bc4541837f052201d41db80150bea00d48bc81210b6e2f641738b9926523a1c9424059870e01645a8834d063e36240b78bd905da0dba02cc697010e391412f82eb128e04d41b9805921610c7e5a8834d1b1205bc5ec82ed063d0e1e16f87d70e1236241a685b7092a4b3481e831e869b04d41c3813c863f2fb46548bd9069a004a11fc04115a60a4403a80150bea00645788aa90b7a26fc65a8bf10f8229b404c839105be1f5c384823f1b122b74976882f05260c7c009840f9a8e04ec401834c83e7010455485bd052201d437a8da3013207cc14e87dd0fc211ec62e875107620b94207807d08de1b5c44389430ebe11c402a84a3049a11fc1bb92b9002911fe02085bd137e1f044b6896712e23664488896b20fe1dcc2978a5514da06e440744718082368c04c82e50fc20ec423d829d088a26fc31e83910f8225c4488864320fe35f4269440f8082357c6a48ae5121a1a3c5f08cb50f7a1f04536871b06ee013460541f380822aa42de8445137e1bd44bc897f17c2244465a87bd0f82190c1c884af10e21a8c0f9401980822b4c5788aa90b7a0a4403a89bf0dea2be455c88b10a2211146d18099002a11a41c8801900ce128c24a863d167e2b94641846f12f625e42078d9917c21edc4e5446f853a11ec35c44698a2216f43e08d4312da259c0cd8d9919022efc60085310a9e3dc4233c47b0809006602085bd137e49b41c892cd07621f844d4897b12fe366448889cb12d6190c23084cf0031114e3d486dd066e299a222c393033a350a1f6c545209610aa1f3ce8724a50f9609c86d087bb03a421d874d10ad0f36023859f1fa90f161a280470b450eb60208af115d6355456e404d8e26013438843878d2a4b8c586434d832a06442db92dd01850c7e79e8bed10261a5409e42a384ba0f0483d4175808e0d14016850d0b3e340c08e866f0cce120c0b284c5054617c205ec4310d8611f43f28403084625ec1d08d990faa16e46e340ad841e0504343898680f3296c5428cb9013101b603a86dd00da2ba203bc079024d01061488175017a0c7c5ca8035015a364403b804102ea02f418f834d1a96297c00883b712f238ec61a85f51ed10dee0089004863f0fb418f43618bb200521a8c7a30cd5090e1218836869b2e540208aa1069a413c0208aa10b3605d405e8da500690d365ca80411a962a8218fcecd0029))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c33b87210b02187c38f84f101520f3c091463b8dc2103a091c13d069a0c7c1c3807500820d4c90a80351d460edc1bc8eb512f625e44bf85150a26226c285889712223a1c1ab825f048a091c2ba8bc70df6048a1e7c35300ea3a9428883cf04b913c631d807500820b4409e82d706a60b6416783871ace25ec4bf8c81122213c42fa858b0f4a18cc6c987730aca163462f88f689e301d41db80a906a618fc1e7c773056a0f3c6e486df09e2097a31fc51b070e0d3412e823f13523e4421d88828c67039c07b86328c770b4409e8639859e18de19487a48c67234412e462b912a0d7a30fc69b0a4a05bc18f858100ea1c6c1b087d506ee186404c83b70c3a02a402f8979112e187c2a285410972005409084bd1ea21084313c37104bd187e30d85850c3e14fa310c6df04bd187e1b8859904bd18761b087d50d36027c30d85850a7e059c04c80e1021e04446d68cad0069186e2d791c7002916167738d3322ba16c204fc07506c21f541bb85450a8212e42d78015031e057404f8361002a04842c28099076e1f844bc9105112e0ca425e44b99dce12e40e391db0b624b0c727815d1b5918661b087d50d360e84660825f06e212342a28541038e106c2d780150aae04ec1188b6d1a1912366bc844b8d261a4406a43f38d2638621ebc2e5070e0c7c12e8e8d015235e434986910462333404585b086e31b7c05440c79af2031c34985a50d2217c41b84351833a066c1f9433f827a0ccc19a85f3081d0cb62dc87cb16b90ca6349869105ba0d048e983d703210a362468c4b055508d6040896483231a1c1a840ad85ba07741968329211a08dc0c886870d2239f400987c506220f0423980ad0e8e454a0eec693042a261a056c33f173202b42398f1900d61d3c1d281be81db21d422580470a1a2fd41658235051a07743c980d501da2db230bc20d1bad02d610780b4856b0c9415a87728c2b182472045e9834a175433442078b3e081c2e7936a87cf16541f345b58bd23902001c2d3000511162e1844489571d94255431d80d22f5a026c087009908de18e823685fb0bf40d341a18682068214cc68b053101960328da8802b16d400a45af8b5e00522d8c5b10029184e8f28014826704cc00a45d78bae00522efc5df002904be09780148b5316a400a4135826a005209dc13b0029124624880148bbb177400a46118c3e0052307c60f0029182e30580148c13182400a45d58baa00522e9c5d3002917462e880148b9f173c00a449b893600522f8c61b0029127624e8014892b125400a40038006210a0c3c01d0eb500a601481868987023c261456f89d23c52255c68913e1081e2cc820687cf201c2b7432787ce08fa191c4ab118908de1918326804b009411b423981b608e22f2c0db1ccd03061a080c08bb7167c23c4027804e21022dbc029107905362cf814c8b6701a489445a3805220d2280d385063d13fe74a825c83870d040e1429985c60a62279c69121c1138e1728b3083171dac0c544ad8d0e245224fc33f09fd12362cc85e488d71a3485444638bd63ee20e7c73b039d116e22f873e881712b404c43fda63202a216dd0790541096e91a80a883ef471404c41bda40201d20c9d02f05410636725807482cb0fdc235411d98c60d32082c0470b3e0474082412b96da17ca082c20f008e0412016c3370059034683f87430bb503362d98014805b398c199816514c20344066812b14ba011c016810582820f5c68c8104825705940958a6082cb398c19980f71d0e297478086e3263104e679e80148257398c06686e314d21ba45338b6d20a90346731820f26322de4731820f005903360669319066e2de419b802c819b152419b80f31cc60ccc10783d7065e1e8c0a0818d032a29743748a67160e04e405ec5b7002900b67318213008e4c64199802d019a02f408e850d10ea201c7d084ed09d61e3c75f90250cce1cc45c240bd8666398c0169319019a04ac900804714ca3a1c23f8d6514c2168c0b280bd08a6255c4aa895f178a2efc63e89111d1a29ac39880d114be064c8298483011a1d9420b8f0d010e474a0c9c4f30a1226d41d08dfe81a3146c7d9849f002a10c42dc88e919b902f64cb85f101a2297c53585111be203e4752897b01ce02c464080bd1f6505967438a6114ca359423f804714b626441db897b12fe320448886dd14ce17c452f89a91e1610c40738481161613cc6f2412b8426011c32a8e870b462502066cd5d0b1a29842cc8a5f0a22167c532809b0ace265c22f8e63066605945358df101f23a94641897b12fe039c0588d99190230444888fb308a61b747c8843b017a296c16b871d0db6214c42480e9019a10e45d785330b76231205ec74108760b3c109835305b606a405e86b513821adc20c83a1076606f409540bd8e82011c3458e9104720ec41e180810a0602f20b2ce630666064c19080d18e62011c3448f370d5e27040f0841907420ecc8e987d501a2059408a41938e621f642c68a610b32297c288859f14ca026c2b38a5b13220edc4bd89a919023044785845301ce1b0c36086891e6e391c4e0848d03c2116c16783b301a207da016c5ef05224804016859f0b1a1664532815987fa2982016c15904b600b400a415982b20a4490085ef1cc6084c98c821b12f6102c6088a651d0e064c2298a610e5e0aac1fec3d114bd096e0ac82912402) (q (ReplayFast.packedGroup 6 0xee43d543238f720bac1c385bd00ea016418f813d064602a41a0877306a22542191c99f0d0e24a443e8c6d03e23af20c3c2eb00ea01642ae8751008230bc343878f10fa3af2048c30907a6024409e80090542162c02c871b030e25ec71d809905df0a6414a8477189d061e150858b04ba1e7c1c3871b1902153c05882ef189e061c2dc838d13690bbe05880e7070e097420382a10b16146c02c8099076e38ec1a08299052a0e344c08f9110560a8402c834d00ae253c4e0827304f211c44f18c7507c5061e640854d099e366462785b90a5e11947b2832281230024150858b04ba1e7c1678059070e1c6c17782d101320e2c46e8939012201d4203872d08de061c4bd89811b323204415854d099e13ec23084650a66190417a8d0e830f097414e8c350fba11ec1d887510082134c82a8ef908be061c37e446f85aa0b4404c809100ea0e342c5825d070e190c5d785b90faa0e8423783d7990225ec61a83b107ad11be16a82d30f3e0d342a6854f01d2214c38e8f470876097c05484231d310e3612e879f121e242c6408bbf180219341c64407895e12d425989b518ae371a1c5c2d10132162c12e83871f6a0b5416982a10f3e002418f834d0db6101c1c5827308de01d4048c7fb12821fe4048446f88ce22cc23783bb03360f8a237c85101d2207467288d088cf2efc600846e880f09741c3834d052201d402b84af096a101c62b89b480af015c49f872c87a7162c12e8387063e0d3422288b907a60e3c234830887a704f42de831f05220d0403a835119ea1d5c237438d8f3e09742c584670a9d0e062ee87d486a31e7c3ce897b12f236645f0859d0a621f0417c813c84ff09740048059070e0c7c1a6871b1c220aac45c825f092e3d1c36d41779a560f4c4f44077890a16ba014c2310d161e92004c0090f3e01dc04c861f063e160403a869b0a4a1c8438f8677070e0d3438d838104fe0b4c16a812912f625e44c08d99113a3204492883f105600a417c82f50196009408483df07c21a84340863d103a215c44380e917122344383825d090e0fc40bb835101520a5c60940298a360e1c01485bf0b6e14cc11f857504be0494743837d8c7602a2014c69b0a3614c429a823f0a7a1aa40148e8702af0cd4207412985de0d3402f87df053a30341af851301521d641a8863d10b61ed41be80cb071a04a40ab88b484ff04f4278827e8a271f7c3ac843e89e30d0409e427f80ee026434d85250e36313c18f871f0e42160430f8009070209fc03a44558bba01aa21fc29d181a1b5a13fc2cf13da0e7418785b90a361774035827f191e16a421f8b5d11c62efc02f8637015110fe2b38d93047d0e06167809900ea1a6c18f83b1070204f4627839d0682411c1878d370bba070a1c0c3b10a361e7c1678387069a0b4c16a8381047e41fc20783cf0dc202a21c0c3bb07720e041a886b90d661b5c31e885f0f6a4e1c065838d1b3204a441d43818eae17f43ee897b12f2366441f93870d0218f444386db0492121c5b84009870202a431d861f0012144412e838107d302a41c1ce870c4100262c08075070202a403b831f0e4219dc435897b00be01d41c3831f0152010475285fd0bfe17e433b88a9124621ac49983b90dae1b3c44088cd070609240d8800918261b7c21f43838dae22bc33b8b7119a600241f88c130dc221da1c0c61f0a360c7c2c080750e421c7c33b8387069a0f3c12e858b047e1444435890f12f6374c7c887a70fb90df609e834d0fbe30341af87510eb20d4431e833f25650d7e14e881d0fbd0a26376840e82ef028c09c83c10eda16947b941258c7e0e1a03bc69b0c3e0c7c2c080750a4a1c8438f8677070e0d3427880770bea162c2ff85fd02ee04f414483b7024a22741af837d0dae091443586770a2a144c1c080570d42236c42f8cd3024e18ac49b43818a26145433b838307020d5c0e888ad001624d446d8cd286fb22743da86490caa0e040e8880e86bf227433b875910d63c3c28a837c824b04f418f834d115624cc092835706be0e0c3d34125827a0d4c28d8387063e0d3412282470dae203c3da864901960e0c25e8121024a16c405e801f0bba0fa4250938308aa156419f8fc2851304f41c380750bfa17fc18f867700820a221afc35f0e0e048424280bc86fb0d3436b801f0c9207441c042899ace0edc1bc897b12f221ac78788970a2a0a241ab417780ea0e1c2fe85ff09e20c7c33b834d076e048c054804100be25ec4bc886b1e1e225c41f851502ee0a261228247003d05de1ab8cd306fa2352091c2dd0c6d01de18f871f0e421a6c2c0861f09e20d4c33b812300ee04f40bb82890c9f4344615820f18be03fc3308cc909e64ca2144c35305ba0d043b982b5064a03dc6e4828882ef01d412e8511076e21ac4bd87e080ef146c03a87210e3e19dc1c3834d0cae01dc3ab87590c9e097411f851110d622244558bcb11264e1c78586490f661b5c0bb835e8c9f0edc603864a80ef195c03a87210e3e19dc1a683b70cca1454289864f0fce07444bd8979113a225c41f838106be015c35088db10be01dc669466580ea19dc723465780ea0edc12386f900ea1c8438f86770c9d0f3e78d840f0dda0f3a325c9770c9519560658d99113a14d435483808c9f0d3472387e70a2220344bd825d0c7a22741c081d70c973c6c207463f8aea0f3e798825e8247) (ReplayFast.packedGroup 6 0x8fc0f8825e80af049c00480590d0e0c7c04880f502ee103c111809900ae098c5dc42b3817a16c425d862284930bb40098cc905660922131c9530c22272202bc16f070e0d3412e858b047e144420382b911c6242c44c938700ae371c13186290c863cbc3ee847b09a6118437b8b9a80af0d342de8a3b00ad0ae65df88630dee1f72111c1770445098e1c3834d04ba162c45d41778e36002402c81270d0e08a435a820f160e0fdc11c41658d0e1db410682c90db21e4c0b286b4824f03d40b787d90122002402c831f0e3602a40208177024e09fc01582eb04c60b243c882b90b55098e1c3816f0fb2010418f80a904fe016401582a1061616f41758f3b0596098c18283771a420c4e1d88070861708a402c4305860a34841d88cd8860b01648bb84ee805719f4142822904de17d409c8df1059225e441f8113060a177c2ee87cb00d607ac128802a860b1f5400a83a1090a13f425b870705da1e4c11e82b906e9044e2d482310faa1a2c08983a084df08a4122813504621a2c27e86b5076613142d742458b6202f42ef85dd09fa12849c1806b09ba066e165844e824f02640048059012203d40bb821b063e02a433e80410fb205bc1c3834d1ace0edc4bd897913023c3c435889710560afc3dc812706ee0de48bb813c824f14541ab8359048a09bc123880d0df6222c49c885d05861cb41f180530336049a15fc2a10b7a15720bbc0a901ea05bc18f8091001201640bb809904fe0b946bc8d070d1617344f48231055e16c42f881390a2e43e2157cd071af21a2c11882e50b9a030c14f830b064638d214fc2e51af2341c0148ca911be04e493d80bd089225d2142c351213909fe12e858b249105de18f809101ea05bc00487d900b200d41a080a905ba19f413f897b1be205dc2c5427f85ba142c0bbcb6502ed09ee373840e84531a346df41db853e0c620a4c68b1aa503d6004831f012203d40ed80a9070e0abc4bf891112f2225c4bd89250542016438d84930292026417282ab04be0d843ea83a1084e3b5c12e84370dce304c20790f103f617620a4c2a106c20edc1508059070e0d3438d87d506ee0d641ab82ab048a09bc12f81490ace125c7ac8ba501b62d9406a4149845212bc27b805702922182114cde711f612d402b41db81ea0a8400480590d0e1c6c35a841f2209054625181511e0503d60048091070e0c7c1a6871b0e4a1c8c13f85b90f76170c33f884d10de146c18f8059070e03d409e8229015219f4157897b12f22274435801101324c2c1828301039a0cd4172827b03b606a406a823104d508a615587d90f720bac3438a371df21ad491f841f050a2514035822901be2e94851427f863e1c8c392800900b2146c0488387069a1c6c07a813d09de32d44b68967113a2efc13f840f055e02a43438a371df20ecc35a81cd03c2050c20f8305014a3e0433f42af892637c213fccb512ce2efc19a89db092607346f88ef9015103d6155825f0fb21ee4175804f01ea103c37380a881eb19144cf8ef9146e03d210cc03100bd06762ef8454825308c400a40918522002402c809102de0b3c0ce81290b0603dc89187a4833b02440b7800900b21c6c155412984ba0e1c048816f00ea124c3cf800900b20c7c12f8129030e02a41ed809905a21dec09e41879d1a2e7c8314129892e09741c3809102de01d4249800900b21e7c18f834d0e360a8417587250e46111431e846712ce04a409e82d105a60b5465a827f013216e41eb4129809e0a641a084750f3103d60f7894481230a4403a871b0012016404885670a3608fc1c3857504be07c402080a9059e0c7c09480f50bea1f744bd8925030e067499485a708923a1c1928331006a145c04c419d8d1637b20c3c23f03f6304c21885a70d16106427e840081eb03d42af41298e36002402c868d1962002402c871b0122146c11f83870aea097c34682cf0d6e07840f38035013203dc19891b50be2158a048c79d059e002402c8387063e0d3438d8091052201d40c382a1025216e425a85bf0faa34a4054804100ae06741d883b720fe026407b8d791f3a0cc43458219055e09261188374833b09bc1bb805f12f2260444b883f10561c1c365848506660054090835b01320d8c75d41298012061c150829100ea02441678059070e0c7c38d819d0252099c1378249057e238c5df805f1a5202a215fc79f0e3614bc2018e990f3e14bc2018531018a0b3c38d80a900be260441586cb06660bd409e8c3d062607b4060424980ea1e7c3ce82cf063e0ec41dc83bb20fe03dc3b98331027a07ec77582d305aa34bc05480410492238c6024249977e24844978d5f18261c1c1f8801e833b1e7c3ce82cf0012016418f84a3095212cc29788e3177e24bc69480a90082017c6b38707076202640a8c23d07420db2094c075070e0924094879f069a1cb402b8939127e23040ce835f114a25ec4bf89811b32244441585311f2205442ff85fd07c20f8c36b82bf067904a603a879f070e0d3416882d50252015c4bd8d99270d092603a8387069a0ec41db83b907761dcc124813c86a31f44191c5dd0741092616a82d30f3e1e74396805712724e1c43f86db103a1ae44718249090e24bc3834187852201d4048879f00120e1c18f834d0e361ee439287230b7a061c1a9832305a60b5465a896d12ce25c46cc8bbf12224e1c14e81291a92))) (q (ReplayFast.packedGroup 6 0x152412f805905ba0ccc188831d0a8215141ce8f51038e131c00a85af0f9e063c3298d110116098404f8370816f01ac67f854102ce1f5203fc57f1ec210941b489e7210a047c23585b900fe39ac1508c4b0d163d9c41680b700d6157c28483650bea08bc6dd87930ea21fa46a28074840b105c10242878f9e1f4c14785af0b622dbc9ba427d893616ba111c25f0dda016210fc7050e021d5c244421d826a086472282308433127434a871083ff1a4c6b841fda3d6004c30785ae80cb126c03281a8804b1a3c3ba802483f71c444a3849500d507be0a4830483d708c415d41e1825e16c20d4c3230157126c30585ae814b2f3c06f8428811b12542d740278ea241b2012c49b0e21001e2b38f5901e9000600486150e36002403f808d03de001c000816f06120974054828d04be10dc2fa8f7705420c7c0208df112f63204373840f009e08a40f5814904fa026406d85530c1608c407385171042030a000c29100ea097438d800900fe02340f78f770542001c2fa831f0d3602a41a680411be225ec4bc8c8117c249445d383670002235c379400184ba02a46f8897b1902494412f850d0d360d34111802508620002012c0991be225ec640925104be25e45f08ba7113a144475287230e4a1a6c1a685db0846000421d81b7027a13bc19a82d3004a0b540138306800337c44bc8be1174e22e4428897b190249442888ea50aaa000405883bb01d1001e046831f0e36002403f81ef1eee02a40f0880100ea01040fd840f014a001c0b740a5851a0ae2003c40f01520ae41508075081e088c04c825d0e461c9434d80a90cfa0d3438d845f0a1a001c218843b087a176c10c84190a1602ac02f897917c22e9c1b381a90df60b5405288cf027902ae04c807505421c941a683b907761ae445c80ab035306a41284007869a02a415087250e46097403a82870a2219f460981ff03fa087410c850b00020eec003821e843b01d41a682a10e4a1c8c1438c1303fa1444300821d1d4a02c410f8000850f249c492897d132a086210fc07507760ee428882a10e4a19f41a680ab1172211435c86db071e26543008c83090e25e465f852707e902ae03a83bb0542171c1c98ba70ab625bc30089350b5e076c94840078a221c8c3928007016202ac10e82190d72366446188b90826171c29a421d932a180462040018e461c9402f897b12f226046cc892517c220ac6098ba7043a087c0fe88b920320f7c42287bb0156000429a422384ba02a433e834d06fe0edc6b3897b12f226044928be110561b9c12f828d02de142c5d382d905ae22e436d843b1826087410f83de83f701d412e82a1069a1c6c111828d02de14440fd80990aba0edc0f585c71cea10ec45c82d905ae1b6a111c25d0542097c21b81eb013207ee114825109fa16ba0f5cd6712f625e44928011182604f40fd8bf926fa08a495741e1811a1c6c004807f03de3ddc150822303c2026418480a90082359c4bc8011027a45dc20786e704be0a640fc41e1815211742d781e10b2a14fc33385051a6507862d881350b5e097c8bd86e70d7a103c0f581e100d6124412842239eee088c04c85af0b62057419882510d1a0a1c03583af17f21ff2143c069050e38b4250433189220fe41aa806a860b08a4128427d8ace2d4a128c2310b61088e7bb8353075202a414c8bf9081e0ae40fccbf90a1a07e20f7c0090a4a01fc38d8f76811b088c29281ef0d0e1c6c00482510c1e1c6c004807f044614940f7868704a2023474c8d330b5d09465b68c371ee6004c2828d390f2507be1118cf90a49023e2fa85ae80ff00242e9800904a2141438d852500fe023c3b5868720aa1e4c4ec82cc80ff00242e7800904a20a4429280a900ea010403f865b0cbe09f412f834d063e0944266829100ea0a843928723015205bc10c8d990b7201042ae8525001218d42e8832303de0a8403a834d027a13bc2ad8d2107720eec40d86b90ad63bf445c427d863e02a4148807500820a8439187250a4a00241288505099a16e431a834d051a05bc2ae821905ca36642e8832303de04f4277855b1a420ec41dd8bfd0b421334047834d0e36103c45e8e7910361ae43c98511117213b40658cdf08f107be2dc81ef07320a7c20a918904ba100c06285110a6906de1a081b680ff0a8403a8505011e16e438d855d05ca0c1412f848f1c5a13b42dc832300fe09f41438e790bb60dcc1d8841904623484346892909dd0c16373840f1bc60c8a10cc96d12f60862128c00904a217d42dc82910ba60c8c1b1807484a309441844293977a20ca128c33106b20d7c1ad82a104ba05bc2dc80090ba20c8c1288cb50f8204f41bb82dd03de3122128c31f05420d8c30086030fb214444b689671b32094404c855d0dee010497f868706090946288834d0e360b9428b8fd10276004c14982510d72138c45c828b207a04f4065835086c70a843ec8da301320b9428b8fd10276004c12882c709c60ddc2ad875123de01021afc0090ba614921adc5d300110d66720800886a33e9429a433d8d0e2722198c5cf00110c8e2e885d500d50c6624084ed1fa90c36282860b0cd90c2e09a8d3f04610c16494813c85731b9c12f422380121c6c40381778ba61f3a093c7d5061a151207ac6a7242639c202bc34120760302004c3090012015c16e813c801300240938d2900b102460b783870aea) (q (ReplayFast.packedGroup 6 0xa542f3816303da26b473185d31eea0ddc0e38309237d071e15c83091566071c53e4309861219dc91c43098dd629246d78f088573299c3758a4082c7083c2e988070f9e058c28687850f1a30dc36c8691186507b64d68807004e29d452f83b7029638ec2fa81ec85570ccc27c8e62852b1824143428b8cee1a742808a8085033e145334255900e174c1fd423b89fe2aca0b1c8070ba61f4c3e78b2902c60c34336860f18b1084609d860f0b6107b62e9828683bf0a54060874b084630f20b3c2e520fe0f042da400da6fa07b48bb8167268e2fac00641c7a02206ee0a589570fc2359c60e88970f6106062838423030106ce19a82b1081d062673488a11339060624a84ca82bb06cc1004127876a359a05cc7b11acd02de82390d11a6e312204fc9cd002501be30780128057139406640278522009c0158741055500ae037802700561a2439b83611c160c2420f8eb280df071c015c09f00ea01bc09e8001063e00ac04c83b7016e02a4020867d1d6a1304090848506c2005205bc02b004e1a1c05b83610b0606ea05bc09f00ea00ac04c83b700de04f41bc83e7070e009c12e8c3512f2225c25e812106c20d442a280df270100ae04f807504be009c3a080b707ce009c04f80a9008202e418f802b04f502e618f867d00020e1c12e8e8d12f220fc1b086e70dfe103c2428149045204a204fc291004e0f9c03787410172027c2128f67024e0ce4108409f804e027c03783e7005a06040ae917e83030d843d485670e29057603783e7013e02e41b080270e821f540c08dcb0f9e25545df815d0bea184409c85f1242a3284287868905061e4a0aec5b10b5e05744ba8d870ac9060601681010f52255c4aa8897177e0a0471d936e82b70b4c0c040b98172009c3a0806f07ce00b41b087d506ee0e8421385450a7e03142b38d01039a24f2097cb7914d102e6013806f0e82027c53486e30c09027e013809f016f009c3a081490fdd027e3a081491a5e28dc343864506c21f5488f828b03be057405b87af0ec216c42ab8a0b0db1009e148802680db0b248204027813e08ec0138ae100de12940de8a71150e0de41f3806d12ae307418080c506c234d2013c09f031215fc03782b9027a08ec04c83b700b20d840dd85410c36126c01385f50fc225ec44e8977081e0254068402786c23b2420b857f0a8206ec23185b10242056c05c8ba9025e3ad434b8255004d062603782b9027a08ec04c8379076e0f9c04f858b006a38ec4bc8897097a04842cc8361037600542d8849b0bee18340c48b0a86231b7453f42b9813e0ae411d8310863b06bc534431186c23b2420b857f0a8206ec7d780d4857301bc1f3802d02021ea44ab823b12aa2efc44b83610502027c15c87e1237e0c4436e920a86232d0c06d8205893a081215cc3610b3206ea140c5f50136480c2d883b725f108ee04f83610b3233042a083a101be0c720e3c36106b5022e118808b1999027e0e3809f06c22e941888ed684672b343748a8e838f027c1b08ba5013e0d842c18ed701be0c741d0841b01aa0fcc07a41118dd22972087c3450be5027e087809f177601d2087c36106aa0f9c24b806f0e621f541bb8dcb065e0e9c6d6828105160ae42a2853f018a043c088823b006a363c04c8a5b005a340204fc36106aa0f9c03781c704be04f402c80990b160de41db8e3b06e225e430e8897165212f406f8121013d071e1f3835506c2125c037802d0f5225545df82330a8a071c1a885af031e17d42fb8d11242a13ac3f184d0846701bc1f3802d06c206ec29d80df16520d7c90a899108963704119435f86c2026c90182d104650d561b0835506b71cc43ea83a106b3125400a821d843a04ec650435586aa01641988b290c310d561f3833116520d542a08545038e0d4484f85af027608c42ab8d111a1a46021aac48d2301082610486d8866304d41a88dcc865f059c0ae8545038e005218ac3c3032d0c460e3861a8573071c82f8716845718241ec85ae83bf059c0ae809f86a21512037c291013e3d442f5911107460e744d6831100dd045656b83b714f501be1a08e09135a027c7a885eb22220ae4070806f074a0e740ef85450e8e12e41a885af0306361c0458dc9022a0cbc11589e286231cf42f584950b5e0054045818f19420982182c3b7051f480c90a4239a36648520efc5eb03760c142a041bb8622150204fc361051e0d8404f83310ef608e43e987d5063a15042a28783082e11b4171831506a204cc0ef81bb0db2423a1a8c0151dce16c2198c36101c60c7659487d48623186c2c2853e813f0d8404f828f8e621f5204fc291135a1dec11c8bbb22221dec3ea87d316521e0c24b8239013e34c414781c704ea1ea44aa8bbf011e485211cc2390cc616b43e5806f06223d4433187cb0573038415c431184be01641e4837080df3d441ce874b084e01bc184c9d50a890c1624a861a84730c244d683610ef6429c11c87832096016412f8371051f03842a288251b6508e607087d90ef6016462792c30572097c30e8370813f0a3c2f5894905ba0ccc70480e10b5a027c0ef85450836474c0618183022a08ac11c409f851e17ac07082b9013e0f1c26842bb8676296215cc42112b10a3e7a885ac813f1dec04f8e0901c216b42cc828b1ea233fc318409f85220b74199809f04ba1e9488784ad01ee03f204fc0e106c2) (ReplayFast.packedGroup 6 0x1402c8163004e003c05480c7070e05bc2ba825f047e3a1c31d40c7800a01d400780a900b20c7c0b1802702de031c3cf827f01a31b841c1840e818f001403a800f008202a402c8561063e058c013800902de02c406385f50be23a9416780d10c75031e6c9858d0c4102c61c3834d04ba162c13f80f91d1a320c058897b12f23664640883f1cde3ecc74786ff087606d412c400f804e00140b78163001e02de092823e801f00140b1802702de003c288825d024603a404c80a30be2145c06340238dda097a007c151000a158418f81630012003c1e78058801f1afc03a8059004e05bc0b1825d016e04f400788f112f219347d987dd08f610c43a887570fc6103c3768440801f09741c38fb5069a2f1460e883f11523f1c17d8e6f05aa102420686d50b6e056c005877d0db61c7446c892d10f21bc410f83350582090400782030a5a008c1c682270c8e300443d40b780ea02dc4bd863910d5054600281630b1617d402c8561024604f4051809925fe226432540b79c761f8404c83b1016d012615a8138800b00145708c87031a00160028d730092058c013878b02a2135c2bb8f2505720ccc19b908f08b646040c186dd13662b6c11d8df11566070c4bd897f0a2203e425187470bba3664640886b1222313c7d980b11f2229f421d82d70b461b6c24585328307058c0138e870386011c55a87470bba142462787d5241648544d4897b0862320423e813707560d44073861b030638020a8c005009225545df815115b637c456c4151804e058c02480050f1625545df80eb242a35cc0a89222837f0a74142415185ca25545df89570fc20ec40df8bbf0fba1d5c6f8829d08f631f455a81370a220a12075cad11be22b3a074cf1b006900160b181f302a203ac0b1804903e605440748adb004e25545df8e3b0fc21f7423d829d14fa0ec43a88757016e031c533802d12aa15dc4af89111f2231f44ab8c1d13662acc2b788d1086210143f180050606293c0e983ee81d305440f9816301d203ae7928123005903a602481f302a225545df8e3b01d201243f087dd07621d440e58139042e16942798e9b0bd903a62bb804902c6255463e8bbf004e03a455b91c927823ecc07384310dd22a543758a53041e03ac75840e982c625545df8e3b18fa1f843ee847b053a0ec43a887570d66215c19c802d0cee03a4375810f149103a64688f09016203a219cd0d1016e45d2142c32f115105460f98049004e2a8c0a8802702c62a8c08083390dd21bac3d48a89148e0ccc142802c8673009c54e8aa312aa2efc71d8c3514ea0ec417286eb148e0be610791e0816f0b941ce80b6852b3cc411f41f38092058c0138acd052a1f744bd8c110dd60be40f9429582c601245668ad10cee1d443ab8759052a058c56680270202286c55883390dd607ce0f98a4d066600b414282328673058c0138aa112ae25544548bbf18fa374c785832f8162101217cc6eb1e36293214acacd0dd608cc526820f221506fe83f908e809306fc02481630477423c7439180837f01240b181bf024617d40518f1b258d072e0518f31100906fe0248163024617d40518f1b1e6200d440241518dd23cc45444049837e17e40b18ab715663c4402486dd226901262fc89a7004e2a745598163020217fc2fe81cb005a026c792895712aa2f1460e883f177e095411d8d670fbe480c1d883b90d9e1ae417281510c7a0124390879f02b6102417d423b805a3c944aa8bbf0ea21f6c375810f1b4d072e01385f9153a2acc0b181cb24060a546b3897b18221ba4792823b25e20ccc14242958bf21d4414a898d21290a561db8f2512aa2efc37486eb25e20ab46d34285841e02b20e5c3291af106fe0b18acd058a06fc0b18f31046506fe0b18ad1159a0b140b18ab1159a19dc0138aa1039606fc01692f31e1106fe0b181cb022a29ec0808acd03ea0a143ef897b18221bac3d481bf149a08cc19987c908e50a160b18ab10c061804080802715421d443ac881d0d9e0a540f9828512ae25845e2882b13390a5619d898d14990a1647c8163156219dc0138aa1135e1ee478482d905ae1bec0df84091ea227cc25185ca83eb429c890819c8397058c55886030c02009c50d8acd0cee2a844d787b903960a140168a6503e63c244ab8955059e0b4c5e28c1d107e2efc3ef83b10772054435986cf0d7223f40ad81f50812032c2e589f2850b058c566839d037d072e0b18ab10c0618040138a1b020219dc55089af0eb220743ed86cf10ca0a140168a6503e63c244ab896105a62f1460e882b03ea267417c81ca850b0e740b181bf8dd606fc526408d8bba023212ad31f270d047608e89a682ef427414285df17d5058e12a817700ea009c0b785e70132058c18f80410ba600044d6813d0c2a0b44054867d076e09742858511115624cc72387c70dfe17d409084850199058e2f381770132174c403829502ee201c2e98f7b00b215844d6813d004e05bc12e81630a22371420742fb98322f1445482fb0d55071e16883791eaa332a0bbc255100e05dc0e3430d983a2d1c45441c7838e2b8464381c7031b1fdc0c641c7900e071c0bbc74102ed0c2655a8287842616d20e3c8070ba60a542f389ad038e009c0f68287057215b42fd42b98f52114c1fe4287900e174c4aa8bbf242a17d414341ed94ea297c6a083b702964aaa0e3c8070ba6)))) (q (q (ReplayFast.packedGroup 6 0xbfa005c1d5154900262f285f6800b00140058c6f00121a2439880db093a4f8479b400b800a058c013800f00ea05bc02c800901320edc005813d05a200840068335081e2e6405487e10cea25ec1c1850a801b002404c837905a201d41db83870dea003405487e10cea25ec4bc8981061a366444e886b112e20ac12a902d05fe14545c94021801e058c00280590bea162c6c9858d04be0dc4006c009001a0262005c00f000a002404c805900ea1cc40b1802705ba0f24054867500920ccc010807300ce128c2ee84950016023400a87a50272361c8c28e9080170edc3f0897f122225ec054816f070e0d3411f825d0a1614444d48c8519060b6416b843b0016238427d8baf0121008616e858b00423d4496187a513ee177c34a806b26e227a2024c00f00b200141e480a90cea01d40048099076e058c1c38731004e01a43f08981105601cc2ee87d506ee042404d804901231f844bd8c81015205bc1c3834d047e097428585111352153c16c82d707b901ce0078075000a0f24004809902c60edc3f0897b19020b74013816f070e1cc47a892c30bbe01ac9b88633068203f418781e9093a4f82034c3c901521cc40108f512586177c03593710c7500862fa808c801f00140b880050012003c1db91bf018e0c42007c00500121bd400780730aee0244010845312ae255460e8897177e1dfc5fd843f1102071c190402181221afc0078073000a0024398802106761b7452781c300d2177424a809b2302084c1308ca1031e0052010c6bf0aee002439887a912aa2efc3bf8e3b1ace30d42fa8751004208642ef85dd00d61b7455989f72652137c356908e8123003c0398577000a00240b18091005a1ea44ab8955183a225c5df80c714d229fc1bc80b91c75031e39887610432164a048c00f00e615dc00280090e62058c01383c914fe0244199833b14a2070c0348495013617d43f0918112f63a1c1098047190204dc6e4849f01ce3a4482d409b8bba1cc401040918f5225545df8e3b0bea44d401085dd13ee070c060407382c62b340b18005001229ec00682c480430234961400f800a00240b18027154629d4713800d97320f2401a40098e62087400485dd06b100264e682e507420dbc1b983c304ae004c035849b0bbe09d2002c00d02c60e1c013816f001215d412f8005012208fc743817703be00d404c4009801a0c7c03a8163004e05bc1c3834d000a1a6c0048099076e031c09e82d106f2003c054803500be09fc4bd897912fe04cc743889d1e1e225c48885f504be0d5c7c88a2f048e090a007c075070e026c12e80351a2a26a2004c00d063e01d40b18027001205bc1c3834d000a1a6c0a8813d07b602a402081770cfa09742c5827f1d1a14444bd8979030e320c6cc8c81107e153437f843b0822056c6e388d90b761222006c00502c6009c0069253047e07c4193805702ee00d4205400d800a058c0068aef001e2a048dc802123921f840da85f5026600d2010ca8112f6052c6088a6b0f52049419d8a52801f0014007809b02ed003e1a98163001a2b440138aa715de26ec0028741156e0f6c2fc8ae305de00b453587a918463ed44ab895512be258421e843b086e30745df8c7d122220ac54a9369004203e436b86cf14a622040ad8a3b049a06e41f7400d800a058c00686730cfa044c007809b1af62ba453f8a69006a482c0a581330bea1f82007c113001a19f4007800502c606345748a7f2416060c0a5807314d106363cd86730e82058c6978e991af60734201802d0f52255c4aa8bc5183a2efc29785b90faa0ddc7e78a7114ca35949774113801a19cc6bc400d800a058c0068113013605dc54381b5005a29c48b581330f5204e44ab82c90416307466583451bd5044e006800f000a058c55e81d315d2044c48481cb024b07d43a0917726fa0e7c3e5818c8227003400781d315d22af40b1800503da00b43d4895518fa04949288a9b01f22422010c4390866008207cc741045203e487f81130bee344428184e70f260054165819c83db2cb448441d3957a00140b1868707b635ec0e5c4a5005a3c22006c00502c6003404d81b5005a1ea44aa8bbf02ee48542fa8133006a4162099c0050e8204cc3d180db0d6a107427e83b30bbe16ba099c0050e82091404d81771f3a1e9434585cd24f6137c0998613056e1e4c1658dad070201aa0bbcf9d05ca35e434585cd046205dc1288139078243e20bbc1770f960a7a0dac0c70009026e694833d01b6184407f8be4801b003c0028163004e026c006802d0f5225545df81830f52255463e8bbf036a03ac23d8df10fba0a7455a81370eae0cbc78441b58bea44d407c82650bf21462006c005001e026c0a8874102c6009c0c1897b18221ea419d800d036a394c14c8bf8836b0ccc6408d9903ea1d04435832d0faa06d44f2906b0bc506d63a0937d073e06362c2861a801b44d437192f1001a4ad484a4183860a08e20a8c0050e820bba04dc163004e34bc3438d7b039a00b43d4895712aa30745df83db01361f7471d835d0ea2275a04dc09b1996480a092c5f5121203e63a0826e801f009c5568163154200140078aa501f200b40f687a912aa2efc8d08df11d1a0ec42fa8a9d1af23e7434585cd1d220abc12840f98dca14e2063c2991af5003e01381631a5e1a1c0e68d7b005a297c3d48957183a332c6bc8a74800b) (q (ReplayFast.packedGroup 6 0xae11f8038803f0a44002802b003e0e1c150813d02de16f465a8967177e006418f805900ea012c05486df0dc23a3412f840f1d0e0972025c0050056007c1c382a102de13bc02c804b04be15d41e78038809705bc05b8f310073001403a83870542162c234825c805700e4551802b1c5500e600f802d000a007c015925300722b7c8968cb914cd00e600f802b24a604443d4895717c2031c81182328057007c016801f00562a8c01c82951c4d00e6002802b1556007c5508aa314be268c3d480fd12ae2554608829117c22efc5568fc925da3844324829d049e0ee4092882f0dae311c552402b800a007c015803915be44b41368acc8073007c01c85770dd60c9c52640398522007c3d4895717c200ac01c80b90dba408c5674039803e1ea44ab8be1005600e458d81250b0d00e635f801f08be3cc40028af50f52255463e8bbf226e469455d847b1c2e1934220402b800a0a445378a6514ce29c4049858707a21b7418e8a60803f007c01c80590152188400280530056159c01c8059003e02a433a816f027a0a841a6850d009613bc19a840f050e05d402388750a16414c03a8483115625b42668e59088613942b48fc9196a2c6c64e80cd063e171438d8121043a00c425e404b8a1a014c01585670072016400f80a90cea04f417982f1066a103c02384830806012c00282a1161e1aaa058c37d00b1014e01c8059003e189c00f802b00720164054867502de014c002813d054213bc05383010216226428e8862814f14a428f886c80a7001401c801f0152016401586e1081e04f416880990a1a159c150804b02ce011c43a834520a6120c18c8e590886409464e84ef0f7e28cc334810312e5012e05486e1081e14342b380010562011c1a29053063240940d4402b8072016400f80a90c420a4400f8039015205bc09e8059009600ac029851102560972029c33302de04f4002867510c6259c15086e1081e014c75486a31635014e062859f008e21d4143811b0862097407380a68057001428680a90cea05bc150879f05a20b4c16a82f305ea0bc404c86e1081e00ac3948bc90806167c143814d20a500ae00280a90dc2103c03a850d0cea0a841a680530e36000439386a3036614cc12e88e31b32320c5df896d006232d43f0859f10ea414c10e85b90bea00aa029c05312da1f0c2e385b71791014e48d8d990d5602c4298404b800a007c01c8059015219d40b7813d0542014c0258729072a076417f889f113222745a7886312da1aac29087c28097014c01c801f00b205bc09e812b000a0a8403a80a90cea0d3412e850b0a22320c43188e3009620c2029c0050072007c05480590dc2103c2868675027a0a84029872903b23f244b6891b0d56100c2cf8df880a700e409e801f01520164370840f050e00141a682a100b205bc029879f00ea02a412e8c8302e1014e169879f00a62dcc2e380cb020a055a0b8c00505aa0b4c3cf840f00ea01640b782a1069a16dc0b885331b3225b441885c5196905c6002825d0f3e01d4286816f05420d34062859f008e21d482983450236120c218844301ce10b42a884a3190220c20b1c3970b8e032c0854105872e171c082853082af30ec411412b8c123c5a084c3970b8e032c7e1410591da3664451896d060e1aa43e140398072007c3c54039803e00e48c040bf826a32bc10e4039803e423c1438005003e00e405f908f0a1a2b7c559856d0b3e0cdc023887520a61ea424184e51cb2110c4ab8c9d085a2f84008809b019a131c10e8a7c817f007c8c0801f017e152484786dd061102fe01c83370b3e143400f80bf211e1b74023887520a62ad424183191cb2110c2b6842d193a1ea4263866912c21e4c1c78103833220ac08140bf800a007c8f140b9800a478a01cc281003f0a440b180b902de097400f856b04be049400280b9027a0164089840f03ae05bc15080010ac202fc27787bf12da246c44e86ab0a5633ca00fc0b900b2007c01c810904bd00e6092801f817205bc12e851100ea04f402c80010ac2007c01c80bf866604140ab401f8172158418f800102de09742888075027a016400f8039817e0bec4bc8223081e0d14107812b0be6335c3a88038803f044c12e840f00ea05c44788979000a075c28882a10c9a22f458d896d12ce246c44e867b18021aac1818409003d05c6002862f054102e614880b9154605c41a78e2a82e305c405c812d15461bac0898a4682e302e452f8337154603f45cc862c81b71ea44aa8c7d177e19344fa40b982e2036c05c4171817204963b0868f0da2111c2c940b98172159c0a8856d025a2acc3758113149102e605c83370249058e2c48151929a00fe01f81378c12157a092c125017204ce2c3914e824b001456f80f90992044e1a2810481f300140c940b994e202e42b6857901f2298205cc125017229840078112824b299c3d486eb0dd20ccc520810514b9044e0028a6f14d6299c4cb895712aa2f845df8c7d1c2e193495e802e82132e6414440fd800a2aac1c78536817302e407cc34f14b9036e5cc84d0818f001426440b98dd2299a058c5c70b6d026e0028adf0b0e2c6a048c6e10dda02a44f5825e811b17e461190110862255436486d080e708fc05840698b22120a033c139004d012624e80bc804f09f42d8813b002500866fb82ec801f297c2888a60800b0a44002400d83a2) (ReplayFast.packedGroup 6 0xa8c004c2e5016a02fc0ab8fd106de01ac0b58027002a127424d8008809b034405440218d1e1d840c580210099063638d80010d1e2e6404140cb8fc21f741d88751186e1f8c0ff8f870b4a032a0c5c7610d1e02220c3c4931c75001600282be830b00142f74019800a00620c1c005075901e6002807882f700142cd4177800a15a20bac00519a105c6002907482d3001471f4167800a15720abc0051041055600291a482a300144b1414d800a0b6a0a1c005226d04de0029228826700142534129800a46ea092c00522a50176002805c8243001471a411b800a270a07fc00515d903f600282ea81f3001415040ed800a29ba066c0051555031e0028ae6816f001456a409b800a2bd2047c0051531021e0028aba80a300141d74045800a2b7a01cc00514ad00de0028a84802f1ca42b840038522001401c800315b2299c56f801f15c2005c01b93951ae62b6c2c3809b12de259c49a8bbf0dfe37c424285cf011d00de0018037002e00e456c801f008a255c84787a9018e46aa025c50d016d011600286f5000600dc55980170c6a2b7c570803915b2299c00f851b17c2004465a8b1b14fa16e438d8045211e1ea48d585670a1a21d402390530632110c0438b52808b2f8465a8b1b096a25545df89951ba62d0436b88bf11821cac02885c8806f00140018adf22a2005c31a8ae100722b645338549006e4e546b98adb0b0e026c4b7896712e624d45df882b0dfe2d046f886250087135440d4037800a007c0018adf22a2005c570803915b2010c45a8979168218942a486350b9e182401b85b1017e46fa021c005003e000c00b8a6715be00440258a7c802f00140018adf22a22b34570803915b2299c4d98043020244bc559845301e232e44b484450636255c00b85c1020e1c6c43882770ea2307453e8307010e086405f82ed018a09aa021cad9211e3a1c8d54017800a2b8456f8ad912aa2efc6af895717c2384441f89b3272a2b6c0e485870fba1f7c00b80330bfe010c69d4003852200140228039003e146c36e8ae714d22ba411d8002816b175c399835880df04e424d80bc800726dc567913502022ad43d4895712aa30445f08c1d177e37549768fc908f618f40378003107101be63e8bbf0c9a49d2022c6dd00de011401c801f016a255c3d491810c2a031e2868567016f414c3058206816b00e4534838f136e18d400f851b17c200446718fc9163632d453f8ae30e361c9c2dc87ad042202fc1ac8143194216c40fd806b0c161e8c57b8fd080df001401c91e2809715f40b48136808b423c01cc291008a2b845d98005008a012c57a8039003e01bc5cc80cd0b0e12648a7404b808a2b845d9801f009601be7258045800a00e400f8045016a2b7c8a8806f159a02dc0668a910af625a465c871b0b0e041c0768a7c816f2b3455980b7170d01be0028adf22a200e400f85cf01fe2a4406387a912d2255c38d8587002201bc53e40c78ace15cc0a88ab2816b00140228039018e03f417581251732007c090811b00db083c07c8b6d016a01b4009412581fa487c5cc858712d23c6c0804121819a04043d4895712aa30740088bbf0222046c34787610042013438d8caf12d20a9413a813506ee1c2a026c2050ec21a3c0c581fb009a021c15285b101b21834061411b820204ca088c10114f62eb40788b99239103f600f80fd012b03fc04a410d87ca09d204ac5cf04222db404a857d045503fe025801e81fb18d400f8039243e012c5cc85870f7e259c4b98bbf10561ba4539921b152a43f46b390e7181a039e3ac813e818f0014022821b0072007c02a80c701ce132207cc2e5027603fc30883c3030a065a073c00515aa033455d8b8712aa0b945df8c3507620be2063c005008a007c02584c880ab00144e18a8523760b441bc814b1ace38ec606814725ee18941f0829b09b6222c161805100aa40b47c78268812b30dc3f181ff0d2235340944045800a00e400f804515be293c8a88095163625a44b689730ace227441584d1018e014c798810080a714345fa817b05da173c07e8052818f29f48df92f70442332a04ac00515be02541758104812b00140738ade808b001400f80390d7e146c04a82eb01f204140638044820b1c6c2c3868f02071d84041c71301061e4415382cc81db1a3c3b089fb03f60a940334095812a0d3c26840958072007c07c80e709a2173c286859117ea0254029812501da03f61a8813b04622db4349836a81db38bc90f87bf12da259c44e8bbf0dd613fc1458a4325fe152c71d40e78e36161c26880d58d1e1d84389850d091e1e4c1418e7680df1d84012821913f6021c037825080a716442868bf500a6151c08681dd01a903364f58d8b089a2e741a386170271032e5a590ce818f3cc426840458dd204043d4895717c21efc3de81551f92257c488895518fa2efc60c86eb13262924526804525da18f446580c70d561e6c33c84d8818f074434e82f7107222a2022c155096223fc33f85f9118e3d9402240b792ae2f845cc809a80d3099c0ec89b90bc23f3c062824b0d55014e286806880971644286804701da120c2109206807300145388a67132e29bc37586e9148229745cc820f211a29ac6ce858702262994025895717c24af41e581c919c64bb452d815506ee18f401c823d09c5012e3d48f3108fd00e64ab8955107e2efc380829d1039))) (q (q (ReplayFast.packedGroup 6 0x289c09c80a280532f8491080890b7a00a2010c003000e1a1c51b86450766012404d8a7117322a6c1c7857b12d21ea438d89571d3200440108a868093000c003821b009203b41ed80548093000c0038a370d0e0ecc152806f02021ea44aa8bbf011a0124198408d82021ea44aa8bbf12ae30745f0808900220442037c003146e1a1c1d982a500dd01fe09d88ef003a0aca038c08d010d01be43e8a2700bb04e40f08012809b16f491d813713460c6c2fc8c350ea2163c74f817d1c0900be11f8f3124a5005634382630fdd002e1de895b18c9001e003802f006a002c07c813d00ea0e1c054816f013216f42778019196a0c7c000804112de0b9433e8c91197e24d41d885f51d1e1bfc11e848506da04842d7400b800e013401780ef000e00bc005805d0029019e05f89cd00de019a02ec577011d00be003802f01f201d41c3816f0b7a13bc00c8001008232440028cbf076201c42c5402f800e00bc026c09b15ae05445388179197100be10d800701fa013402e8acf14ca2a8405b89af071e0c9c3d48cb912d2255c4ae895512c230442e285c717c220fc4938bbf1056093c5a0862500fe37bc56880eb0cfa00cc45c802f102221cc26a8c130e0e06c4100407f816e2a845328cb90f52255463e8957183a2f842e385c50b720e3c4b489af00061a6c37a80bf095621c44e6806709ea09dc0138ab114363c2418185f50a9a0b4c40a405d8006001c026869b064e1ea44ab8955177e31f403f808f018e2d0402e809301fe0c4c02f40938f52255c4aa8bbf18fa2d0402e80fd000602fc255806680bb357c043814302aa01747d987dd0d8a06fa033c2e5139a019c009812107860dba047c7a912be24444aa8bbf12ae2f845e280030d3616f40498be90f2a1f046a4827919de29a45d38b41005e1ae44388849096606b203fc7a912aa2efc4ab8c1d17c2297c06689a3154a05ec58d8e111abe0e3c0788b41053a170435c8871109209dc5da404d843601345678a65154202dc4d7811514f64bcc34280110e92032445a895704e2165c05387a8809b086c19387a912ae2f84044802913fe0152014c0cd002229d2003c003000e03e409e8075070e02a40148035013203f404a825d009a025c3b287670a2e02fc91e8008805302a41c3807501f2022c04c802904ba01a604f804d863e00040348e8c805303f4054807501f201fc026831f0002010433e8b1b12de259c49a8bbf0dfe37c424285f505ca02f46838028809b1cbc3578149084e0132045c0f9002225e40c34007800e054c00380350006416405781010f5225540778bbf02020124047808b136e29a40788ae2809303f402440af800e00d482c8003012b0b946bc8d070d1617340f54049812e1d443ee87df0bea0ec405f804904a5022e3728a531d1a292200ac0c70dca00e2006c4250019001e00180fd000e00545388a6514c20c6c3a880971e81005600381010f52255c60e8be10006022c04d8011071e32d458d8a870b721c6c0f782290292205c118801509ce17dc306819502ae030a045c00702021ea44aa8bbf0436000c045808f184e0152045c00702021ea44aa8bbf12ae2f8407e80030022022c04a409f8e5e31bc0a482ec81170b946138bff076232d458d85b90e3607bc1148149011502568d680af051d023e06381431be203fa003c0fd0006023c003812e811329940768a5b243e041c9104007800603f4047800700a7014c063404d85da1a243978089076608a4650813101b203ea003c00301fa023c00380950f52255c5f0804d150e0b9465c8b1b0b721c6c0f78229029204e499483c121ed013600180fd011e001c04882e518de0034213841f009a0b94114923f26520b2c03580d90da502562b38b0901ea0fdc0064091a43e266c53d81f712d203c438d8a8102923ae2047c4250afe3c1408f8c4b105a3d9c0358365045e36ea029c6e3011d01366258021826a0a941a8400d8b06212c4ef8b48800f0b441c2801112ae1ea42b38101001a001c07b80f50b72396c062810a801b30e47b080c50b72042a001c291001a000c03a8021027a016407c834d003e13bc02680990122103c376825f0b22014a048c003069a03e402c813d09de013404c8095004101a664b8b1a801b008400f800300b202a436f825f0b2201d409e80f9013e13bc0488001063e01040c18b1b16f625b44b38973123622745df882b00d218943ee805f09aa076c169800c812304f403a809f0122026204fc0f9069a0e140264095812a007a048c5cf00db084405f80ab013d01361688011076e22d44bc87e120321f7c3a4862509b60a6c0eb81d909c1008614880fd000603e42778075027a016400f804d00da25e45f0801102ee1efc04c831f0e3602d4010406d803e000c02c807501fa013407c84ef070e04f41a6829d00da162c12e8e3b08f61f7404c8751031a2c6c4b6891b113a3204048831f0ac21d5c3678855021e103c0eb86ab05fe1e7c16a815b07d63e62048c7dd0ea21f841d8868f18ba3dcc004406d80ea0e1c07e81870132034404885f51b16097c376806d081d0246065840f0dda024486f825e81a31afc3478b4d0122028205ac71b000206bc0c5404d81f213bc1c3813d069a146c026897b12f222745f08fc925da38443df86a10d4a213c5da404d81521b84207804d0b1638ec3f087dd01320ec43a880411676) (ReplayFast.packedGroup 6 0x3b452d8029243e00cc1db8a6101da265c52f8e9d0ada40444b4895712aa258466a8bc517c220ac00786cb10e1003e63e8bbf01da02ec530899714be003c74e8e17133219344fa87b30eb21f7a012c00b000e000c01a8025010e00dc0948379029638ec6b38dd305a230340a392f707c2136c43280870c6a00cc0cf80cd029a0622012c035000e002c001921f004a00cc09687a912ae00440178030806728dc2e78595007a150477c8e5d01be0792012c6350a1a19142cf80330e5e009406a891302ca0b2c00983230c1e241a019c031002222d44ab89790f5208b41db92f707c2359c3ac8c0d057a04fc3a88d1d21f900c64cd8a7514ee00c4540402980061a1c00ac589007e2f7a005c0070006002c00a8353005203e409e8075015205bc019825d05ca010c18f8001008219f458d896d12de259c2858935177e0b4c7478dd3132a1f7c0ed823d0762099c1b68375026a0142021c2e50d121cbc05f80652016145c0098fd106460842019c02901f213bc0548075027a00540038635000615243048049063e0004020867d163600cc4b788b512f224d431287df0fba1bfc1dc804280672f8441f87bd0dfe16e403b4029802a002c003800300522ba4556809b138e29c41c78033157a268402d856d202232e44b4895712c216e42e3882b00aa2bbc1b38b5f10aa0b540ad843b022e308a02ac71b0d361bd4344806503fa402c4388495093a004c13386cb0c1e01ac1d88e4904a100ce003812b0d6100a600a800b000e00a44cb8a5f01da29a40198a61001e15b4808895712aa2f145f08bbf18fa26643268b4113ea099c1c8832312d21c940368a6a806700a453480070c121b8c78b8a5c8053002c003800300aa00d401489b7018e2b8c5528ab5071e00c674e856d202225a44ab895518221c945f08e170062093a014c029023603340438155029a03fc8088c830cfa25744aa8f09124e2efc16982d51682374c40a807d0dca304c43c815c805318d434d806700521ea4031856700de04b2014c38f12ae25544b08bc517c22efc415811d16e62c6c65a8b410c4a12d401480330d021a84372889110d2067c6914029845a2adc4388e170051019e31a89a3153a2a9c03387a90dca159c523917d00df1434029c05310ea011c30584ed0cb217a40cd806a80cf0e3c4ab895512c22f845df882b163632d401989951682374c25a807d0f5a22440a786e51a4501560038003002a019405f805480c740441324055939a004c30781a301e60c52029c50d0799012639780bf0d1218242d880bd0b7217442ea8323093a07ec12b82ed0ea2018c1ba8377076234841d98132802b002c003801515d22ab404d807514e22a1c00889570dc62a6c808812b1579005600580070c6a005409e80a902de026407c801112f222d41c282d102c60edc6b3862507c230343ae8786802b002c01a804900a604bc0968014809300d400580070a1a012407680cd010e00dc094901106f206ea024d21f0092265c52f8a6914b6298400783b70ada404466a896912aa25845df882b17f61b2c06d4049a43e18d40018049002222d44ab89790f52159c1db8e3b1ace0f7c2fa8751057a17a486a4049a43e44fc53f899b14ee29d474e856d202201e4641896912aa258460885c7106209cc5df882b069205cc5a08786806b1854003402f8e5e1a249e8400b800e000c146800b01f204f403a80a904be13bc01780350092097418f8001086e1efc4b6896712e622744928bbf1056304c3738625132a0a5c0d58876805f03e4001813d069a026416883b700221d244bc81cd1ace319c020400b800e000c146917f000e000c017800a809b1b943718a448093173c10886890e5e328410c8bb8806b173c01a40218b9e0132005c00700060a3402480550042255c4aa896117c2225c5df882b0016265c0768a5b14c2297490f92210f7e374c1db8573181e12d466a805d84d20f7a005c00b00a501562e78003009b00f41148e5c8093001c2e78003006b15f47f28609006a01242be82250149012662581610f1100d62e78e5c805f173c6838e5c80431ea4174825b0ae6274200ac7a90017255c008936e800f002c07c800700060084277802b01d2005404c402b805605ba010c00b070e01d409e8003000e022c1ed80988017002c05b8a65071e2b5c4d78007000600840178aa10f5232e44ab895512c230442e38011177e20ac40f8a7b0c4a0ee400a8ab11436385c4fa80298d722c641a4402180162b5c07e80070006191454780210dde2932010c003146e02dc34383b300420f6c0464021854a000c322868710fa130c02e400b800e002c017804d000e002c01080030d0e00a40668071006a005401b4029800e002c01787a912ae008407e80030d0e00a400a815912ae2f8458d871b020632e42de923b134603c200ac68700ce0cf4308807e8017008400180070c8a00540058f2d14b1005601a86871af200da005c003000e00840058687002a04046bc80351d56266c0788a80802b000c0038645004200d400a80911d5500860038021005e0124026c09b02a232e453840498042000c0038687009a0334038800700420134076821b00aa000c3438048809b00bc3d4895700061a1c014804902b200bc3d489570052000c5cc802f0f52255463e8bbf12ae2f843438c3705ca2c1c0268b6d1b9e1f0409d8c148093)) (q (ReplayFast.packedGroup 6 0x9a006c64f0005002e002800b001a0aec0088003000a00a416e8333211e279400b86e5207624a4286859f1382290c035831701ba06940b580cf0cd2474c2fa8ded0e3637a2014c33b14a10036001800b000a0ccc22b918111ea000a005c00500160034008c33b00710036002800b0576003484a801100430cec52683d1148d00460088003000a16b47048171024a038416e8333130a00741f6400d8006030415a8773003a317c6e480f71e2e26c2005c0030016031c36e83430089002e005800d005200844b6896719022efc8b991ad005e2b3c55283d1156900be36e86c30add003600182dd000a0ccc74382b50ee603dc173813918be159401783ff001a4602005c003009e002a017c45902bd00160018123000900b607e84bf1289009e0018773064a085404080d3233100960018761004a32bc39a80e3054a15146d9901b07ee282c0304025800600943b0868f0e221c4c10c8d4d05c608240308085041a24ec505402580061d8434789f71f0e239a00fc0030d0e24a200dc01f0005004e1568002800b0a44002401180060d0416e8e090b5a03840f381712086151420f91d2801b40e4001400580060014008834302650016008800d0036004c543837f155a271c5748635000a2bbc33e861513422af4808856d1e12255c4ae895512d20b5c5f0892718fa009445c887312020a4c21d8c231a2e05fc303807b19861b1c3728200800b000c5748c69000a0132009c01b001a004c4db8a7f24162a941bf8615156a404474e856d181e255c4aa8961004e225c5df882b1ba60172009c003001a00bc3718013025a4dbc217802c80271b94017801b001a0044002800f1492291c521924b024d003e22b8002800b000c28686890e5e001435781cf03f21adc20c806b03ce035c0d485e500260a0c007402f8c2a006a016ced517821ea200dc00d00362a1c56b81691f362ab200dc0fd001a004400d802d000604043d4895712aa2f845df8523235a1c6c3a8875323921a246348082805b00440148057000500a61a18002801b000c00f80030022003457486e5009e2962006c00d003729fc905801b159d00360018011009e03f400681010f5225545df91ad0ea21d4c04b91c8801b0044006804c802b1a2400a4017809a2a4a00acd7b0005004600a91730006004400b8ad91566423c8c080290f5240442748aa300760512014d1bf136629f44ab895512c2009c5f08bbf1056462c48b805f0d9612d4438401780221b744db8a7f24162ad41bf908f230200a4552856d2022303c4b4895512c2009c00b8bbf105620641ef402985fa000a013c3b719a900962e383888023000c00883bf211d004600a908f00220c9c3d4895717c2008601086dd225a462a010cacf26c24b82008c0030022007e2e79218802b031c36e80448023423c005d1810013069c001400788a2474a002c5d10e720602001c003000a1afc0c28007027a0cfc19a87510ec21da45b6840f0142000403a8cd7078639cc04c4007800606140028333066e0aac73182910f460504172820f173217cc78d81bd14b62c7476f87511ce6458438d8e990b0d00161488005001609740548075027a03e40048003066a103c008800704be10dc010816f0ad614446418015063e000433e8b1b12da259c64089250a162efc7148c1305a6070402f4015808600ba008c00b027a000c19a840f000a02a4004801f00b20044310400b8016001453480090006398c00a800716f10056005828080231654025400b866e000a004c0050016162c12e8387015201d409e80f9001213bc1bd802b00d20262004c005001602a402c862100b2007c2c5825d070e01d409e80f90006166419a84ef081e084c1e2837b0132002418f89031d190026004897917c232d42dc802680131f8462e83b10011001630a800b027a000c1c3807501f20ccc008816f0b7a00640008041192200141d88d1e802339c435384eb070e01d4249858301ee03e4199861102720cd4786840f008e24c4629853f013216e46d1400f8e5e32843c9400b805a000e1488002800f14342cf80528007001c001800b004a003c0018007001604f4018802904be05b407c8099002225e445a82d100ea1a1c31a8015006609740b7856b0a2204241db90191c7600dc6b3402981f2026400888b500ea143401485b90646059c1db90190ea20af42274031801e03e409e8099002225e445a838505a201d4001800b000e18d401880350b72173c0b7816702c60edc31290191c7600de87384db163100d6007800b16da04f40018687000e005401989c502de097428880f9002223c412f80750ad610d44bc88b50c6a02ac18f8001076e359c87380e721f900c65b68687218500a628680f9002225e445a80750b3e0edc71d90e70bea211a007c0030016001c00780258d0e00cc012860f027600a410880bd0baa367a014c1a30276183c286859f038a19a4176832307863f42012c03316da009401a8013005217541918c4b058e1e4432e879280532db43438013005200c4086868718960aa405940358d0e1414305803113b20c8a018c6870b6216bc09a8d9e804b14342cf81c50d0e23ac01240298d0e182443e8263004a04ec10882b30baa1d8439781fa804b1a1c11a8248801f002c0038003001e026c5388a870022255c01a8abd202200cc556400f8016001c001869b004a) (ReplayFast.packedGroup 5 0xc016800080070014001825f00b2002c144400380520014148800900ea0004089801d000a00a400080330b3e005c001801303ba027404c81a3000e39cc2238b56801300a40028291001205bc1c380190b7a07244b38971177e24440068029000a05bc1c385bd00ea09742c5802b047e0f52006c00500b20f3c0004009800200b4004400b8002002c01740098522006c002800d0012103c02c8011004500360028029013203f41c3800900ea000424981051bd1002600d8001006a0014014800900020264006897917c200941e5400d800a01d404c83b7070e000461a800d04b900061488005000202a4007801504be09ec0138030802b0004010800f800a026401c80150003001405480590c7600140548037007a007c000803b00b201d402086df04be0c7c007800504ba05bc288867500e5007e002801f003100f601b800500b20044313403b8c2a001402c80a90c7600141f48058806f00140588005006e02a40028059001e188201bc005013200e40548059003200dc31d4039800a00a403a8001008239ca01bc00500b200243104029800a03e200fc029003e009c05f80e5005100d66bc80038652000a019c2dd000500b66958002804f0b7c001401f8732000a00bc3410005002e1a58002800b0a440018027000a0b7c0058031002e007c0168033170600d41918e9900da0c2c1a8402d8006002c00282df0062009c00b8687003e00b401ac0030e5e312c1cd813501ba0b8470a403180060d2c3284029864601b2013c00b000a00860018299138206da00ec71b01aa161a009c0130005002e005801d09a1004e1948012803b002c00180050682423c0c88013813a0f0c4c54011800603842cc904b0a860a942eb841700d646240f182310b65002e0058045000a004c05c400b8006002c22b80108027000c1a58e3718560ca411b400b80160046001834b000a0b7c8c08e37041e00a2005c003034e3a1c009878b0bf645cc1e884d6800b0a4400240078042000a002c0030016001419982dd005e0ca400e8011003e40ec01389e3000e24ac11a8237034606840678c4b00d6034c20e8e98800f000c81d82dd0ed6317c74f80070655009e001903b065214342cf809d038a068c010c0f301a60462008c0050666002c017801d00220aec268800306520b74199850d0b3e23ac04e81dd1256068c07981950762046433480d30b72111c3688b7f0ea205d4648401d8006002c6958003004e0014199800b005e004484a82bb05ba008407085ad1c1226140928171003a0854056842b1a6100be00182dd041e3382014c329198d009e00182dd001600141998ebb056a317c6e480f717ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458583 : (runProg 6 (evenMask 217) (s2458583,get4 s2458583 0) p2458583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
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
  intro h32 h45 h52 h58 h59 h61 h64 h76 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458583 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3298 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z919 u27 27),Z3975,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1687 u105 105),Z2399⟩,⟨⟨(R u71 Z302 71),Z3519,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1850 u116 116),(R u57 Z2503 57)⟩,⟨⟨(R u76 Z555 76),Z3750,(R u76 Z555 76),(R u76 Z555 76)⟩,(R Z1292 u58 58),Z2042,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3886,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2252,Z2858⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨(R u52 Z964 52),(R Z3997 u45 45),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1730,Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),Z4115,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1901 u69 69),Z2548⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,(R u91 Z1359 91),Z2122,Z2760⟩,⟨⟨(R u76 Z766 76),Z3916,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1517,(R u76 Z2268 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3385,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1008,Z4032,Z1008,Z1008⟩,Z1769,Z2450⟩,⟨⟨(R u65 Z411 65),Z3623,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u32 Z1174 32),(R Z4133 u45 45),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1946 70),(R u52 Z2597 52)⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 (R u76 Z1404 76) 91),(R (R Z2166 u105 105) u122 122),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z828 65),Z3934,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u91 Z1571 91),Z2343,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3452,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4053,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1800,Z2478⟩,⟨⟨(R u76 Z463 76),Z3696,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u121 Z1251 121),Z4152,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1993 71),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z670 70),Z3864,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,(R (R Z2220 u105 105) u123 123),(R u120 Z2833 120)⟩,⟨⟨Z875,Z3957,Z875,Z875⟩,(R (R u32 Z1610 32) u64 64),Z2366,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3307 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z3981,Z928,Z928⟩,Z1701,Z2409⟩,⟨⟨(R u71 Z310 71),Z3531,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4102,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1874 u5 5) u45 45),(R u121 Z2519 121)⟩,⟨⟨(R u76 Z560 76),Z3757,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1300,(R u120 Z2049 120),Z2733⟩,⟨⟨(R u71 Z721 71),Z3898,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R u76 Z2256 76),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3337,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z4001,Z978,Z978⟩,Z1741,Z2429⟩,⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1915 6),Z2560⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3794,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R (R u91 Z1370 91) u123 123),Z2130,Z2771⟩,⟨⟨Z792,Z3920,Z792,Z792⟩,(R Z1529 u96 96),Z2306,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨(R Z1025 u5 5),Z4038,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1777,(R Z2460 u64 64)⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,⟨(R u120 Z1196 120),(R Z4138 u45 45),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1951 70),Z2632⟩,⟨⟨(R u6 Z642 6),Z3835,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 (R u76 Z1411 76) 91),Z2170,(R u120 Z2794 120)⟩,⟨⟨(R u65 Z837 65),Z3938,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,(R Z2351 u45 45),Z3199⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z4057,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1821,Z2483⟩,⟨⟨(R (R Z495 u12 12) u27 27),Z3712,(R (R Z495 u12 12) u27 27),(R (R Z495 u12 12) u27 27)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4157,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z2000 71),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z677 70),Z3874,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,Z2224,(R u120 Z2837 120)⟩,⟨⟨Z882,(R Z3961 u45 45),Z882,Z882⟩,Z1640,Z2371,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z935 91),Z3987,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1715,Z2413⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4106,Z1105,Z1105⟩,Z1883,(R u121 Z2528 121)⟩,⟨⟨(R u76 Z569 76),Z3762,(R u76 Z569 76),(R u76 Z569 76)⟩,(R Z1318 u122 122),(R u57 Z2067 57),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),Z2260,(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3372,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4005,Z998,Z998⟩,Z1746,Z2433⟩,⟨⟨(R u1 Z382 1),Z3613,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1150 71),Z4124,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1923 6),Z2577⟩,⟨⟨Z612,Z3803,Z612,Z612⟩,(R (R u91 Z1374 91) u123 123),(R Z2140 u58 58),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z804 1),Z3924,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R (R Z2325 u105 105) u125 125),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3422,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z4042,Z1032,Z1032⟩,Z1784,Z2466⟩,⟨⟨(R u76 Z448 76),Z3654,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1223 57),Z4142,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3841,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u76 Z1421 76),(R Z2194 u59 59),Z2806⟩,⟨⟨Z854,Z3945,Z854,Z854⟩,(R u32 Z1588 32),Z2357,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3495,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4062,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1830,Z2487⟩,⟨⟨(R u76 Z504 76),Z3718,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1270,Z4165,Z1270,Z1270⟩,Z2005,(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u7 Z691 7),Z3878,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2229,(R u120 Z2841 120)⟩,⟨⟨Z892,Z3965,Z892,Z892⟩,(R u1 Z1653 1),Z2380,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3323,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z3993,Z947,Z947⟩,Z1722,Z2418⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z4111,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1890,Z2537⟩,⟨⟨(R u76 Z576 76),Z3776,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u91 Z1350 91),(R u57 Z2080 57),(R Z2752 u125 125)⟩,⟨⟨Z739,Z3908,Z739,Z739⟩,Z1512,(R u76 Z2264 76),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3378,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1002 u116 116),Z4011,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1757,Z2439⟩,⟨⟨(R u65 Z399 65),Z3617,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4129,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z619,Z3810,Z619,Z619⟩,Z1390,Z2154,Z2785⟩,⟨⟨Z814,Z3928,Z814,Z814⟩,(R u32 Z1543 32),Z2329,Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3441,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4047,Z1041,Z1041⟩,Z1795,Z2471⟩,⟨⟨Z454,Z3665,Z454,Z454⟩,⟨(R u57 Z1235 57),Z4147,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3860,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),Z2203,Z2821⟩,⟨⟨Z863,Z3951,Z863,Z863⟩,(R u32 Z1595 32),Z2361,Z3211⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3505,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),(R Z4081 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1846 u116 116),(R u57 Z2496 57)⟩,⟨⟨(R u91 Z512 91),Z3742,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1275,Z2022,Z2704⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1482 32),Z2237,Z2846⟩,⟨⟨Z897,Z3969,Z897,Z897⟩,(R u65 Z1673 65),Z2388,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3301 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z924 u27 27),Z3976,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1693,Z2401⟩,⟨⟨(R u71 Z303 71),Z3521,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4087,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1851 u116 116),(R u57 Z2505 57)⟩,⟨⟨(R u76 Z556 76),Z3752,(R u76 Z556 76),(R u76 Z556 76)⟩,(R Z1293 u58 58),(R u120 Z2043 120),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R u76 Z2253 76),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3331,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z966 52),(R Z3998 u45 45),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1731,Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z4116,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,(R u52 Z2553 52)⟩,⟨⟨Z583,Z3786,Z583,Z583⟩,(R u91 Z1360 91),Z2124,Z2761⟩,⟨⟨(R u76 Z772 76),Z3917,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1525,(R u76 Z2269 76),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3386,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,Z4034,Z1013,Z1013⟩,Z1773,(R Z2456 u64 64)⟩,⟨⟨(R Z417 u105 105),Z3632,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1186 u56 56),(R Z4134 u45 45),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1947 70),(R u52 Z2600 52)⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,(R u91 Z1405 91),(R (R Z2167 u105 105) u122 122),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z830 65),Z3935,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1572 91),Z2345,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3454,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),(R Z4054 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1801,Z2480⟩,⟨⟨Z466,Z3707,Z466,Z466⟩,⟨(R u121 Z1252 121),Z4153,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1994 71),(R u52 Z2655 52)⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R Z2221 u123 123),(R u120 Z2834 120)⟩,⟨⟨Z876,Z3958,Z876,Z876⟩,(R (R u32 Z1611 32) u64 64),Z2367,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3313 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z929 91),Z3982,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1704,Z2410⟩,⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1876 u5 5) u45 45),(R u121 Z2522 121)⟩,⟨⟨(R u76 Z563 76),Z3758,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1307,(R u120 Z2051 120),Z2736⟩,⟨⟨(R u71 Z723 71),Z3899,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1492 32),Z2257,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3339,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z980,Z4002,Z980,Z980⟩,Z1742,Z2430⟩,⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1918 6),(R Z2566 u58 58)⟩,⟨⟨Z607,Z3795,Z607,Z607⟩,(R (R u91 Z1371 91) u123 123),Z2132,(R Z2776 u56 56)⟩,⟨⟨(R u1 Z795 1),(R Z3921 u45 45),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),Z2311,Z3097⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),(R Z4039 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1778,(R Z2461 u64 64)⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨(R u120 Z1202 120),(R Z4139 u45 45),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1952,Z2633⟩,⟨⟨(R u6 Z644 6),Z3837,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u76 Z1415 76),Z2171,Z2796⟩,⟨⟨Z840,Z3940,Z840,Z840⟩,(R u91 Z1578 91),(R Z2353 u45 45),Z3200⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3477,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z4058,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1826,Z2484⟩,⟨⟨(R (R Z498 u12 12) u27 27),Z3713,(R (R Z498 u12 12) u27 27),(R (R Z498 u12 12) u27 27)⟩,⟨(R u121 Z1260 121),Z4159,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2002 71),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z679 70),Z3875,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,Z2225,(R u120 Z2838 120)⟩,⟨⟨Z884,(R Z3962 u45 45),Z884,Z884⟩,(R u1 Z1644 1),Z2372,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z3988,Z937,Z937⟩,Z1716,Z2414⟩,⟨⟨Z315,Z3553,Z315,Z315⟩,⟨Z1110,Z4107,Z1110,Z1110⟩,Z1884,(R u121 Z2529 121)⟩,⟨⟨(R u76 Z572 76),Z3763,(R u76 Z572 76),(R u76 Z572 76)⟩,(R Z1319 u122 122),(R u57 Z2072 57),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3905,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),Z2261,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨(R Z999 u116 116),Z4006,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1748,Z2434⟩,⟨⟨(R u1 Z383 1),Z3614,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),Z4125,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1924 6),Z2586⟩,⟨⟨Z613,Z3805,Z613,Z613⟩,Z1375,(R Z2141 u58 58),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z806 1),Z3925,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1536 32),(R Z2326 u125 125),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3424,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1034,Z4043,Z1034,Z1034⟩,Z1786,Z2467⟩,⟨⟨(R u76 Z450 76),Z3656,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1225 57),Z4144,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R Z2195 u59 59),Z2817⟩,⟨⟨Z856,Z3946,Z856,Z856⟩,(R u32 Z1589 32),Z2358,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3498,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,Z2488⟩,⟨⟨(R u91 (R u76 Z506 76) 91),Z3719,(R u91 (R u76 Z506 76) 91),(R u91 (R u76 Z506 76) 91)⟩,⟨Z1271,Z4166,Z1271,Z1271⟩,Z2011,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),Z2231,Z2843⟩,⟨⟨Z894,Z3966,Z894,Z894⟩,(R u1 Z1656 1),Z2381,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3994,Z951,Z951⟩,Z1724,Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),Z4112,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1892,Z2541⟩,⟨⟨(R u76 Z577 76),Z3778,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u91 Z1353 91),Z2117,Z2753⟩,⟨⟨(R u32 Z749 32),Z3911,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1513,(R u76 Z2265 76),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1003 u116 116),Z4012,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1760,Z2442⟩,⟨⟨(R u65 Z402 65),Z3618,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1158,Z4130,Z1158,Z1158⟩,(R u70 Z1940 70),(R Z2592 u122 122)⟩,⟨⟨Z622,Z3811,Z622,Z622⟩,(R u32 Z1393 32),Z2158,Z2786⟩,⟨⟨(R u65 Z821 65),Z3929,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1544 32),Z2340,Z3178⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3443,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z4049,Z1043,Z1043⟩,Z1797,Z2473⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,⟨(R Z1237 u27 27),Z4148,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1978 7),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3861,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),Z2214,Z2823⟩,⟨⟨Z868,Z3952,Z868,Z868⟩,(R u32 Z1599 32),Z2362,Z3231⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1079,Z4082,Z1079,Z1079⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨Z513,Z3743,Z513,Z513⟩,Z1277,(R Z2034 u56 56),Z2707⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1483 32),Z2240,Z2847⟩,⟨⟨Z898,Z3970,Z898,Z898⟩,(R u65 Z1676 65),Z2389,(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3302,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3977,Z925,Z925⟩,Z1695,(R Z2404 u45 45)⟩,⟨⟨(R u71 Z308 71),Z3522,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,Z2511⟩,⟨⟨(R u76 Z557 76),Z3754,(R u76 Z557 76),(R u76 Z557 76)⟩,(R Z1294 u58 58),(R u120 Z2045 120),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2254,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3333,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z967 52),Z3999,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1733,Z2425⟩,⟨⟨Z368,Z3587,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4117,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),(R u52 Z2554 52)⟩,⟨⟨Z586,Z3787,Z586,Z586⟩,(R u91 Z1362 91),Z2126,Z2762⟩,⟨⟨(R u76 Z778 76),Z3918,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1526,Z2270,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3388,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1019,Z4036,Z1019,Z1019⟩,Z1774,(R Z2458 u64 64)⟩,⟨⟨Z421,Z3633,Z421,Z421⟩,⟨Z1190,(R Z4135 u45 45),Z1190,Z1190⟩,(R u70 Z1949 70),Z2606⟩,⟨⟨(R u6 Z635 6),Z3830,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 (R u76 Z1409 76) 91),(R (R Z2168 u105 105) u122 122),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z834 65),Z3936,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1573 91),Z2346,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z4055,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1804,Z2481⟩,⟨⟨Z472,Z3708,Z472,Z472⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4155,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z1997 71),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,(R (R Z2222 u105 105) u123 123),(R u120 Z2835 120)⟩,⟨⟨Z878,Z3959,Z878,Z878⟩,(R (R u32 Z1612 32) u64 64),Z2368,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z3983,Z931,Z931⟩,Z1707,Z2411⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),(R Z4104 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1880,(R u121 Z2523 121)⟩,⟨⟨(R u76 Z567 76),Z3759,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1312,(R u120 Z2054 120),Z2739⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1493 32),(R u76 Z2258 76),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3341,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z988,Z4003,Z988,Z988⟩,Z1744,Z2431⟩,⟨⟨(R u1 Z377 1),Z3594,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4122,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1920 6),Z2573⟩,⟨⟨Z609,Z3800,Z609,Z609⟩,(R (R u91 Z1372 91) u123 123),Z2135,(R Z2779 u56 56)⟩,⟨⟨(R u1 Z798 1),(R Z3922 u45 45),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1531 u96 96),Z2317,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1028 u5 5),Z4040,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1780,Z2462⟩,⟨⟨(R Z442 u12 12),Z3645,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R Z1210 u96 96),Z4140,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1958,Z2636⟩,⟨⟨(R u6 Z647 6),Z3839,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,(R Z2191 u59 59),Z2797⟩,⟨⟨Z845,Z3941,Z845,Z845⟩,(R u91 Z1579 91),(R Z2354 u45 45),Z3204⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3488,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),Z4060,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1827,Z2485⟩,⟨⟨(R u76 Z501 76),Z3715,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u121 Z1261 121),Z4160,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2003 71),(R u52 Z2663 52)⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,(R Z1476 u125 125),Z2226,(R u120 Z2839 120)⟩,⟨⟨Z886,Z3963,Z886,Z886⟩,(R u1 Z1647 1),Z2374,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z939 91),Z3991,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1720,Z2415⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3557,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),Z4108,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1886,(R u121 Z2531 121)⟩,⟨⟨(R u76 Z574 76),Z3773,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1320 u122 122),(R u57 Z2074 57),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3906,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R u76 Z2262 76),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3375,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1000 u116 116),Z4009,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1751,Z2435⟩,⟨⟨(R u1 Z386 1),Z3615,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),Z4126,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1925 6),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z616,Z3806,Z616,Z616⟩,(R u32 Z1386 32),(R Z2142 u58 58),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z809 1),Z3926,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1537 32),(R (R Z2327 u105 105) u125 125),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3425,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,Z4045,Z1037,Z1037⟩,Z1789,Z2468⟩,⟨⟨(R u76 Z451 76),Z3661,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1226 57),Z4145,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1973 7),(R Z2643 u116 116)⟩,⟨⟨(R u6 Z653 6),Z3858,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,(R Z2196 u59 59),Z2819⟩,⟨⟨Z858,Z3947,Z858,Z858⟩,(R u32 Z1590 32),Z2359,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3500,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1836,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z507 76),Z3721,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1272,Z4167,Z1272,Z1272⟩,Z2013,Z2700⟩,⟨⟨(R u7 Z695 7),Z3880,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),Z2234,Z2844⟩,⟨⟨Z895,Z3967,Z895,Z895⟩,Z1661,Z2382,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z958 52),Z3995,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1725,Z2420⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1122 7),Z4113,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1895,(R u52 Z2545 52)⟩,⟨⟨(R u76 Z578 76),Z3780,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u91 Z1354 91),Z2118,Z2758⟩,⟨⟨(R u32 Z755 32),Z3912,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1514,Z2266,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3382,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,Z1763,Z2444⟩,⟨⟨(R u65 Z405 65),Z3619,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4131,Z1163,Z1163⟩,(R u70 Z1941 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z625,Z3816,Z625,Z625⟩,(R (R Z1399 u12 12) u27 27),Z2161,Z2787⟩,⟨⟨(R u65 Z824 65),Z3930,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,Z2341,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3445,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z4051,Z1045,Z1045⟩,Z1798,Z2475⟩,⟨⟨(R u76 Z459 76),Z3689,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4150,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u71 Z1988 71),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z667 70),Z3862,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),(R (R Z2217 u105 105) u123 123),Z2824⟩,⟨⟨Z872,Z3955,Z872,Z872⟩,(R u32 Z1601 32),Z2363,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3512,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4083,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1848 u116 116),(R u57 Z2499 57)⟩,⟨⟨(R u91 Z516 91),Z3746,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1286,Z2038,Z2713⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1484 32),Z2250,Z2849⟩,⟨⟨Z902,Z3973,Z902,Z902⟩,(R u65 Z1679 65),Z2390,(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3304 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z926 91),Z3978,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1698,(R Z2406 u45 45)⟩,⟨⟨(R u71 Z309 71),Z3524,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4089,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1864,(R u121 Z2516 121)⟩,⟨⟨(R u76 Z558 76),Z3756,(R u76 Z558 76),(R u76 Z558 76)⟩,(R Z1295 u58 58),Z2048,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2255,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3335,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z4000,Z972,Z972⟩,Z1736,Z2427⟩,⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1914 6),(R u52 Z2557 52)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3789,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u91 Z1365 91),Z2128,Z2770⟩,⟨⟨(R Z789 u96 96),Z3919,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1528 u96 96),Z2304,Z3052⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3390,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1022,Z4037,Z1022,Z1022⟩,Z1775,(R Z2459 u64 64)⟩,⟨⟨Z427,Z3635,Z427,Z427⟩,⟨(R u120 Z1193 120),(R Z4137 u45 45),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1950 70),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3833,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1410 91),(R Z2169 u122 122),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z835 65),Z3937,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2348,Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,(R u52 Z1811 52),Z2482⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4156,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z1999 71),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z676 70),Z3873,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,Z2223,(R u120 Z2836 120)⟩,⟨⟨Z880,Z3960,Z880,Z880⟩,(R (R u32 Z1613 32) u64 64),Z2369,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z933 91),Z3984,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1710,Z2412⟩,⟨⟨(R u71 Z313 71),Z3548,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4105,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1881,(R u121 Z2525 121)⟩,⟨⟨(R u76 Z568 76),Z3760,(R u76 Z568 76),(R u76 Z568 76)⟩,(R Z1317 u122 122),Z2059,Z2742⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1494 32),(R u76 Z2259 76),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z989,Z4004,Z989,Z989⟩,Z1745,Z2432⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),(R Z4123 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1921 6),Z2574⟩,⟨⟨Z610,Z3801,Z610,Z610⟩,(R (R u91 Z1373 91) u123 123),(R Z2138 u58 58),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z802 1),Z3923,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),(R (R Z2323 u105 105) u125 125),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1031,Z4041,Z1031,Z1031⟩,Z1783,Z2464⟩,⟨⟨(R Z443 u12 12),Z3651,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1216,Z4141,Z1216,Z1216⟩,(R u7 Z1965 7),Z2639⟩,⟨⟨(R u6 Z648 6),Z3840,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u76 Z1417 76),(R Z2193 u59 59),Z2804⟩,⟨⟨Z847,Z3942,Z847,Z847⟩,(R Z1584 u96 96),Z2356,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z4061,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1829,Z2486⟩,⟨⟨(R u91 (R u76 Z503 76) 91),Z3716,(R u91 (R u76 Z503 76) 91),(R u91 (R u76 Z503 76) 91)⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,(R u71 Z2004 71),(R u52 Z2667 52)⟩,⟨⟨(R u7 Z688 7),Z3877,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),Z2228,(R u120 Z2840 120)⟩,⟨⟨Z889,Z3964,Z889,Z889⟩,(R u1 Z1650 1),Z2377,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z942 91),Z3992,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1721,Z2416⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3559,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4110,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1889,(R u121 Z2532 121)⟩,⟨⟨(R u76 Z575 76),Z3775,(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1321 u122 122),(R u57 Z2078 57),(R Z2751 u125 125)⟩,⟨⟨Z735,Z3907,Z735,Z735⟩,Z1500,Z2263,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1001 u116 116),Z4010,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1754,Z2436⟩,⟨⟨(R u65 Z396 65),Z3616,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4127,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z618,Z3809,Z618,Z618⟩,(R u32 Z1388 32),(R Z2143 u58 58),Z2784⟩,⟨⟨(R u1 Z811 1),Z3927,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1538 32),(R (R Z2328 u105 105) u125 125),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4046,Z1039,Z1039⟩,Z1794,Z2469⟩,⟨⟨Z453,Z3663,Z453,Z453⟩,⟨(R u57 Z1234 57),Z4146,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z656,Z3859,Z656,Z656⟩,(R Z1450 u61 61),Z2201,Z2820⟩,⟨⟨Z860,Z3948,Z860,Z860⟩,(R u32 Z1593 32),Z2360,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4080,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1838,(R u57 Z2493 57)⟩,⟨⟨(R u91 (R u76 Z510 76) 91),Z3722,(R u91 (R u76 Z510 76) 91),(R u91 (R u76 Z510 76) 91)⟩,Z1274,Z2016,Z2701⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2235,Z2845⟩,⟨⟨Z896,Z3968,Z896,Z896⟩,(R u65 Z1670 65),Z2387,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z960 52),Z3996,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1727,Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),(R Z4114 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),Z2547⟩,⟨⟨(R u76 Z579 76),Z3782,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u91 Z1356 91),Z2121,Z2759⟩,⟨⟨(R Z761 u12 12),Z3915,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1516,(R u76 Z2267 76),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3384,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1006,Z4014,Z1006,Z1006⟩,Z1768,Z2448⟩,⟨⟨(R u65 Z408 65),Z3620,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u32 Z1168 32),(R Z4132 u45 45),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1944 70),Z2594⟩,⟨⟨(R Z627 u69 69),Z3817,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1403 91),(R (R Z2164 u105 105) u122 122),Z2788⟩,⟨⟨(R u65 Z826 65),Z3933,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1550,Z2342,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3446,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,Z4052,Z1048,Z1048⟩,Z1799,Z2477⟩,⟨⟨(R u76 Z460 76),Z3690,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u121 Z1249 121),Z4151,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1991 71),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z668 70),Z3863,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),(R (R Z2219 u105 105) u123 123),(R Z2829 u56 56)⟩,⟨⟨Z873,Z3956,Z873,Z873⟩,(R (R u32 Z1609 32) u64 64),Z2365,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3517,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1849 u116 116),(R u57 Z2502 57)⟩,⟨⟨(R u91 Z519 91),Z3749,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1291 u58 58),(R u120 Z2040 120),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1485 32),Z2251,Z2850⟩,⟨⟨Z905,Z3974,Z905,Z905⟩,(R u65 Z1682 65),Z2392,Z3296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458583 ok2458583)
