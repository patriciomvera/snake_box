import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 2023655) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 66526426865689)) (node (node (lf 647199) (lf 3293455) (lf 647199) (lf 647199)) (lf 128104447385737) (lf 1581121) (lf 14967070879)) (node (node (lf 1677910035) (lf 3252619) (lf 1677910035) (lf 1677910035)) (lf 11745452199) (lf 15503777987) (lf 495453140528185382)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 846777897163456660) (lf 7449747535) (lf 68726792478797))) (node (node (node (lf 873787397950718084) (lf 8389492828) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 128657088397396) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311925) (lf 423388948615282762)) (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (lf 129204361732267) (lf 7121298999747529801888) (lf 6778806307)) (node (node (lf 88520954929301) (lf 12482723845) (lf 88520954929301) (lf 88520954929301)) (lf 91882494582086001678942224) (lf 972891882010476680) (lf 66528037642343)) (node (node (lf 6375596059) (lf 15302008932) (lf 6375596059) (lf 6375596059)) (lf 4362543129) (lf 1712209) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 901182) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 15435956326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021021) (lf 8389369947)) (node (node (lf 12013707411) (lf 3195197) (lf 12013707411) (lf 12013707411)) (lf 4094042157) (lf 15235326147) (lf 8634112179769926238370)) (node (node (lf 7969822186296669536392) (lf 16643981317) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 483379) (lf 129206509461699) (lf 16712016041)) (node (node (lf 35736342749209) (lf 119856968712216) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 51133264076821) (lf 7584210991))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (lf 3837174991453258285064) (lf 4362592315) (lf 139103053766861)) (node (node (lf 86321931657363) (lf 3244363) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 125908377182403) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 12886007872) (lf 837756402579759250) (lf 837756402579759250)) (lf 270246767524986916) (lf 7315628109) (lf 131407411962027)) (node (node (lf 3422855203) (lf 136350717116456) (lf 3422855203) (lf 3422855203)) (lf 34638576115755) (lf 14967054535) (lf 508967238281003088)))) (node (node (node (node (lf 548883) (lf 141303956299961) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 138550948364346) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 14564368537)) (node (node (lf 1695889) (lf 3227925) (lf 1695889) (lf 1695889)) (lf 6789194545579406164104) (lf 292768064398032928) (lf 6376103969)) (node (node (lf 10268893331) (lf 1105925) (lf 10268893331) (lf 10268893331)) (lf 16040452263) (lf 13356277897) (lf 135805726941383)) (node (node (lf 12684894365) (lf 11275477032) (lf 12684894365) (lf 12684894365)) (lf 4228177943) (lf 7449862223) (lf 62129722662957))) (node (node (node (lf 303109) (lf 141304224653533) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 125358956118106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810909) (lf 423388398255423514)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (lf 102816082649251) (lf 9445602264933327044768) (lf 7181459523)) (node (node (lf 119307817394327) (lf 14227767301) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783085) (lf 1044953874766004360) (lf 62129454227497)) (node (node (lf 10805829787) (lf 15704662122) (lf 10805829787) (lf 10805829787)) (lf 8120639513) (lf 14027448525) (lf 1135037413930598572))) (node (node (node (lf 9739988966106397196292) (lf 141304224751809) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338427555) (lf 136355146301546) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472877) (lf 68725718605901)) (node (node (lf 801725406134829203) (lf 3350935) (lf 801725406134829203) (lf 801725406134829203)) (lf 7315365933) (lf 1017924579749298371) (lf 55531981545509)) (node (node (lf 10404224882845128286226) (lf 1187847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840787) (lf 1053955576194228418) (lf 61030076801099)) (node (node (lf 4362346525) (lf 10201464856) (lf 4362346525) (lf 4362346525)) (lf 136901614280857) (lf 396363501956268052) (lf 7449927759))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (lf 101716168335525) (lf 4362592287) (lf 1135028616763703500)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 125908377247941) (lf 1062977070778040516)) (node (node (lf 2214830107) (lf 14630838362) (lf 2214830107) (lf 2214830107)) (lf 270246767524872212) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (lf 270248416591036442) (lf 16577716423) (lf 508967238012370992)))) (node (node (node (node (lf 1335429) (lf 141303956054201) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 126456722931776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311931) (lf 16711885013)) (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (lf 8560118009301034123400) (lf 141300197744801) (lf 51683221241888)) (node (node (lf 1253401) (lf 1089553) (lf 1253401) (lf 1253401)) (lf 35737416622121) (lf 15637995657) (lf 8781695141208057757862)) (node (node (lf 14832607389) (lf 12483436602) (lf 14832607389) (lf 14832607389)) (lf 34088618868758) (lf 16040730831) (lf 68726792429613))) (node (node (node (lf 1351813) (lf 140754468831452) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 122610245001371)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (lf 837765199746654370) (lf 5033730115) (lf 15772459235)) (node (node (lf 101715631349909) (lf 15301640197) (lf 101715631349909) (lf 101715631349909)) (lf 864788446912544912) (lf 12175328513094859710530) (lf 15638257893)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 31339638497305) (lf 5704933395) (lf 1957999))) (node (node (node (lf 237585) (lf 17249009856) (lf 237585) (lf 237585)) (node (lf 1035923583082487942) (lf 138555109113976) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7084401006900703232156) (lf 6241820701)) (node (node (lf 46731190509587) (lf 3293509) (lf 46731190509587) (lf 46731190509587)) (lf 15906218155) (lf 55531042086981) (lf 468429893160960036)) (node (node (lf 120407194837147) (lf 10201653272) (lf 120407194837147) (lf 120407194837147)) (lf 12550824099) (lf 5167996997) (lf 486447590205374506)) (node (node (lf 106113677910169) (lf 102265856147496) (lf 106113677910169) (lf 106113677910169)) (lf 136901614182553) (lf 121510599237781) (lf 131407411994799))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (lf 128104984289447) (lf 516143) (lf 1135028616360984732)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 4228243495) (lf 12027736546106338197510) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 15436144742) (lf 2214830101) (lf 2214830101)) (lf 99517816152213) (lf 14832738501) (lf 1941613)) (node (node (lf 15235063971) (lf 128654940913716) (lf 15235063971) (lf 15235063971)) (lf 103916399648939) (lf 135254830153926) (lf 679987)))) (node (node (node (node (lf 1597575) (lf 1121531562716496056) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 138551351017536) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 1794139)) (node (node (lf 1187857) (lf 3244315) (lf 1187857) (lf 1187857)) (lf 58827831861283) (lf 141300197728417) (lf 1859683)) (node (node (lf 3246879176145877778452) (lf 11274616837) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 62125695672361) (lf 15637979273) (lf 1908841)) (node (node (lf 4228128799) (lf 14228267092) (lf 4228128799) (lf 4228128799)) (lf 3825639465) (lf 14966972615) (lf 139104127639781))) (node (node (node (lf 188423) (lf 139104060407996) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 15301738596) (lf 6912548903) (lf 6912548903)) (lf 103916399665325) (lf 120960977551514)) (node (node (lf 5570256915) (lf 3211569) (lf 5570256915) (lf 5570256915)) (lf 3020251173) (lf 5570617411) (lf 15504007363)) (node (node (lf 119309428007061) (lf 15704342533) (lf 119309428007061) (lf 119309428007061)) (lf 434227) (lf 120410282221763) (lf 15638257833)) (node (node (lf 14966579351) (lf 98966247473176) (lf 14966579351) (lf 14966579351)) (lf 66524816023593) (lf 1744981) (lf 7584211047))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (lf 26940786663433) (lf 9298010295745849426076) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (lf 12684992677) (lf 14295802051) (lf 128108474425541)) (node (node (lf 102815008776339) (lf 12080701492) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834789) (lf 6241787981) (lf 131407546245291)) (node (node (lf 864779649745617040) (lf 125355600674856) (lf 864779649745617040) (lf 864779649745617040)) (lf 1116994424494424216) (lf 120960776315028) (lf 131407076245678))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (lf 97318121808009) (lf 105565935583406) (lf 778271)) (node (node (lf 7822230218758660702340) (lf 3342701) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702699) (lf 1695943) (lf 61029808136231)) (node (node (lf 6241361941) (lf 1106032) (lf 6241361941) (lf 6241361941)) (lf 846777897163571364) (lf 1695823) (lf 62129722712109)) (node (node (lf 12013887651) (lf 105565599039546) (lf 12013887651) (lf 12013887651)) (lf 105015911276699) (lf 135254830006422) (lf 1859763))))) (node (node (node (node (node (lf 155655) (lf 2039929) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 128655343566906) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 8120901657)) (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716705222793) (lf 35738356162593) (lf 122610177917086)) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (lf 12819226795) (lf 15503843527) (lf 128108608643271)) (node (node (lf 12684861595) (lf 10200743953) (lf 12684861595) (lf 12684861595)) (lf 4228325415) (lf 6375989323) (lf 68726792478765))) (node (node (node (lf 1089541) (lf 8389492796) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 14227996756) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 423388948615282714)) (node (node (lf 1187977) (lf 3178789) (lf 1187977) (lf 1187977)) (lf 102815948431523) (lf 9445602264933595545776) (lf 7181492323)) (node (node (lf 84122774184073) (lf 12483338298) (lf 84122774184073) (lf 84122774184073)) (lf 91882494649641645491191824) (lf 1044949476048404616) (lf 62129454243881)) (node (node (lf 4228112407) (lf 15435874321) (lf 4228112407) (lf 4228112407)) (lf 8120705081) (lf 7583965263) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 770110) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 136354877866086) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 51133398294605)) (node (node (lf 10403111059) (lf 3244349) (lf 10403111059) (lf 10403111059)) (lf 7315267629) (lf 13624729795) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 16644087928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 417827) (lf 129207314800843) (lf 1117020816129425576)) (node (node (lf 2214846489) (lf 125354526933016) (lf 2214846489) (lf 2214846489)) (lf 136902151184565) (lf 51132995510293) (lf 7449960551))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (lf 3837174995301750325256) (lf 4362592287) (lf 139103053766813)) (node (node (lf 99516071190675) (lf 3293515) (lf 99516071190675) (lf 99516071190675)) (lf 3288719403) (lf 14295867589) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 14227767303) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524986900) (lf 14027432139) (lf 131407411765419)) (node (node (lf 6644080675) (lf 138549740404776) (lf 6644080675) (lf 6644080675)) (lf 34638576115739) (lf 16577716441) (lf 508967238281003056)))) (node (node (node (node (lf 548899) (lf 136905775456441) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 116561118134336) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 2040025)) (node (node (lf 1302663) (lf 3277077) (lf 1302663) (lf 1302663)) (lf 8560118009301034123428) (lf 292766964886405152) (lf 6376071249)) (node (node (lf 10671562903) (lf 1089543) (lf 10671562903) (lf 10671562903)) (lf 16040583343) (lf 15638077639) (lf 135805189808295)) (node (node (lf 14832378013) (lf 12080021521) (lf 14832378013) (lf 14832378013)) (lf 34088618967078) (lf 14027448523) (lf 68727060930637))) (node (node (node (lf 565253) (lf 141304224653501) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 126458467762266) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 95507501207548606221221916) (lf 122610379350219)) (node (node (lf 1204243) (lf 3211559) (lf 1204243) (lf 1204243)) (lf 129204361715875) (lf 9445602263833815416992) (lf 7181459491)) (node (node (lf 101715094462601) (lf 14228168788) (lf 101715094462601) (lf 101715094462601)) (lf 106114751783081) (lf 1663051) (lf 66527500738601)) (node (node (lf 10805829783) (lf 917521) (lf 10805829783) (lf 10805829783)) (lf 35737953542185) (lf 114912791199888) (lf 1067481769849749676))) (node (node (node (lf 9740061023700435124228) (lf 17249042680) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783718705347707014) (lf 138554169589866) (lf 783718705347707014) (lf 783718705347707014)) (lf 139101174472861) (lf 68725718605853)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (lf 11879686315) (lf 1613893) (lf 59930162274341)) (node (node (lf 10404368998033204142098) (lf 1105937) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550840499) (lf 1053962173398221003) (lf 61030076801067)) (node (node (lf 4362346521) (lf 136349643374616) (lf 4362346521) (lf 4362346521)) (lf 106115288604825) (lf 414377900465750036) (lf 7449927727))) (node (node (node (lf 1679493) (lf 3326217) (lf 1679493) (lf 1679493)) (lf 128104447402149) (lf 516155) (lf 995415378645057692)) (node (node (lf 117110136283283) (lf 3162451) (lf 117110136283283) (lf 117110136283283)) (lf 3154468903) (lf 8412670172895966150788) (lf 1062977070778040484)) (node (node (lf 1946378261) (lf 15301640199) (lf 1946378261) (lf 1946378261)) (lf 103916265447603) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 279255615845777434) (lf 14966907031) (lf 508966138500743216)))) (node (node (node (node (lf 1597573) (lf 1153058410315186392) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 128655746220096) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 14564368537)) (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (lf 8560118009301034107016) (lf 141300197728441) (lf 51683221176352)) (node (node (lf 18143619768341) (lf 1187973) (lf 18143619768341) (lf 18143619768341)) (lf 62125695688745) (lf 15638077637) (lf 9076843046387410583718)) (node (node (lf 8117414157133615939732) (lf 12885426193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34088216215574) (lf 13893198023) (lf 110016382146554406048989228))) (node (node (node (lf 1613957) (lf 140754468831420) (lf 1613957) (lf 1613957)) (node (lf 2751782947) (lf 138553095848026) (lf 2751782947) (lf 2751782947)) (lf 106115557187757) (lf 122060556427466)) (node (node (lf 5570207763) (lf 3244331) (lf 5570207763) (lf 5570207763)) (lf 1053937981860438178) (lf 5570601027) (lf 15369789635)) (node (node (lf 119307817394325) (lf 15301910628) (lf 119307817394325) (lf 119307817394325)) (lf 864788446912512144) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 66524279119913) (lf 6107586627) (lf 62129856929895))) (node (node (node (lf 368657) (lf 3162371) (lf 368657) (lf 368657)) (lf 1035923583015338118) (lf 9298023808194401697964) (lf 8389369933)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (lf 11879686309) (lf 11953868503918561476612) (lf 486444291670442020)) (node (node (lf 102814874558611) (lf 11274616839) (lf 102814874558611) (lf 102814874558611)) (lf 12550824083) (lf 6241755211) (lf 495454789460115498)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 864792845361676440) (lf 119311307415701) (lf 131407344877774))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (lf 101716168335497) (lf 516127) (lf 1826911)) (node (node (lf 117110136348821) (lf 3195235) (lf 117110136348821) (lf 117110136348821)) (lf 7449468967) (lf 13893165251) (lf 1892455)) (node (node (lf 4093911069) (lf 15704342535) (lf 4093911069) (lf 4093911069)) (lf 103916265447573) (lf 15906480325) (lf 62129722712165)) (node (node (lf 11476983971) (lf 12080513076) (lf 11476983971) (lf 11476983971)) (lf 103916399648923) (lf 122060287819926) (lf 6577340466)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 119860995244116) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 52233044189259)) (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (lf 10994520702001000833058) (lf 141300197695665) (lf 6913040483)) (node (node (lf 3246879172297385738248) (lf 11275378728) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 62126769446957) (lf 15638143185) (lf 62129454243941)) (node (node (lf 6375612447) (lf 14630469649) (lf 6375612447) (lf 6375612447)) (lf 3825639449) (lf 16040714439) (lf 130307900350669))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 136354743648356) (lf 56628003266595) (lf 56628003266595)) (lf 103916399665309) (lf 122060489179290)) (node (node (lf 3025491222364862709779) (lf 3244337) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094009387) (lf 6644359235) (lf 15504007331)) (node (node (lf 6789122479188201341064) (lf 15704563818) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959857203) (lf 129206375243971) (lf 16712016101)) (node (node (lf 14966841503) (lf 102264782405656) (lf 14966841503) (lf 14966841503)) (lf 66524816023577) (lf 51132995625029) (lf 62129856897103))) (node (node (node (lf 630813) (lf 3227907) (lf 630813) (lf 630813)) (lf 26940786647049) (lf 9298023808193998979228) (lf 121510733455565)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 15906218149) (lf 15369543875) (lf 128108474425509)) (node (node (lf 120407194820755) (lf 12482723847) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834773) (lf 7315529805) (lf 130307900334251)) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (lf 1116998273120665752) (lf 118761551593620) (lf 62129856946257))) (node (node (node (lf 253959) (lf 3211535) (lf 253959) (lf 253959)) (lf 128104984289445) (lf 105565935583390) (lf 6376087631)) (node (node (lf 7822230220957683957892) (lf 3162479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702695) (lf 15503843527) (lf 495453140528414790)) (node (node (lf 6241624093) (lf 16643981319) (lf 6241624093) (lf 6241624093)) (lf 846777897163571348) (lf 5436465227) (lf 68726792478821)) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (lf 105015911211163) (lf 1777753) (lf 16510632114))))) (node (node (node (node (node (lf 286727) (lf 141303956300009) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 12483166266) (lf 55528894275619) (lf 55528894275619)) (lf 846779546229620890) (lf 1777877)) (node (node (lf 1302673) (lf 3178773) (lf 1302673) (lf 1302673)) (lf 128105521225897) (lf 292768064666533936) (lf 6376104025)) (node (node (lf 10256524826167014998022) (lf 3219847) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16040452267) (lf 14564253893) (lf 135805726957799)) (node (node (lf 14832345243) (lf 10201735192) (lf 14832345243) (lf 14832345243)) (lf 4228276263) (lf 7449731147) (lf 68727060930661))) (node (node (node (lf 73733) (lf 8389361724) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 136353669906516) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 423388948615217178)) (node (node (lf 1319057) (lf 3195173) (lf 1319057) (lf 1319057)) (lf 129204227498147) (lf 9445602264933595545760) (lf 6913024067)) (node (node (lf 101715094462613) (lf 12885426181) (lf 101715094462613) (lf 101715094462613)) (lf 91882494649641645356941328) (lf 1044953874094915720) (lf 66527500754985)) (node (node (lf 6375596055) (lf 15436226662) (lf 6375596055) (lf 6375596055)) (lf 3825541145) (lf 7583965261) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 7382745150) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 138553901154406) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138589) (lf 68725718605909)) (node (node (lf 12013723795) (lf 3277117) (lf 12013723795) (lf 12013723795)) (lf 4094009381) (lf 15235342531) (lf 59930162520133)) (node (node (lf 7969822190145161560200) (lf 16912449541) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 417811) (lf 129207314768067) (lf 1925227)) (node (node (lf 4362346527) (lf 126454038577176) (lf 4362346527) (lf 4362346527)) (lf 101716973658265) (lf 414379549934633028) (lf 7449960527))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (lf 3837174995301750308872) (lf 532543) (lf 139103053717709)) (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 15369609413) (lf 128108474179749)) (node (node (lf 981886983818403986) (lf 14228185172) (lf 981886983818403986) (lf 981886983818403986)) (lf 252230719546621972) (lf 13758980293) (lf 129207851638955)) (node (node (lf 2886000675) (lf 102266661453876) (lf 2886000675) (lf 2886000675)) (lf 279256166205636650) (lf 16577667271) (lf 4169459615997977296944)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956185305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 119859653066816) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026797) (lf 1777817)) (node (node (lf 1433735) (lf 3162391) (lf 1433735) (lf 1433735)) (lf 8560081976655523119240) (lf 141300197744825) (lf 6376005665)) (node (node (lf 10671546515) (lf 1106053) (lf 10671546515) (lf 10671546515)) (lf 8781505959783715651750) (lf 15638143175) (lf 9076870068535266394310)) (node (node (lf 12684861589) (lf 12080783412) (lf 12684861589) (lf 12684861589)) (lf 34088618967062) (lf 14027448519) (lf 68727060930605))) (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 128657491050586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 95509714830349899919622172) (lf 122610379350171)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (lf 129205167055019) (lf 1597507) (lf 106993846205060452603936802)) (node (node (lf 119309428007063) (lf 14630469637) (lf 119309428007063) (lf 119309428007063)) (lf 106114751766697) (lf 58829979623499) (lf 66528037642281)) (node (node (lf 12819112095) (lf 1187952) (lf 12819112095) (lf 12819112095)) (lf 35737953542169) (lf 6107603027) (lf 1135037413930401964))) (node (node (node (lf 11342651529) (lf 141304157634752) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 16643981424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100905971885) (lf 6241820749)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (lf 11611234469) (lf 46734412128323) (lf 486445941139456068)) (node (node (lf 10404369013426501148690) (lf 1187975) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148170915) (lf 1053962173263995074) (lf 495455339820105802)) (node (node (lf 87045020344130017658339344) (lf 138548666662936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136902151184553) (lf 414379549934518292) (lf 110620845065368920025317422))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (lf 101716705222823) (lf 4228341807) (lf 1135028616763703452)) (node (node (lf 99516339658901) (lf 3195219) (lf 99516339658901) (lf 99516339658901)) (lf 4228243499) (lf 1630279) (lf 1044961022799544484)) (node (node (lf 4093878299) (lf 15301927012) (lf 4093878299) (lf 4093878299)) (lf 101716973740197) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (lf 105016045559979) (lf 16577716375) (lf 811091)))) (node (node (node (node (lf 1204359) (lf 1153058410315186360) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 12885819456) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 136903762026649)) (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (lf 1400875) (lf 106115557105825) (lf 51682952740896)) (node (node (lf 18143619768329) (lf 10200743941) (lf 18143619768329) (lf 18143619768329)) (lf 62126769446959) (lf 14027366537) (lf 9076870068535266164902)) (node (node (lf 1302559) (lf 12886089792) (lf 1302559) (lf 1302559)) (lf 1515577) (lf 14966972619) (lf 110016824881924623630434348))) (node (node (node (lf 1105927) (lf 140754468700348) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 126459138850916) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 122060556427418)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 6644342851) (lf 15369789603)) (node (node (lf 101715094446217) (lf 15435874309) (lf 101715094446217) (lf 101715094446217)) (lf 864788446778294416) (lf 120410416455883) (lf 16712016103)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 66524279119897) (lf 6107586579) (lf 7584211051))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (lf 1384489) (lf 9298023808194401697948) (lf 8389369885)) (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (lf 12685025453) (lf 11953940561512599404548) (lf 486445941139210276)) (node (node (lf 120407060603027) (lf 11275395112) (lf 120407060603027) (lf 120407060603027)) (lf 837768498751226002) (lf 7315497035) (lf 131407546245347)) (node (node (lf 725166411895472272) (lf 116559507521576) (lf 725166411895472272) (lf 725166411895472272)) (lf 1116998273120764072) (lf 121510330671253) (lf 131407344877742))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (lf 128105521160359) (lf 106115691405487) (lf 778331)) (node (node (lf 6641530511650192507012) (lf 3309923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449600047) (lf 1630403) (lf 61029808365607)) (node (node (lf 6241394717) (lf 15704580202) (lf 6241394717) (lf 6241394717)) (lf 101716973625493) (lf 15906611405) (lf 68727060930667)) (node (node (lf 12013854883) (lf 136351522422836) (lf 12013854883) (lf 12013854883)) (lf 103916399583387) (lf 135254830153878) (lf 2023651)))) (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977645) (lf 51133398278171)) (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (lf 10994736874783114616866) (lf 141300197695649) (lf 7181475939)) (node (node (lf 3246879176145877778440) (lf 12080021509) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 62126769446953) (lf 15638143113) (lf 66527500755045)) (node (node (lf 2080595991) (lf 14630920282) (lf 2080595991) (lf 2080595991)) (lf 8120639541) (lf 16040845519) (lf 130307900350637))) (node (node (node (lf 581639) (lf 7449862207) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 138553766936676) (lf 6912532515) (lf 6912532515)) (lf 139100906021045) (lf 1810525)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (lf 7315234859) (lf 13356277955) (lf 15772442819)) (node (node (lf 7969714099905612644488) (lf 917509) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187619) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 105563317338136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279021593) (lf 51132995624981) (lf 62129856897071))) (node (node (node (lf 630829) (lf 3260675) (lf 630829) (lf 630829)) (lf 2066251531580122365960) (lf 1564735) (lf 139103053766869)) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15906349229) (lf 117111747289283) (lf 130307497681061)) (node (node (lf 120409073901723) (lf 12483354682) (lf 120409073901723) (lf 120409073901723)) (lf 29140480991253) (lf 6241755205) (lf 130307900137643)) (node (node (lf 2617548835) (lf 128654135607336) (lf 2617548835) (lf 2617548835)) (lf 1531963) (lf 120960574849172) (lf 62129856946225))) (node (node (node (lf 385031) (lf 3244303) (lf 385031) (lf 385031)) (lf 101716168319113) (lf 105565935485086) (lf 6376087583)) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819243183) (lf 1892551) (lf 495453140528414758)) (node (node (lf 3394471143134332141588) (lf 16644104312) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 828761849185206420) (lf 5436465223) (lf 59930565189709)) (node (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102816351084699) (lf 8120901717) (lf 16712130791))))) (node (node (node (node (node (lf 286739) (lf 141303956299993) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (lf 855786745484361882) (lf 16711885013)) (node (node (lf 1433745) (lf 3195157) (lf 1433745) (lf 1433745)) (lf 128104984289417) (lf 292768064666533920) (lf 6376104017)) (node (node (lf 87421443301523) (lf 57349) (lf 87421443301523) (lf 87421443301523)) (lf 12819226791) (lf 15637995717) (lf 135805324288167)) (node (node (lf 10805813397) (lf 11274616849) (lf 10805813397) (lf 10805813397)) (lf 3422871575) (lf 6375989319) (lf 62129722662989))) (node (node (node (lf 172037) (lf 68726725247036) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 138552693194836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810925) (lf 414381199000682522)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (lf 129205167038635) (lf 9445602264933595480224) (lf 6913024035)) (node (node (lf 88520954929289) (lf 12885991488) (lf 88520954929289) (lf 88520954929289)) (lf 97318524526761) (lf 1044953874766020744) (lf 66528037642341)) (node (node (lf 6375858207) (lf 15704342545) (lf 6375858207) (lf 6375858207)) (lf 8120639529) (lf 12396716465226540220432) (lf 1135037413930598604))) (node (node (node (lf 1122313) (lf 7382745150) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 15704391786) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472885) (lf 51133398294557)) (node (node (lf 12013756563) (lf 3309885) (lf 12013756563) (lf 12013756563)) (lf 7315234853) (lf 15235375299) (lf 59930162520101)) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 2214830105) (lf 128653061865496) (lf 2214830105) (lf 2214830105)) (lf 136901614280873) (lf 414379549934632980) (lf 7449960495))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (lf 97318121824421) (lf 4362592303) (lf 139103053717661)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (lf 4228259887) (lf 15369674949) (lf 130307497435301)) (node (node (lf 1286173) (lf 14630469639) (lf 1286173) (lf 1286173)) (lf 270245118056103956) (lf 14832738507) (lf 1071986469458690250)) (node (node (lf 3422871587) (lf 105565196386356) (lf 3422871587) (lf 3422871587)) (lf 279256166205636634) (lf 16577667223) (lf 508967238280806448)))) (node (node (node (node (lf 1204357) (lf 141303956185273) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 125357211287616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026781) (lf 16711884953)) (node (node (lf 1695879) (lf 3211543) (lf 1695879) (lf 1695879)) (lf 8560118005452542083208) (lf 141300197744817) (lf 51683221241936)) (node (node (lf 711652314142883974) (lf 1187845) (lf 711652314142883974) (lf 711652314142883974)) (lf 1450033) (lf 14564253833) (lf 9076870068535266394278)) (node (node (lf 14832345237) (lf 12482723857) (lf 14832345237) (lf 14832345237)) (lf 30789681332246) (lf 14966989007) (lf 68726792429645))) (node (node (node (lf 1220741) (lf 139104127525053) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 14630649946) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95509714816837451367415836) (lf 121510733373595)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (lf 129205167022243) (lf 4765294659) (lf 15504023779)) (node (node (lf 88520954912905) (lf 14630821978) (lf 88520954912905) (lf 88520954912905)) (lf 797232803100295312) (lf 12175256455500821782594) (lf 136904835916005)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 66524816023605) (lf 5704933443) (lf 1135037413527748780))) (node (node (node (lf 6198790635083801870468) (lf 17249042624) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035920284480454790) (lf 16912449648) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 139100905971869) (lf 8389369941)) (node (node (lf 46730922074131) (lf 3227973) (lf 46730922074131) (lf 46730922074131)) (lf 12684992683) (lf 55531042021443) (lf 486445941139456036)) (node (node (lf 102815008792731) (lf 10200743943) (lf 102815008792731) (lf 102815008792731)) (lf 12148170899) (lf 1679437) (lf 495455339820105770)) (node (node (lf 106113677910173) (lf 98967321215016) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184537) (lf 121510599237829) (lf 131407411994831))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (lf 97318121824393) (lf 4228341791) (lf 1135028616763637916)) (node (node (lf 117108525703317) (lf 3277139) (lf 117108525703317) (lf 117108525703317)) (lf 7449468971) (lf 1468216364241534982) (lf 1062975421309026468)) (node (node (lf 6241361947) (lf 15435874311) (lf 6241361947) (lf 6241361947)) (lf 101716973740181) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (lf 105016045559963) (lf 16577519767) (lf 811059)))) (node (node (node (node (lf 1335431) (lf 1153058410315055288) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 136352327729216) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 16711884953)) (node (node (lf 927837191354318982) (lf 3195163) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438613270563) (lf 141300197728433) (lf 50583441113120)) (node (node (lf 2066179465188917542920) (lf 10201636888) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 35737416605737) (lf 15638143173) (lf 9076870067985174806694)) (node (node (lf 2214846487) (lf 14227767313) (lf 2214846487) (lf 2214846487)) (lf 4362543157) (lf 16040714443) (lf 110016824881924623227781164))) (node (node (node (lf 73735) (lf 1153060608667254972) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 128658162139236) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472891) (lf 999920078253801626)) (node (node (lf 5570224147) (lf 3178801) (lf 5570224147) (lf 5570224147)) (lf 3288703019) (lf 5033746499) (lf 15772475619)) (node (node (lf 119307280490633) (lf 15436128358) (lf 119307280490633) (lf 119307280490633)) (lf 1466419) (lf 129206509478091) (lf 136904835915945)) (node (node (lf 12819095703) (lf 92369177608216) (lf 12819095703) (lf 12819095703)) (lf 35737953443865) (lf 12470404363979179180050) (lf 62129856929871))) (node (node (node (lf 368645) (lf 3195139) (lf 368645) (lf 368645)) (lf 26940786663461) (lf 9298023808194401632412) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 3211591) (lf 46731190542357) (lf 46731190542357)) (lf 15906250925) (lf 13758931139) (lf 130307766132963)) (node (node (lf 120409073885339) (lf 12080021511) (lf 120409073885339) (lf 120409073885339)) (lf 1482805) (lf 5436448837) (lf 131407546245323)) (node (node (lf 864779649745649808) (lf 119858042454056) (lf 864779649745649808) (lf 864779649745649808)) (lf 1116998273120764056) (lf 120960776315076) (lf 131407344681134))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (lf 101716705222821) (lf 106115691405471) (lf 778319)) (node (node (lf 7822122132367603810436) (lf 3178861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4058562945784431853606) (lf 15503777987) (lf 56631493189671)) (node (node (lf 4093878293) (lf 917511) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 8707854109071898132676) (lf 62129722712141)) (node (node (lf 15235080355) (lf 138550545711156) (lf 15235080355) (lf 15235080355)) (lf 105015911276715) (lf 135254427353238) (lf 2023603)))) (node (node (node (node (lf 1597603) (lf 68726792364093) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 126458065109076) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 52232909905995)) (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (lf 102816082665643) (lf 141300197630113) (lf 6778806339)) (node (node (lf 3246879176145877762056) (lf 12080685108) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 91880723694654925561987088) (lf 1044953874766020804) (lf 57731273498665)) (node (node (lf 4228112411) (lf 15301640209) (lf 4228112411) (lf 4228112411)) (lf 4362543145) (lf 8781650092566125297862) (lf 139104127639757))) (node (node (node (lf 1122439) (lf 901214) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 128658296356966) (lf 6912598055) (lf 6912598055)) (lf 139100906021037) (lf 6241869909)) (node (node (lf 10403094675) (lf 3178813) (lf 10403094675) (lf 10403094675)) (lf 3288703013) (lf 13624713411) (lf 15772442787)) (node (node (lf 7969822190145161576596) (lf 1089648) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187603) (lf 120410416439491) (lf 15638241449)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 46734814781461) (lf 7584211023))) (node (node (node (lf 9887797121271134814212) (lf 3318163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3837174995301750325284) (lf 4362592315) (lf 121510733455517)) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488486564) (lf 125907840311491) (lf 125909316706469)) (node (node (lf 120409073868947) (lf 12885426183) (lf 120409073868947) (lf 120409073868947)) (lf 33538661720085) (lf 7315497029) (lf 131407411962059)) (node (node (lf 2885984291) (lf 11275206696) (lf 2885984291) (lf 2885984291)) (lf 34638710399019) (lf 990910679573102740) (lf 62129856716849))) (node (node (node (lf 385055) (lf 3260687) (lf 385055) (lf 385055)) (lf 128105521160357) (lf 105015844126878) (lf 14967070927)) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 13893165251) (lf 468430992672604198)) (node (node (lf 10805813403) (lf 16912449543) (lf 10805813403) (lf 10805813403)) (lf 846776247694688404) (lf 6376005711) (lf 59930565189677)) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 5973385241) (lf 2040055))))))
set_option maxRecDepth 524288 in
private def p2472829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a544d24857920a215a54ac0a901461ce427e852290b321642678a9495132a24041485f93521a744d687730f661c6c12a81ff0bf6252448780a70146026436686fd0df61f843f1823103ba12bc2ab857d057e0a245f48395131a083c1e288a3114a22a44c2885510b2217c5ec885310ce2344006804b09a6033c08d4be99292243c05380a301321bf437d87e1046212bc2ab857d05120e545f4885910ae21bc466800d00be134c19f80d10b620d8c0bd85c697d3252446b84ee97cf0ce41c64be58ea61d3c2aa852e97c71f0c5ca4463838a118c2444be181aa0d8a5efc7c30df92f76205848697b726341df899497b3252448780990202040c5544bd7875e0cec205836097ab0ffc4c84bd38e721c325e8c6730c692f3e436805e979b11744204bc98ce619d45e44bcb81b2171a5e4c63313392f1e4208bc588ba0ffa540c85515012f0e2108824978303641b148ff81061f3444088f111fd237648188dc88ab12fc2b284ea88a711540368452977f03140874b0788962c1a5dec56f0ad61ba25ddc2490e252ee65578546976f15c42754bb3975e1e8c3d28bb2976b1abc3764bb3952601cc5d8c44b10692ebe418883308922a4e3318a92975b111c1bd4bab89f61c325d4c6090bed2e9e3398ba58f6220fa5d1c4db0dd92e86121828e973f07ac1bc4b9d809a050a5cdc2310e2d2e663398690972f0b640394b9588ca21025c9c3c9102d2e4635b870c971f20ac3754b8d8ce62e1a40dc61710352e1e232884295d72e1c49a48c1920a2302573c6b10ff5220e4418ae712820ed459245818afe1602441cae71282247457580ff0056009c49e8883100224d43dc872115ee0e2437e8701107e1fb427686730b9217cc302892891070ea40138025023e220c421883f08d61ee43da8921126a24e45c5c34b152d2cd6015802716692e261a5843106f12e1e5798930970b207442548838056009c33986890b9a24a430285f490c7020c431888297071f7c34a4b81882e0f9a5afc7f90ed12c560af863a95cf2b9c30583950ffe20643a083a512312b9e3058ae695f31fc42e44ae7962a2be449287ff16c2247419c8ae695f32c542328af8962b182c57580ff0056009c58a8925109225145af893d0ffe2b142fb867309fa2da449a4b1588ca182c07f87ff16292d660af840695d72bac5ac4b7f888e20d2575c0ff0ffe17fc49e892915d62b1449a8b7d8ce62da25bdc74110312de633b884496ef139c3744b758f722dce34d86fa96e31a6c3dc871b0df92dbe3e5884096db13f43864b6b8cea2da63dc883e96cf0c1c04b4b658cee1a542c0c581107d2d8e3e4883e96c30f0c40b4ae78ffe00a40138ae7102d2d7e59a892896bb181c58e4b5b8ffe2b1257cc7ff10261cd457c893c96b3180c4a04aeb8bfe2baa5abc4e30bad2256481889496ab10242434b53908616244204b518106052c43d8897920a225a5a7c7850e362b225a6c45d10852d2e21e840096931f044204b478e7e1baa5a2c4e900e52d0e2088824968319fc2a1863a967f13742eb4b3d8f4a01ca59dc4f50bed2ce639b8b37879a205259ac64f0b992cce3e48b318cee20fa597c673107d2cb630388189657181c40b48478f96211a56bc02b004e2b5a594c3c310292c9e3058812964b00a40138b2386720d92590c3cd163f1d045804b1d8e822bf258dc67510852c6633985f4962f1a042fc4b158bea2c4e339884296231ec44204b0f8a8a18ea586c84916171d0440a4b0990f61f2c0414b07889201ca582c849102d2c0e1e68b018ffe2bfe305881895fb0f1c40c4afb8d461f0c37d4af9926a2bde3dc884095e71a6c5794af58f0a24c2579c02b00521b42578c641104922b648088ac95df0cec576c029004e0d92575c92915d313f456a4ae787860d9448e4ae58e5e204a571c79910652b86308881295bf1ec44234add89fa1c4a56dc87d11b3240446c4ad989da1bea56bc5ad0b912b5630285f695a7111c2554ad1900213f430585f6959f0cec20b8360959b0ce41cc8364959715c40394ac98d361b3a563c78b0f1a017a557c567155d2b1630385f485c70b8c14d4ac391ba240c4654ab98b362ae2560c2af0edd2afe34e87730e9d2af63fe87fa95771a743bd874c95730c2c04b44c7898e2ade35d8020956b055c0af815d156a008415182a900e614d404b4ab582ae057429c853f00e60a7c04b4ab38ad20b440394ab18ad218e2557c56910612ab61f9863495570a7c2014aa9847a08fc532ca6500192a9e06585c6954b07fc3774aa381960d92550c401153f06ec31a4a9d82be18d254dc47708012a6611c838a952f1adc3fd4a9590ae003253bc00d041a29da549c66100e52a462208a70951f0d441a98020951b1da43b782dd0ad201ca545c30703f92a2643d8a8780be2a1642c886e95071ecc37e4a8190a6003253fc6bd0a8a1db253ec76f14f71af435f802094f3003453bc05f10a6240c4364a758e4e1b3a539c8791206239a538c7a10f3e01ca537c34b08621002536c46b108129ae3c28a698842208a533c4fd0be113ce279853f099129960418857120a21ea531c87b0105298626084bf0ecd297e07885da94bb27bc39089f294b7287c3908a2294b3139c2eb4a57873a0e8c4f34a5594aa28ec521871b1499295652a8a350e4228e252ac71d0e4e2902529c02f017e06040b0808500e5) (q (ReplayFast.packedGroup 6 0x3fc05380a5152e20044d287b9156e210422e846b08ca26444ca8c9f086e26342508ca506720f2c60a838e993f029c052843d09420f046524ab7814e02941ca83a3073a26544c68447179a128254bc84d014e02940438085122625342f88a97072a0e8c1d383a9073a26544c48985131a111c08484a108fe2e241a582150ff613140104a9781fe309c32e89990bfa2adc1c6833710822bdc3da8a96956f03fc613865d1332029c052863d08ba11ac2328991132a10dc2508ca502122adc64f838e994b02144a68ca3821e2efc650c0c308012ade489894d02120f2c4c48239134a140455b8a8f0ff5327e489894d066e1fc419c83410b8e26344c880cb087a1fec1bf84c503e2008263cc7b31351309e63c899d109a26b433a8c93184d32761aa87fa9937210c436c0a7014a21b2612c7fd1849326633a8b86983f1ec460f4c978e6a206264ac7b90df5324e4008a6699230d2c5734c8f8e763222646caf7134930d605480a30e321c8461a8526991719d441f4c8989ce02a40518528990f1cc43744c85869e1fea641c6af04461ccc3764c818ee631f2569c0a7014a0f0c5694c7f93521dcc1b98c7d8d3a1b3a63dc7330dd121f643e808298f3018403286050cd531de235884298e718f46394c75803a057c5ff4c73935231c63ba882098df31ac5474c6d81fe0e32635c54514fe0ff431d4c55814a028c1e4861518a931a63b886ea9863105c4124b2b84720e3a560c7ff165521364268c31136a19cc31e8ac098cf20046134c65935a314e3c28820980702144a68125017a043a560c0a7014a210c5c3845d132a3044253484d986219cc04480850d0618ac316884d13621ffc60189ad18a6203c1e68087129a20fc4218c050f621ee423589a9134a264435b870f1582092a629c9ad1086314c22e846b18c729bc4c84c618fb21d9a62dc34b0801213604480850d0618b43158c31136a19cc31e8803109a316c2468493010e018c41f884310421ec423587711322100420187f906a21d9c1594c5f8152028c38c872b0a52317627389a098b730c44da86730c7a029c0528843104a316622e84090941315e05280a3072a0e741d4898d130a182462ac0f10289314e05380a500c6018441f8843180a1ec43dc845d1352269425086b70ede1164628c3f10ff52a5e4d48a97134930c66188089010a19743414c4f8f661a8c37d4c4d86720d82625c771106531160658c44989303ac1bf4c138c06304a623c3d501e20f6a622c4cb0bb5310e60b87fa9883082c5644c31986226b23b0c761080d2e4e3078b92987f2d342004c3d8ffe2c9a618cc1b00ca0184335862b186130ee5d2876698732e943b74c318ce630c261bc7710d9930d627e89a4986713bc56d80829863029c0528087129a2da44d2880109fa2e1c41f8843132a1ec43da845d08d626a44c886b7086e2b0438b870d094209d41254c2f8152028c616c4fd0e6a182c2934c2b81b20d92614c69b17e1309e5b489a4984b1cd44094c23969a129a610c6011795307e3dc87b5134a26a435b8766983b11844214c1b80ca01843384c1980c6244c0f78226982f006c00e86c0982b08e44c44ab7929a244c35c8ab69827072c3484c1188122092607c4ed0a41303618e87e29817070c34a4c0988c22102603c9ad180b1ed441f4c03970e26525ffc5490c752fe62308b1a97ef1b043fd4bf184721bf25f4c46507152e6605380a5010e021423f84a8952b0d041c6486d88ba11ac25384371321217e1c5825709092156339863286e718344d4860513320dcc4da877b10a7193c410437390be262410582090406182c5fb8605133226144d8872b131a26a42fd808900ca01844898a9501960dcc07b801d015602fc2a48bf31292243c04c8be9099e0034429885510da017c32881c70b8e16b44ce8b990c752fa634e86cd17d21dc431e8838952b26a430589b110be2624395820b0412080c302899917e626144c686c30bf601944898bff099613ac5f484ad0c7a2a545f88bf897ff182c42f898904162fdc302898d0d862ffc5fc844707b52fe6032806317f12ffe2fd885f1312082c4c6860b13621cac5fb89a913322fcc4c28203041207fc34e8089010a253403280610c7a19ac5ff8be90c56152426184cf152a2fc41bf87f7177e17e2600c77110712ffe4c28395131230045ff837e9803253448987f9069a0d3c01084c909da14044d282390dfd2fde42f8989041626340ff89a917ee26d43bd86050c1a26645f58409104f193c4134bf797ee18344c24bfb8b5e16c453c4bf790be262430589b1041626340ff86c313520ef45fb8bfb17ff1024223843d132a26445fec1cb08be121a5fdc06500c60e042e88bf98f5620e25f8c409088e2fc44ca4bf782221cac105898d040608240ff85fb13322fac2048447132a2fcc5f8894d1226032c54a837d095a2fd61a6834f00412fce34e877d09a21b325f8c3bd0396122c12d811e97d70184489837907020d3c07b4be98d3a1b342e685c50efa16bc54a4bdb8ef6208a54ac949121e026406780d714f1217e42f89a503fe26a405380a317d22fac1468231052626a454a8bda97df20ac1ff4a9581fe2fac36180651226200430284fd152a17e42758673098220fc3d8870c97b70e541c8838f08ca0ce45ed4bed8d3a1dcc39386cc97d71a7438c86cd0ee626b25f4c85f0996) (ReplayFast.packedGroup 6 0xa9c2014287943a26644958a230f7233ac5ba823109da0a1c28e884b1a0e10dc3b888bb065a345e41c8a931a1f322c50d4b85855e0ffa45dc28909423414680834b06a2100c166822c850f288c50e8965133224ac5c28a27086e22ec6828401061e0cac14387e30fd21dc43b985a11442148422a85f70be61fd40da87670b3a025a45dc7f7117534162008d01094122ee59d8a8e906f2874551860d009a050c0e888bb106d33e61a583fe917718340268143093e12044cb892914461ee434d82551a0e1e1c3c48ceb16ea08c411f84ed051207fc36884cb095e134c29088cf0b4224043f488bb063d2b1e3ff8b7a954709544b289971252258c4cc892b01fe3414361873f1a1627a419c8b01144a2a8c1ce838d071e11cc2388231047a33e44df8d11144e343c1878a23114b1ee43f187e90f1a1604041887b120a21bc4528ac7042203541b24d0f89460a2c20481ff06c133e639f810b0c1a01340848291051e0cac10b8097004213e467c4aa38e7e342c4f4833901fe2a8c4df839b071e08c46878a2312ca24ac3dc8ca319421284087830f03621f8c20087710ff2345a551cd0b13d21cfc306804d1a3228941ce8339071e08c4148828f093e07fc55181449a331ffc40c4d17951e344e26d86e89a1f102424b8d0e9a17088c5c44d0592ca28746828d0b1a22289c6898a229a2b06ac21a81d49a271ee46864d11886e129465081ab021d34363c287e310460c3c20484a29a17341450e810b009a20de41b8a271a16288a41bc04d0c1a25944cc892b086e128c252832b065a074c04b807309f216a429084d7176e15cc41b4d0b8f0a342a682cb1f1a0a34345114d0f86c207fc1454ca3835612646514d0d8f7234345c28a269a1b10dc4b289991256328408781b1037206ac41f84a10cea0cb450d8a930c6932861a98ca09a0b288c084804d0216287458f8999125634143fb8b85144e10dc1ff84011a161dc43b98839144206141538a9302c5342e3dc8d069a1313d42f84d05943a18346824d078d361b3c3f186fd03fe0c3c11882889a0b1ee4681c83f0ce617c42768b749a0306a40bf81d499ff13940394cfd852a2afa67dc541099133e626d852499ef054c2004cf589ca1ba2679c40707fe060c54647a98ee21faa3d3c7a700e21ea2678c31f0106331c45b4cef89de22dc46ac90311a933b636786d50d3e134a675c69b0f721bf2606c729181933a61a0846b07cd339e037806d0f55339632e883519c718d431982dd03062abc0394ce18d5e2b1627d871288f706dc0dd8ac488f311ec048847899bf195441281730d213376333866500e5336e33a8c1299b309fc13e852899af01bc038845099ab1c7437f4cd380661bb2668c2170dd52d9e0218b66999f00bc01985da999b181c2ec4ccb836e17e2664c69b0d3a28fa663c90310f1331625f8548998718445184cc1805e00cc2ee4cbd8f0a26b247dc90311f5323e19d8360991b1dec4104c73863a1faa62ac71b0d992fd6489894d17e9309e3088c8e956f0ff43fd4a7b8f6a2e52426cab71362182c4268c27156e26c453d87ff0bea19744cc8c55132a11944d68c2f19193156042894d011201944248ad3102e26341e783cd130a043c5df898901b22a5c3fd86b11342306e1058acc94f729ec55b89b100c20194303867094f726d431e8c1b18aa263453d8c7318622642639c63d184e2adc4d8884d0ffe17d42f880a7014a244c4a68a8f098612f431d85db07e60fe460184a11786265253dcc27156e26c44da884d0ffe17d462a8913129a32f408487fb14f631cc4d64cbd931a0ce43ff85f501fe02144a68985021e0e6c061838d011201946604c55984e306c55b89b1109a1ffc2fa8085129a31540878bbf0ffe17d4061808900ca32f4660c45d08d633044c84cbd8ffe32f42f84cc198ea101c3fd8cbf8eca18ea65ec7ff108226b43dc8cb7134a140460a4cbb909e205a649c605192532d622e8c6c986b1a8c3e18bf097ff03ac1bd4ab790da26b254bc01d01862ffa436ca970c0a021c0448999183630d43fa87f7100226943ec87b9196a26a44208c2708ba11ac2328991132a21b421b8829156d32d63dc87211292026448786a3180a1bf442081a70cee0e143f985af0b622aa261acc1b186a32d465b884099731d942034cb78f721ed44d286b7135132d63fc8c27010e018c489894d08ba11ac2328991132a10dc20083ff02be07ec53d82b2994b117405380a508d611944c88995086e12840968ca4986b30d43fd884d0bf22a5c042894d0c1a2efa659c46b071930d627e8c34996302140308caf818e058261ac999152e18f427a89a50e4213b43068985192a1fb46108c34995b03642e64cab8fbe1222654c801003a140408785f8993f1ec43b44a97909a2a5c64989a4986b263460ac913129a2fd43fd4a97993e2a5c4da8c35109a18f460a85f109da029c05287b9104a1c044208a6d081208e422e8465132226246528995194f0f2c2504c158de62a5c4da808701121fd43fb8c14993f2a5c4da884d010e02242fa87f50fee20044d28c158fb21ee4613863d18e22084412884114da26a43b8840908ba264455bc7670c5e100254bcc35184e21344a480a501460264487863d0cba26642fe8a970be617d42768801134a1ee437d87010fda1a944208b690b8e11cc33b80cb155204f40678984952f))) (q (ReplayFast.packedGroup 6 0x1eb267bc75d0c712a3e37486eb09b6085c5478cf7004121ee6a482871256259438c887b1a8e28941438a230e4e28746a7c6af1a9b20043fd4d4b84421baa6a4cd47144a296c1434d47879a0a1c38c8b009a231ff459c4d058812208a43dc7f90fee3442437cd2b0f8a020c43d890510de34143c1878100bd31a627d84f718d1351627286f09a8706d42004d4185820afc1b04d3f94e220ca69ec2a707fd331e66380829a6f0b441594d2b8caa346e21488249a0b208c4108429084e194c02f4d0385ea0bcc1c54cff88e633be33c884299d705e41b14c69812e2a3c634840090eb017c478887498df1fb43664c6982b20082625c77510452e463208a1a95b71ffc3078816956b19d460248d181fe0e3a452c65310410a1e1438a22898f19d450d4287850e0e541df89e906720f2c26388d1114a287c39c84fd10022b6c55a832b065a09b438987f90d6e1aec68d4ab59002266428e87f918dd22964528a230fee2b6c12a8287072a0f2c1df89e9098e0ce44cc88d1156a287439f851d0fea0c3c13b8c68956b1a6c5ba8ceb1a5608fc36684af156922964528a2295471a6c50e48a595b609541438395079a28941e583bf13d2131c19c8aa311a20ce44528cfe91a3102421b8a2710461e1450e873f1895229611f8481137e322c50d8d1712ca265c4948963133224ac4688a1d1766289c4528841061e0e24253851d037e2a3c2568b9091a3265c49489630d362dd467788d11a6e289a551c287072a0efc4f4833907962b6c2fd89651256340c50e873f189620fc33985f50be2328427a810f151e2a8a468c78510461b3421384af11a12b6e5428a1f0e72200456d4b91823a046402580cd10ce215e42b800c8a3b14742534ab58902265c4948d2b15921b3410688d18fc61f8418f8557117a134c43cc8f111a1131e2638a1d0e7e0a1c1e68493172221e43fa87f708020ffc4258965133224ac6458a1b156a20fc339863310522a4c16686ea90f30a1c1e68a25079626fc1df89e9072a131c50e873f17220ce412a89971252258c6828a1f0c0620fc42086790cee11c40418cff10f20e2448188650096046c0668aa90d4a1bec25c87f299ff0e3c38080ff09da33fa69dc6730bf1341639f84fd0d5e31be38982311a092e4669d8adb9722288a263c4c7050e0efc4f48339132e258c4008a1f0d3634f437e823f107e19e433b808315b631ba69ec4c71a77200469cca1f150b1ee451148b9863e017c54288b8898f131c5114c6f8d361bec3f984b909dd2d7e5af83fe919f240446744c798de0a1c1ca83cd077e27a424983390796120412a8965132e258c4958b911096322c50d8d37165e33bc50f84fd1a0a17e41188ca10e26043c26381b10c7533be675823f19de2dd269bcc8b143625944cc892b0ee21dcc5108d37054e2cbc5498633156a18d269bc3ff14fe2a3a5c8c7b10f721ed450f8a2109fa2e4269ac2e705ca0e2a637ca230e72287c14383bf13d2124c1e5848104aa25944cb8963125633ac5ba87b9047e13b46458a1b19de1dc43b98a21165e17e4650810f036231bc2004d33855a0ffa677c69b15921b343f187e1041a12bc18f85a319dd34c620483fe9a5f1024696c0cb06c5233648288cc9a571dc43c28a271a5310dc4194d278e82206a692c773144131a663487e29a4702fc0c080fa9a4307b41164d1f809a04ea68ec1f503e60ffa68dc2b307fd345632088209a232a3c27b870c9a1b0b341ff4aa383621002143c287143e13f439c880115461abc6858b010e261c344f48a2504621ec419c839d1a0b0e3c07f8cff965e17e2551c287143e13f439c8801154617e43398d051445328e25184a9086a06bc0ea4aa3954626644b28287143e1ce450e880109fa34541958a2319fe34445138d0d0f621ed46514d15894612a441b8d1495470a1c50f84fd0e7220045118aa30bf219cc682cb2f180a1ec4651cb9114412a8e651849706560a1c50f88010e7213f44b280ff1546289467f89bf0752328408781b108021fe419b871304620e3a67fc96513321834026810b0a4e025c2c785f099470a1c50f88010e7213f44b28999106e328c57f884b1002266421b8d050ff21c345d385f8994726644b28287143e20dc551884b086e328c2504aa390021ce457f483790021ce427e860d009a0a4429382470bee17c4085858f012d0a1e12a89971252258c4cc892b15460a1c361873f1a162c044f48a2506720e7441b8c4b09461294187832d14461ee43f187e90ee2168467f89bf114a20cc51348a5873a1ee468b8339108211cc23888a49a2f08f435386fc99ff1cfc306804d03a633fc2944c4b933224ac2048437086a10cc1b08a2700e607fc27288230ee21bc241bc73f160226644958837061e0cb424b8a230f721f8c3b88d17109520de39f8d0b13d20ce45808a25073a20dc5118b0112ca2664495884b086e341425087f90fee2a3c68084db09ea132420186e90bf21d743398c05144120de306804d0282050c065849f06ca07fc1494287943a0a1c51187b91a1a289c21b84a3061e312c3f1451d9a021002143c83715462c7c143851d1445341e33a8a738f8620fa45dc5a714e6020a28eca1d0d36266449587b919d608c428e830f065a125c3f187710f0a345c513451d943a2664495828b03fe1b3c3b987851442289c21b8d0509420d2c1a88d01045a) (q (ReplayFast.packedGroup 6 0xe9c4db4d9f98ee281a6cec4d90bb9366e04a85951b331dbc4b282b09b2f16642ca84c89b2b011402085f697bf1a8c5ef4d8d98ee36326c9c7b30e9936460da81609b1f1dec3664d8d970e27e26c5c90511ea362634e86cc9aef35dc523877b1471334e0188cd29b0f00c4017837c9b0b1afc6c1c34d0ff5360635e87fa9aff1ae43864d7d8e521cb451d4d7b869a1fec0f883789af30dec1c0834d045135de3ba8785146d35d64a189b100e535ce35e86bf004135c62ed818f0bad35be19782d705961da26b6c4bf09ba2dd24c0c01b069e26026b5cc3110421e144f64d698e1e143438b4d2180de0582685c031005e0e0263fc04500861c5a5bac76712ca1eba4b0c1ed12c12606075897d86fa0dec16c822892f3184464b497586760eac105836092e3117c1cf848492db18444b4c73b103125963b382d10edd2586166822692bb0d0422f839f153125663938c7e92a31c6c5ba494d8e3a2bca010c93f0041252e4958950928f249c4a64913928e252a484c9431211241649d89049207247c4814901922e240247ec93711f923d649988f491e7246c47948f1924623c2477c92f11dd025e489809691db244c47648eb922223aa01fc02d007d00d648580349193008c464495580623482486c2f91a15013e016804e8093026c024404b8136012a024c0370091012e01b804a812f243404b40198032025a00bc017012d005600a8096804325e4010495192ca00824a6c9610041252e4c08020921325f4010490592ea0082481c959004124064a8802091fb25c401048f592da0082479c955004123c64ae802091df25a401048ed929a0082475c94b0041023604680208117022c0104045808a0082021c043004100fe01f8020806b00d401048c992120082047c08f00410106020802080bf232402f400d91920032435c8c910d5020e478808291c723c4471487391fa21ca430c8fd10c1217647e885c90b7240442d48a79202229a448c90111212226480888890d3240443446ad920a1ab243fc90510fd237e48288de916324144584887920a221a43bc90310ed22be48188ae911b240c44646ad91e61ab2440c8f50d5916de47785b690ff23b42db487791d616da041c881010521ce43f808280bf21dc02f487190e2017a430c87300bd0036430800c90bb2174006485b90b60032554c03b1551310e0638c42995300646544cd58d363352693c3d11a4d2cde39e8b3696970d2c5a54c418e3e31025ddc6bb1775359e1ce8b24820b00e40824323813e0c8a190c09f06410c9604f8324839b02740e640df804e037a18fc09f063d083e014820e842300a4108424180760902277c03d09dd13c601e84f089ab00ac26a44d38056134a024c0250091169e05085a68097009402540dd804e03726afc73b160134861668d2088f71ffc23d4d29909234a26a8c3c31711342e0538d50977f0efc6854ad390922b4a5dbc033176d2ba60208bbe8b5720045744335815216aa07ac02f01e903e601780f881ef00bc07b40fb805e03ea197c0a7065d0cce053833285c7029c19a41d9814a0762027c03f009d0ade15b82e283ab02940ea4ab9808a2ae2087c041021d094602182508497010c12540fd805e03f2198c0a7066108be018822e83af02940eb424f8086093a129c04304a50936021824c89d700cc275422d806208b2114c031045108ae018822a844f00c41134d01814a3402691c02f1a4533162b28cc488ab00cc22a4d538e7a20626a8c2cb066135260e583ad090d351e0c8867100e2116a670ca2119471ed44204c698a8618ca59ccaf7143d2a3e2d4852094fb19fc31942878a061c5a136ca2304da25944cc847508ee025c1438bcc90f7087c03942878f621ed4510845d12ca24ac4218675050d20de2a186b70f9e1d9a28ec6b70e2d0a1e50d854316820fec0af8a7c84df19e4678426d9a922004136851d08662664495843500e63524143871910f6287427e84e50d5e1c4c1378267106d21ee5118d471a920a1c3938b39144914766a38d49050e3444512851d0e13354c50e451d9a9209b42198999125610d4039887b050e1c6435784e50a3a2a3c3848bb5177a09f42914a8f89fa1394357871304d209cc41bc6f10ade148a28ecd491002351c2548d4904da10d44b2899909fa20dc0ea8ca304ef06ac2fc426d925626644b282870e3221ec6a48d471abe14746888a2514461c9c50e86af04ee09b4196832b18d21fdc5478d5108021e8c41a8bb3030a19aa634cce118d22b8c3eb451d8a3a288a6b2c8011ac713f42fc451d9a8e266414387191a923444512887b12ca24ac393851c9abf21ec6a48d47094a128c19582870e3234445128a230e4e28741968d5f100231a26afc999125620cc41a8bb30f46062c3354c6992ca26644958c689a8f357c21b8d471095354e3938a2298d331a46a8c6af151e35443ce87590f361f3c6a984029ac311c44204d518d5e2a3c6a88bb498d31abc10b826718d21c4a6afcd47144a0a1c5118727143a3524357871912ca2664495884b151e1e643d187a5105228840398c050ce619d450d81570c69357602681449ab72cbc319451d943a128c1e5851d0ff2128c1e584a71a0214742018351060a2a3c3ac8d36951f1ba43758a8f09ca08840394d598eb21baa6abc6af16d935563b8882296db20045b64d53812e053c0394d5189ca) (ReplayFast.packedGroup 6 0x4240b0863b0b26130c2a48d9514e2393e35f82a50ed1393641f8e1b1c93246c4c489df0f6a3922725c4131236262419d820d057227641f28bb308c2274a724cdc913b9390619d8415180f036c1b14b5181662d446038e409c8f006400a80429c8331dc672c673067629b441e89e314a20ecc513838b0472339271bc74f0aaa1d4a700c6ed0dd207ac7004e338d621e743774ddb89ce1772672cc931489301e6038ce51449375e3c385a50fc1374e34e87c71bb533964ea83b312c6265c49589991c6619cc33c867719c62a4c0b48a0b08922ecc4198a1d0ee21e84105872b1c6d05a619d8461081605a2603c65d1982374c60383b3075626c450b8dd719c619cc7214c079ba6197441a883105ba102466083dd180e19cc67286350c6601940448a531c8a17744d087991989301e6e9865d106a10244188cc107ba210c2308e411c8a391c5d98799180e26a2723c65d198226846e58a37180a28e2722c20b191d390e6028a4c9aeb1dc426585730daa1cac6ba4e418cba20d441882dd0ee233044ca845119c6060c0c686390bba16542658cc50f32283c6d48e3f84161b52718c44b160e2abc2b986391c6217726e9c65d198226246718673108611844e98dcb1ba627725a8c0b316a2289c4f18e3998ee19cc5ad80ff1c7138f65278e25148938e61cc833b1965326e52787b914892d4664d89d51c7638e2444c2ef16a105a61b183e7090a352424380af02d20c4406f888910f938ee3ff83950762205c30789be9c7326644958e330ce6338c33186611c7229c4510857d144538e64958999106610245838a0b08c2121418e8a2299c720d467188309c6f31f45104e339256266460e8a0b144630145108dc991aa19843318dc899370f7432e883510620b747198065199a326c5298bd09c6b16546624e338cba20d441882dd19823394715818d00e62abc31c8e31817e3642715c65d1999326e16e8cc10c0e33342eb818d0ae6114464d8072816702cc62f89ea9c3f1cc45da4ded8d4a1a9c532457d8f6a29b2059c33b0166386470f8c770cea19e433b8a1b125a259c4cd8a330afa17f45148ded14c621f4663889d1c561fcc7168e2f125e17142e384b501b6034c543885b0aae078c34b8bd7039938be328864d150d38b61d98dfb867637ea715ca1b0bfa266c4b3892d07660cec2d785b110b608045eb8365191e036c06c85bd0826073454386970b4a28ba2bec3b30bfa200c19d820b0e5615f4714c3651c4f1fb42df86d09c4707ac1254e1f98ee19d450d8a311c3e388a712c7b914d937b623688410f621f1c6f68a2c97f708041038bfa9c3f1ffc33a833b1c4a27043078817079e387a712c20b076230aa711ca291c431ffc3058df69c3b16bc2d88a809797283c3978a10925f17fc5e540b38166247c4c689f713d619d449789f11b96375660e89e69aaf383c3f9899d8b6a216a497c6751ba902ce6ab80b3125e38723cac79500be23e2497c92f18be28a2497cc770cea24bc4ce8a33145a372c70fc9751419387605989e31312246c4eb89dd0cea372c70dcc1d13a502ce0598e1998be275a059cd570165317e33a8c7681670cec0598c5f0cea28a4518869d0416181c3ff8e15102e1c641ca8c449c2f324c5154e158c0e1ffc4094c5f8166301441f87c30c0a29346128a4090ef268c4b78a8881670cec2dc83b318be19d4514892d13361a74105872b0fe61b3c368836106ca02cc3be877f0966105443b8bce98bf181470a87190e561c9462f8a35192616ac6f281b90d721aec34188f51b5a04240274e158c0a0ecc19d8c0514721a74709c20b188b1b4462283649aaf355c3398675125e26745198bb9145a324c5158e118f8629b2707c6a91c1b16cc3f94e0b839a1a5a11bc237046a2992704c6090bad355e6ab8dfd1c0f291441f8e058f72293a6fec7310d5e20fc3d88b6c9bcb324c2d58b6d0b3a06e43414d579bfa20fc3d88d571bc9380e37686e91c030b6c1134dff863a12126fec7311bc937ee209820706c12ee63cc8bb919ba20c26fcc7ff1bef1cec4094bb98f4a1ac441982d9059e1bbc3b4876d09c2165c5dc4df5881220ea6f2c843107e11846f28c050f8629026f6c6b10f321d9c4188833155e37b26f9ca73144137c62358db29bdf1ac43cc883110661ba42b88ded832219aa6f5c63f0b8d37a61888a889bcf11ac54c4de59bca1ee45238a15135a24fc6e54de5926e26945088dcb147d378e357872f0ffa1c326f0c6af0dd1377e3578b769bbb0c4c3f44ddb8d9e298c3be8a869bb311bc2368a889baf250c4d88dcb1491375660289f29ba730144ef4dd1911221c26e7c0b50c513736050809d0d29372e46a86670cca37265388b071065371e4ce8019002a005c477457d925a259c4cd89d71462082c1d98dbe801b135400688d289e312ec2be85c70b8a034c2ab84f09b8b0cec3f948d5906220d42258a7089e3135446588d515021a9c2784dc3912221f26e0c1cd10c222823efc7df0b4d36fe19d87f306ca323c34f86a101b6034c2098a81179e36f63268dbb89a217126dcc69116ca19345444db79b6e0ee41d789ce9b6f274c1d989e69b6b0e9c1ce89ce92eb102c4ba4db386820e2a6d8c2a10ed536be3208a309b5b163c2cc85269b57365426285f69b53274c3948a149b4f0abc6794da58b4a168c5444da381e611141bd4da18752)))) (q (q (ReplayFast.packedGroup 6 0x298a059c3dd0166112448f898d13ee0c444f4865d19c619cc6ea865d106220d47188ce286230c444fa846b1d0d3a2e3fe87169d131a744f84e879082182c6128e8593e61ee44f74e8193e21ed44f94e638f6229b261ec83510661e945494a958d5e1baa188c9f71316255c48e89cf0bfa3a04731872b1082210c2c486730cf230f44f38db71d0a080c10480d106221f2c24489ef10022a540e589b881a317f46638a631c5e39b42e385c509a2133c5e780d110ad3a164c58957123a39bc6638a6310ca3a144dc81cb090e103c2068e6b019e389c42c4e8582222a54024880104c208e44f74c3d939e3a044fb872b1082263448f8c3d0f8e37244f84c3d908619e461e4b5190821ec41a0838b047208c45a889ee952b18342fa80ff15293a0e056838c9cc7263448f89cf13da2ecc4f38db71082210c3398e6310661024242831d13e53a064fb898d123e11bc236846113ce2ecc4f6872b187939fe1048e7b8bfa331c5318e2f1cf639f673685c69cf7035c0678e4b979e133442b4c3d931a247c5d989ed1316255c30c8baf1b921dc44f989f10d3a1ed45f68bf30e9a301426785830a5e237c5314b5189fa1c5a42cc9750fe61b441a3885892eb1a8434f8856889302cc5a8844913c625d44e68e4b187a294273cce2f125e39b62d785b110ad394630585f4987b3944235820b147a39b461e4e778d621baa736c72f149e2bdc5224e518762036419d83649c9b331c531887d10b62f3c71784cc9c9703641d889b312fe0cec30c836508d60d7a6dcc1f3056125d64f1839913c618646dc8a511c9628644ba8a3d0ffe183c409872f12ba2912725c61913c636e456d8a509bef03fc58c4db9936625fc6dc8a1908c236fe1af8bd69b7325144d9848112fe04447268acd9bf63904100835f1ca211bc236883d1b7111265a884490165217e2058d488b7f185c6fb4449889216fc42f8db513c1217e1cc85be8da7183427e85f68b7f112430c885f090216fc3698acd1cda392c6df8e4d88d609726dcc5fd1c9a07346dc425d867617f41b280d901a637ec7208aed1082210c33c86771cee2ec46638a6310ca227445b8bcf112e38bc0e6814b0d2e0fac2d281e500920c8c12e4e7785d20bbc179825d07d6052c44c8869009139b619d8aed0e5639cc736803700760982739c09b013e0992566c46b15990a5e14b83e8959b1b4c19d8843108219e433b8e73159939d64008a430f722932739c9af12f6034c06c8dc29cdf0ba4179825e91030bbc54446d389020cec30c80290416080410386d30bfa39047258dbf1ca20d7c41e846f08da36e472681cd01b22ec42c08b630f8a1a3c3268bfb10ea1fcc2e484b511012ec62fe8bb09b7f242c4a48bb312d50d7e2fe88430cee19e44208e41040200a419d8dbf040e08041058029067619347178bfb10ea298c3f987c70f960bbc44084b507ca0d7c2e44e4b922202645d9899e9b7f39a46df85af0b8a392625a87f29b7f217442d889b10fa052c73746d3928626c45d98a3a8b7f0cec4c389891232246c4a989e1176617f44ec8e4906ca36fc3f685bf0da61dc45d74e499312246c5d989d912a624644c38e4b040a39247284e6f85de0faa735ccc714c62f3c71784d10b9939462fe8e41107e210433c867708da2ec6663887d14c62f3c71784cd1cd2216a42fc4490c322ec472886730cf219dc42f8a17132a264c4af89250bfa29b441e8e6d1cc639aa736c5fd0676082c3958e291b7d39ae720833b106620c4204863d07ce0f944448e698b62034c2e344cd8b5e13342e2485f8816323c5d884610676102c42f4e5d86760d8c069897b135e370e1c68d031b860412729c60d0be9394619d884308de11b42308a17132a264c4af89250bfa39046fd8db91c9a073406c8e6906c6394c20488349c9b227444f8cc71c5e2f2e2c0868e97630cec30c898712a6274c230840b1082210c33c86771c820d8c1f383e501a62222224ce4d073239341ee8a6d08922f2c63b86731cba2ec442689ad0ffe32dc31a8cb10ff52ec619d83dd176239cc41a4bb197622b6c615891697632ec46158a930cc21ec473587b50cc22a4c5388e51138d397619d8e5c97973934536844906760f747378c770ce620f473a8bcb106a10241f381470c692f2e3d883dd0cc2198c5e5840b090a0c7449f8e6d152539d64198e738812323a736cd491cd939963058c249797249c5388e5e889307fc1058bcb1cca20cc4188449109a2a4c01989330de21cbc49f87b9126d2f2e10583dd18ee19cc7378e63179539be0308063109a114441a4e639cce398c3d28a9319c5398e7338ce30cc6398a5e5c20b03fe0f74419883119ae198c2288e6f141e2f2c3758a150d5e39c63dc8a109cdf20f433988331062198c42684090f620cec1ee836301b239b66ff8e6b80d239444e44e69906610245e04bcb97961ee450a4e659cce39944d08799135a1ed44d44e6792661e6449d87b5127d39965d88bb31cc729c4730ca390f6a28da72fca130f6a28525d8c6631761397641988310812112442683631526036472dc91715b70f3c56d4e598c2e309272bc60b0a5139563f187e106263692729c7710cc6249c5498a710f4a284c50a8a0f0d3a082c39486ce9c9b262448d8e4d0ce6338c54986630cc20f7453687b1107a39244e9840b1ca235244db4e518ffe183c2fa85f10216) (q (ReplayFast.packedGroup 6 0xbbc51787b91c2d0bbe1da867306760f7430282ee82d319cc03e81690d5a278c1d98c93148a11ac443c2391b651ab62fd86750ce60cec1ee86ad13ae36d417746ad876619cc19d83dd05de324c6f38a2a85df197466085d70bb218d431980cb030202fc0b084bf0aca0d8c049808508121524538883882d301f4059884b02d218f433b86790cea0cec17789671336275c4e08609076617642358a6d0196370c1c6838b06ca340c0038009016e08e41058a63145e1fcc3da86ac85df18f4339833b07ba18d43198147110e0ecc17789830c12175c2ec8ce90aca032c529840906ca20e410587a5133d221e3398635028e18cc66083dd131226dc30485d70bb233a425f856501de039420481611072024c538854885df0cec1d98aef076637ec71686730c7a18d40a386770cf216e419d846b10820fac1778a63110e22c444487b5053a001c10080df06c937ee19d8dfa82d319dc33c867506763acc0b4896713ae0ecc2358a6d1b860e346d98d03000e002405680b70472298c73a8a2e82d319cc19d816913c627341d9860908d636cc1c6823901fe291440085f482d33acc339865d0c6a051c33b8679067605a448c89531b6a29b46818ce910e6102c20a84131142382c4ef416986760ecc0b48aef807200ec1c7416987662bbc71686770cf219cc2dc833b02d211ac42083e707d6105417788731142382c444cdb319261a1611c8a40852f1cc45b6425d86760d8c1f383e501a60684444407d852e31dc33a86790cee24b44b3899b13ae286c51885fd00fa38b4750825d08da118456088731c5e22840e68a2f1b4a1a5a14bc2970d0a31da72ec799107137ee20a8cea8d0b18f419d86730d0a275431a814712a624644c386770cf211ac420889d87d60f9c15d82ef1c5e298a342c6870cee19e4339863d067622741d88685144e24a44cb8963144a38b431a814706be288c3968dfb10820fac57b87b10f6a1f0414a8a1f1442298c35b88b1150e1da414e855d0f3208040f486d1143937ee41e8ac10fc236fe2b08a868d0b0ec4342868901b236fc04d811e9b7f0ec433b86790c3201f44a0897b1d3e210452687c114c637ec717489d8cee19e4339863d067622744cb8963144a0ecc7168635028e288c2358a6d1b66340c1f587b50466298c458829c913b186419d889d135e260c1d9846b071a36cc07f823913461b4e40086d2913b19dc33c8dbf128225ec235839914da39742098e2f14c61f04526429798ee0cec33c8677052e261c48c895313c227542fe8db508d629b47348dc31b66340c06c892f14c60d940ee8e6c852f19dc33c8619067622741d88297132e258c5128e2d08d629b41af838d1b66340c080823314c6288c44b88b10f6a052c14e83ea852f18642ff8eb300fa29442358a6d149a1f0414b407d8cee19e4755846d00f9227633b8679067622744cb8963144a0ecc2358a6d1b860e346d98d03000e002405680b70472298c5118e7586ca1fcc3da820b0d59227644e80a1013a26bc2fe8696913b19dc33c86730c3236fc4a0897b08d60e645368e5d081610542098e75149a1ee43e08a43198e369444e81cd0d2e17ec5334dbf867611ac12e803900760e4a12ec3b315de36fc12e4eb584020d925f0c7990ddd0d7e19d841517c10a5e33986190bfe3acc03e8941128626c44bd86790cee298c14b897b076217fc06c8eb314c6250419d8365040239e203ec0d9076219dc33c833b1d5601f41af83649d67028404e8696852f0cec15a8413152624bc31a8e6d028e0a5a755c0d90bfe0ec419d8e2d15de0d941008e7b007200dc08d4acd84621c0212ec3b3159a0972750c3b31c81382e6d28e0a9d3f20f45364e198832208c15e83e49bbb1f046ee4ac188de11b453140b3958202cc75089e91d56386463b863d0ce63a7a758c0ff072a32ce1a08cb29d5311847544e199c3231da755cac11d5602ca757c84308da11bc41288210d1e112420c855b15113ab63098a589d5727d475089e918ee273c3398db5068211ac6498a9913dd3aa620881cb090d3a862358ea110853a9e4c680150032005c4814ea18c9e3866412841b0832208423588410cee19e44c58957123a38643e089f29c33298c543878b13e52b065608e1907323a825c8c64f17213a865608ea11c313a962738bb49d432b04059846b163638c6496899b1c6137560c581449a5b11ac58d8bcb143506760ce80b502952b066ea80b308d634b44ea8ac11d413a8e00b88f295830e546da8ac113c13a8642186770cf234ac4a98919130e220620b8c311046194c4404e9f8ffe181c70a85d71d3b141c2f848818676323c1f28841058e2202696c3991a593a6e05780de9c77005c4844d2d9c76392c618863d0676105c6968ccc9c971864618863d1c9638c46b389409d33169c34a4e3b9d2a38ec74bcd2b1086258c4cb89290cee19e461886531bf62a1c53188410676105c17783e49ba3374406f4e95932e24a430c8a25076638c619d8417186234ac1f388430ca619e47184e8f950e3a3c5314e938f86290a748c0cb0bb13a3e33b84490b02194c6e086948e8f1d1c14e4883804e0094441811a9d1b139c3784e8789ce176a725c33b082e265c722899f06c6032c6ed4e31867637ec1b18861015e226c0a545b7800e002c2db4dd581662f2e3278c308e971d2c14e44498cee2f2a188ccc71c96) (ReplayFast.packedGroup 6 0x396e3398c7698370d2c23589229237306c48f800f0022004c72d8d0b1236251c223891308123da47b8892a9237396c24080130022003c0108f7b12361d047c44f7b9836247c72d8d0b0696248c22f8409073e37fa72dc60b1d2a3e0c60d891f0786249c0098011001e0f1c479834b1246117c1ca83371531306e0098011001e306c4898e5b10923e3c48b860f1ef6019c017802d1ef93e4634f86a115013e3e3058e951ed224ac06c800f0022004c60d89131cb6212449383ad066e1cec3a08f8d926623cc7c5c20b06c93e26034802d00620a3c14982fb0661396e3fb8b270e32003c00880130fee182c39d87410e6a205c49988f311fa008410583951ed224ac19b836501b2396c493831d1f0308e412f4c1b802600440078c1b0e761cd47c04f8795d217da7c2c7b90fc53e067c080209eff3dfc0104c1b8fee306c1ca8afe98371fe466989331ed224ac3fb833700260044007860b1032306c06c891707a20f3c4798927041610841b04c1b802600440078f85183623ca7c2c337079a249c210836292e30c744b84f838e6a24da7c0c9331eff3cf447e4f7d828a05040d581d69ef7203c74ac033005a01ac2928e950a513de611c88f29eef1cd43874f759e7a008253cc4d1099e29e27b9c7710f0a1bbc4994f718c9e20927b7c1d703523d9c31a4d998f9e36627b6c5950c713dae008800f088e10dc1aa4f698c0e333a7b3c1af03ad31f61068c7c9ecb1e743cd80729ec70f247b0c0f106f53d7e204837e9ebb11342278072959720cc418844d089e2b2a5cbc83310621bac0c88b969eb716b431f892e9eb3055c31c4f5785a210127aac7f70802101c167845a9ea7100416784069ea3316c20283031a6d3d3e11186ea9e9b1ca46c44f4b8fde0d827a4c55109a53d1e111879d0f360de41be818d00e529de1028a769e8b109c7a1c79110453d06350833d0fe53cf634d871b0f723cf437d4f3f807a3cfa79ec7b9107e161c01e88411e7a069c38d869b0f0a3bfc43188db0d9a161c25784ee9e7f2a1c7994f3d85e22dc279dc7f3071a0e2c352810102062aa279cc3c117113cde0d8810e9e6b1ae435d89049e67161c798c1a714c53cbe1c682f1071d3cb6066833f06c52d162ec85db03222d12795c73f009a1492541c6a3150536663fc8d989e53138c7664f27802e00640204f258cf62d8a722c3b31c893c8e51a8a73146d3c8601780330bbd3c7e26585d69e3b19ec41f4f1b8b5a188a748c20b1d220d9278cc3e51e2f077c15c829c9e2b1c9c4ec41e383c60842789c0d902353c4616a832e9e1f1e143f04f0d8c92192c6ec4f0b88c22bda784caf714553c163948f0490b3040442c4ae58ffa2b92783c7c310813c161058c809e0720fc60287b9147d3c0601b803b12d6082c1304eff8142027c3f44efd88da2d2259ec7a316793bee739820b133d3be660e8a149def1a743f94ef589a21e1c71f4ef38ee61b32778c6430b893bbe5888b6c9d530edc7544ee79db601f44f98c770ce63b9a776cee31dd22f3c775c6530f162082774c65508362092773c7ff0c1617c427e8ed69dcb233c4384ee388323b863c68822852f1abc58882969dbf1e0c4114115822a098a76ec3b70396122244ec5fd06820e346e185b1015a02d444e85c69db701f44fa8b519b6a01f44e789f318ee29b441e87b50f7227c44f786b710022d4211ac6a7046a1bf276cc6b70f321cc474fce9f0ed13b5e71289ee9bbf1cc46ef4ed58d1e066c34b4ed38b4a157c3f04ed18b5a1712767c4e71d9b18142eb4ecb815a041274bc6090bb11d1e32e85d883d307a43a34e398c2e25a270dc78b0fc101f670d8e3900fa2f2c4ea407d9c7201f423589df12a6261c19d884316a6210433986790f821ed43dc87ff0c0e17c45ad887d13ba276c28080ff115a1adc3fd80c511e6076c12083929c73386c71c846b17960e6474b4ec98e761baa763c3b117813af60508da49d6f1fb43684e1b80fa02cc75b89e3130e254c42489d308c2102c75e89d51c3619d433b83971c8209744204ebd80fa3adc4f183dd1d7a19cc33a89d70cba181c5ad86350bb206c4061816901de058275eceb7016601f44f18e1b9092386a75bc07d016638e475b8ebc9d8b183c68c4ebf879e325e3fe8c969d7b293c23588410f621ed43dc8a4b148a1adc75dc73516d93ade4248ebf1d6e3af475d4c978c2e325a761ce6d0fe53afe7618c770ce63af43ff8a6d0f723afa761c619144625dc4d58a1508c2102c1d5884310823b065a98e4104b93afe5088a678c16299a75ec46108160eac6ff4ebb87ba283475cc6751b193ade5178bf914293aae1e989789d2b163419a4e399c7201f2725c4ed099125e63fe89789c63184452c4919999a05a431a48898b261522440c8890c6501f603e888113c20e6448c8bcb144924664f08e4b1b5e30c2440cdb500fa38c44a98919130e11ac4218b530cf234ac4404e3180fa2f2c718846b16363a5450d4e3180fa31dc33a8e4b08d638c2725c5b908d6392a750c6ef12c21db274fc9610dd539d6457829c9c5b292434e8a3a9c17118442f4ce58d7e1fea577c409180101f603e8c7694a71abc14b48a182d218e2444c1b50c711ab60e6887311410bbe34a85590d2105a60c080bf01e901f603e867302d211ac4208a4d0f72324c521416980fa16e467281690cea19cc03e846b1082))) (q (q (ReplayFast.packedGroup 6 0xce448580230fe63d0434f8a810202033405d406985ee3ea40344ee1884e3b82761c47302060e32034c06905ed01ae35886ee80d3004c008800f0042314c499881d00d200cc03580310e7e1bc43d686b10dd90bde12a80b30026004400789131d860bdc48045c382e6169c34b42f7801e004400983dd09020bdc2e14fc3806600bc7d34fbf8cea210c311845d028e100217bc603073a0ce4488802301b22f041b282c51f7e0bdc328864d1f750bde67f82c508920bdc43288bf1f82071c2164fc18096047a17bc9111216008c70e8cc703ba077c2388d351a060bda7dfc0d90c0224440118c210b9205ec2ae8fbb885a3ec643088c49d870f2c017802d1d863dee30681409d870f2c0598437073a0ce41b5806900ce00cc0168011001e00c407f838d071e1174118840107fe0a240d882f902c60acc04b867f0a8618cc31e865d125617f476181bf02521a5c2d084f90a413b0e017802d124718340a240b392463eec0598ec3122e004c008800f1212244c7d88903073a3dec44ec46b1222242c0118b7910822d4c44e4f7b8022003c0098fb112060e742358341005e00b44a5807d07960e3407f860902813b0e0098011001e244c7618f7b12953b0e00780110026244c7d880130022003c484890308d600cc018802115ee3b0c773893712661ccc5da4ec381b20ea423583411222242c011836518ee21045a9838d071607740d28d030202298c4ba8ec29ef700cc01780130022003c7bd8c769f7b3da44a540b38c16004400780131f76244c7d8884912461ffc40b83cd01653c8632b88208b8317ec0098011001e18f42e08f2112953eee49180130022003c7dd89031f5230c27ddc92308d60d041b58911121600bc011803106fa0dfc1ca8409104a3ba470c83e519fe2d4c1c58653179e0bac6634fb9896214ba7dbc861118a10aa7dacbb5126d3ece31988ee9f630dac01780311f37111c1bf4f9388620ffa7b7c6a30fe5342e39f86ec99df0bfc1974b7988de33ba56fc3b51781246e3df8b7886d72b7c19b80130022003c48d836b071a03fc3fb85f90042342c3dc8f929ed712240b984849a170dac4204cd38fd2120c34b436b80260044007847108ca11ac239894711e20d2c48185c300260044007891b1ede00843fc8911121600cc0188cd30f7e298c663836b1266399c377436b80260044007836b00420cdc488890b0046342c4ba87890f0e1fcc5e78e6d01b608141b24cd39f6218f40098011001e246c6698021066e1fe4488890b0066008c0188f6b0dde24cc7cd84491bae298c6638d0b0f123e6406d8bce9ed7004c008800f107e3ec47b78f6b19a600843fc8911121600cc018877110521f842bf8a631a1624cc3768ae31ef324ec0098011001e3de27d8cf6f1ed6004c008800f004224444858cc1107224ac3b88fb11a16298c598c7bf16613ec67b780130022003c66987f9006600c449986ed1cba24ec7bccf790e622f7c47e4d0b86d6334c19b890b00463ec256fc0130022003c7b780210ff219cc602890515be3ecc4148d0b18753ece7b780110026003c5c689471ed619cc0108c05120a0dac66983371222242c0118cc1125620e472e877112662c4c238846b08e623c41a58903107e1efc5318fb192ea1fcc36782051cd92b7e3398843002600440078f6f0ce60084602890515be1e64499877106d6334c19b89111216008c238846b08e623c41a58903165e1efc531887d12ea1fcc36786cd0966081442d4adf802600440078673004230144828f6f0ff220cc4188f6b1a16249c3b3846515bd342e009806b0b2a18ac2a3491b9ede004c008800f123624241ca8fb1073a251c48f8f6b1a153dbe0098011001e3dbc4894f73848e0cac1864f6f9ee63ea44104c1b882e208a1b5c0130022003c48d890906d60e541d1839d128e247c68584091ed6244c7b9882286d7004c008800f1836040448b836b199f252c24ec609199d0dae60d8101122e02b405b80ff093a004c008800f066e019c017802d1f36171c31e863f0c9e23bc489883508123dac1b18f6f123e0dac09d4c1b8026004400785c3093a0cdc7cd838d1f6639a460d891e9f67004c008800f0c7a193c48988351ed63e5623289269ef3004c008800f0e621cfc7bc88fc99a7004c008800f0042246c48487f90e321c9c6694f738026004400780210ff200cc0188f72893b004c008800f1236242442588511ed612741ca839d1a16247a24ec0130022003c24e85c39f2a252a24ecf9b00260044007891b109621447b580210ff200cc01885b10b8617242e3863d0c7e23bc41c849d0ee2399c49986ed1cba1c6449d87e10d0e30122e1c0d3019e247c48b83c11a151276361806b00d2246c42588511ed618f441c87ab0b62004c008800f066e170c24e80bb071a051c22e846b0c7223c43ae8402893b00bc01680ff0202245c306813d093a05027d8c0130022003c48d83a312113ebe5318fad88e2340c4204fab855a1da27d4c0130022003c31e864f1982252a7d3c65d0bb93e960e589009f4719cc6c64fa19aae14ba362c6c510413e7e36485c89f3b170c1b24f9b80260044007891b121200cc01785fb0bb617f449546c58fe61b142e24f9986ca1b2c2e64f97838e1a5a669ccd312653e563028cce9f2713f449b4f8f8e56082c3674f8983763e0e0da84029ef7177432e867511dd) (ReplayFast.packedGroup 6 0x1f8c0ef855709620bb4431808314c621f447288b510ae14bc15b83491aad1d261a588f108d63ea43a443e39f520f8c1a588f108d61d264828ca300410f8e007882f1f5224143b888ed006a23ac46483e3167a23d4010869d0e4e1ed43f08d8b0d9e2afc3a68c0510822f1c2c0855703be0bb425881a711e2218c43e83e111ca3e821f1c82f0c7a3ea448286670cc606144a588ef1ea216b433a88f11e361884421883f0e920f8c3f94fa9801e1dc43cc87a111da29c40108fa9128e2e5400780210f62010c0228fb49f9b1ec43dc8c7f11f93f2e1bd837f078e08a27e1c3350a413ea6007844f011602347d489090786212441a818b031e12941bd8fbd869611fa7d4c00f11ea1c9c02180451f5223c453687b11f6b1ee447e8fb38d6e3eae40087169f53113c1a58fa9077e08a41bf818f030220d42468b4a9f53003c1a5844f11ea010c01f837b1712063c0c081ff045220d45a58ac9091e23f439c8290978f003c0468d37178d3e961f58f9583ca090253bc4d1099e29da7c6c2f104b13dfe102833d06c93de635b87d11f553da63c8842310453d9e42888329ebf107410683689dcb1ee43f44d878cfa210a667c4d301aa3b92126cccf049935261738840999f0c246a44c6d909612925f0c45d1e0d2d5627c852292671cd429149278fe224ba48fc46915112276424881486d718cc0f3c59d0ecd066e0cc819b108500ce31e882080631ee4380402d8e7e1bc2009c2f10025008e0f381dd06c1004e172848480231ac45f0400f9266227401989270046121c0168033124e004c008800f0c1a3e92017c3450b621fca011c023123e0dac01780311ebd24ae34b857f0b4d00b600780110026008c48f802d068223c4495891306d600bc018837f1f523042495c36b005e00c448bc43d06fd244626785c4805b00cc4938465005a2276011891f06d60e546c3449d8c8a2092016c38d01fe008c48f8033124e0dac017802d00260044007803106fe102424381bf027a3e920ebc5ad0c8a171a04bc41d06c2019e15f84848047025c48b849d1256008c0198097122e075c0858067005a00bc09e8f670bea025c48b81d7021600cc016802f027a06a40d681bf093a24ac493839706d6004c008800f0ffe2424232889d11e22d54200490b8c12176a0ebc097122e004c008800f03ae333a011c033124e119404b839719fe21045a98f690066249c1cb83391a06119404b89111216008c6e18a6301a638bc20e836283af00cc4938465012e0ce41cb89111216008c0eb8f6919fe210c4208b530d12340c2438a63083a38ba0ebc033124e119403381d7012e245c19c8397005e00b4636813c9ed30ce4488890b0bf639a467f88411d2b2d4c6e14e678bd6148270fc8a7042135462c386fa9a930c043b44cdb861611f2660c4210909301e20f8c0697bb0e5c22f8bdc96331a7c42d49438e6e206212cc8571e6502ce2328af6812f004c008800f012e24241ab803302220f5c19c8927072e00b40188603039602cc489893307161224118830f051223cc12c811f01b2252c7e18cc111de18f466d40b38066249c21084651a91025e3058033124e003c00980111ed224ac4998d49083a00842ff87ff039602cc07f8103012e2c6434840979222242c00980110046003c31f8e2f11de17dc2fa85990d02025c170891b14c524ce0198f9481673da449585ff01b200cc49381cb072e0462034c81710261cf41e940338166003c00880131266244c0348943109234a40188d51120600cc017860b15b624042ed839b06720dac0098011001e24ac06c87ff102e204c3fd83cd0dae3e32499c011001e004c034894312663ef249dc7351efd24ce0348943127624cc39d860b1d292f161e78d5e927f03647c5493b802600440078021126f1e1442948cb81b20e6c19c8f8a80d302cc1b5802f006201a448f843106fd187e7368a6285ef1ed455f40bb84961c5a034c0b300260044007806911e602ec49982f70c3e244a314c7c5198d187e01980310c3e387c49b461f873a187c19c89110066004c0088023001e00c411c838b17be11c448286b10dde1dc44108823004210a421387b90fc220fc38085591e7d187e01980310c3d0bde0098011001e23cc05d8933006600c417b861f8e321c947da42f78672004c008800f11e602ec17b89330c3e1dc4465461f926610dc31488cb0c3e1fca465c03300621bc437786b11ef1187e49980130022003c3cc8e67105224ec3a6883f0a56187c3398fb28c5324cc1b58ae3106624ec733874f10820a545e242f7926600cc01886990fda1bbc376879912763dbc398893681770f7405d82f7117e082c395839d067212041b2836102ee10b402e82c1059209947c78e3f0d3e232c432804901b2134a17bc00f0022004c489820b073a0ce4488890b00460d941b08fc905ee3e3c3f686a10d3e2a0405780d3015a252c7978fc3198e23bc33a883f0b0a18a217bc1770902244401182c9085a231c43a8787127d02ee105872b073a0ce41ee891100463d141b2836108523f1c5e78871112a233c7e482f701b203340a480bb0fda1b4425984d29f9311cc1c681a510853f1e3c78e3f0b83157441042f785ee17027e2c0af02911706629893e85ef0e7410583390e560d8421483651e8a1204488890b0046170440f8f8f1c7e1a8434f855d150202b47978e8e8177)) (q (ReplayFast.packedGroup 6 0x1fd434c8949121e1bec37e84ed0b0e13bc0ee85f111ae0dcc42b86bf0d7a02ac4764b09a0a62f244d0902d13621c7482489990ce61fd434c89490132243c1638b090df61bf4276858703ba17c430689850cf208fc73d4b0997922684584878713592c262c48bc9134240b44d8871d0ce61fd434c89490132414437f84ed0be2413c33c8b08a0a72f244d0902d13621c7482489990ce61fd434c86d10d9e134426790530dfe1bf4276858709de17c482788d6a0a72f2434c902d1362268438e86cf2092266436884cf09a2252404c90510df6161c27788d90cf208fc43e505185e619e42c4884d129202645319023209f18344c289ad209226645e489a10132243c3ed87891c5e3e5c5434e7f9792268481689b10e3a41244cc86730fea1a6407f81a50bea17e4276850d0df61bfc306858905e6261473f86d1099e2f6273fc2312092266481689b1179226844a480a70146026448781ff03ba0a3473f8988a01f2f244d08231201d41361618484a09720e42048484a09321343fa9047098218142ec90490d7e23b405e8ad5179226840448087010a213430285d9208e130482486bf11da03ac7538699205a26c435b89a50e3a132c368820b1312018c11680a7014613b42838cd504620a32824c9a9208e132c5e489a1205a26c45f689aca08f213476650458152028c2738522979326b4426806501121ac4359854913522f24602504382be1012820c73f052540fe19d841706c540f63c78820a077192441050398ef61b3a81bc9b1206b1c9c4d6503390a62662818cf3d135940be3228820a05b182c813c84d204e26b2815ca691d4d40a634185f4a04f408c65b5025898213aa65bccb7107d408e3fa8087010a022403286730be217d433a8bc9098a371c2a486350d7e030c47650218ce6301280fc15f0c7140763278c70a037094c14650199a3a092a75ac33d1d69405e23887c110891c563fa87149d33017c54388e914c6066c74c50158c66371a809c0f10bb1404636887ef06c9403e5b889aca01b1e6c26f87670b361322805c7330f5d40262258a70a00f10f467c50058ee61d32801cc351405400600e80f69fff0abc3b64ff986fa0de40c68ff89ffb0d2c1bc843b887210ec0394ffb869a1ad41be83790dd61bb40c685731ff30b7403946258c8219d43124a8b8d7e1d5c16d8a8b19e52d261738b4888372084412878b08362f3a7fbc7f70802101c0c882cf00e53fd61e383c9009d3fce21a8ff182ae064a7f7c6b50ddd3fb630385d6933b15d40c880728b6716cc4ce4feb86963d820bfc17f02c53fa633a85fd191617142688f1b10861124347819f05ea22ea7f3c43f10653f96538844f10693f8e123870e9fc3324c2d581b9021d3f7e4128fdd8d12121a7edc84116a6066c1748a629fb300ac01486d49faf00bc1a1885a9fab017c47c8792973711ac536838b0f622e6a7e9c0eb01e6058a7b6cf6d0c693f464c28017003200544804fcd86720e5c1c54f65831a03d24aec9cf13de279c4ae89e495970c6c544400f801e2b2a7aec00f1eb93c9e0078f26967b003c59e4f5f801e3d9269fc00f1a7d372e0078dca9e8f003c7a34b97801e2e5a5a2c00f1689338e0078ce2987b003c61e4dc9801e37225d7c00f175d391e0078e4691ab003c46a4bb9801e2ee26d3c00f1b4d0236007808c8117003c0454041801e0102047c00f011d010e00780429b2b003c6ca4045801e011263fc00f18fd36ae0078daa99bb003c66e4cf3801e33ca5d9c00f17652c1e0078b069527003c5494ab3801e2aca039c00f00e52a360078a8c94e3003c5384a91801e2a4273cc0d903963dfc7af811f1cf2219c0254bc783220614201487b8ad215223a4c61301e9147600787f70082011456a43e38aca151a15bc465108904ce00783e30266212401084470116023428e88f108fe0adc5e38fa110f61d22731c18f0cd617542e8852090f720e443d8e630ed121ee0078021011a023c47686990ff21ac435b837b14aa23f43ec818f0f721dac5f8856710f623ca7d0c2cd056134ee0078fcc978f003c28e88f1088e0f8c020804506f21fdc69d8c768e9315f448242b787c6111c3a48379001e0f8c09988491212111c04688ed1f521d2416d837b056e23d41118b3d065e061c250451d87c60084223834b17120dec007834b011623b428e8839031e3e844828bc708ba21043dc88fd1f9f1adc6a64bc7801e0d2c5a583ff178e058a7d0c00f11da1ed460288410cea117447783ff178f0b34549451d86963ea45e387b512090f8e00781330042111c04683c1091a1474478834b07c60ffc41c8fa91a6d0f8e007834b1696022c47683e3030a058c1ff8a93059a0dfa28ec00f008601142358a6d15ee1ec43da88fd1002147448243e3801e022c0c780f70cba23bc0b18fa08267003c223808d02660f8c1df832f05ae20ca1f1c00f0266111c04688ed16fe20cc7d482d70aea0cbc03987ab031e088c1c04133888e20d4007844707c612ac4768fcf1a7e022c4198b3d0aea1eac16d837907021fdc0ea81331b290f8e22383c307c624227e7c4471f9e12ac1e1890916fe0f8e1f188329f9f111c0c588349f432d2c7d04fb5830a058a7d0cc5f11e13cc653988fc9b170e746264d578afe3cc215bc021120a1ed43b8803511d6232434e8727180a21040d387e10b021b3c366874d157e) (ReplayFast.packedGroup 6 0x252404c890f073a33fc31283cb1312082c1b280db01a6389c3f98975111e227c08281cd1e5e2d945314625927e26c40448087010a0194753839d018e265419c80a7014a028c31281ff04162624144823107160e3c22e80ff094234bc09d43738c260dca312c339014e02940518d8b06ca102406584a1196a04ea1b9c089010e02140328ea7127e26c40638995109a0dca20cc089010e02140328ea7127e26c406389950bf617f4426899906e7315c19c837307963a444c44373814e02940518143028a03fc4c68c5907190dbe309814486db10647a14065927e26c41b6903500ca26d44d4877b0d3a0dbc4cc86250c7a1b3c36683731e3d0db6312893f136201944da89ad0e4e1e141b687b10fc21a1c41f436d818e26541b78999010a021c0448065136a18943208dc70c7a256405380a500c20db43b88823081221643b786390c66418c339801d1086058422e834b09421fec1e085e30bd2175c601887989961b3242cc065136a1dc4411840919fe021404380890c4a19046e386550ca625642a2875d17ea1fec42c845d08d62f5242cc9490132243c4208b531002269456487cb058a2a221b6c9590ece1da41b6906f108631dc22e8c628c4b019463289b486df01944da864f18c90db60a38087010a022429586251bd2371a032c0c7132a21342238839127e26c40328999014a031c4ca8447014e0dbc2508395077e26244d68879130a252404c8061121e0db442c8209040630041bf80f7017e10044c88a6d16f22faa600c9490132243c19b834b1d8626445368beb9dfa1efc73d48598ee224fc4d880a5018e265422380a706de12841ca89ad0e4e25643678ac90fde269442c87f706962fd44c884f71735216649f89b1135a1c9c3b88ac9134a25646a6436d818e26543b8893f136201944cc80a5088e029c1b784a1072a26b439383bf10f2261436189490132018c48781ff06da08a436781ed0fda1fbc1ff8cff132229b42358efd0f7e0e3442c8a6286df21e449f89b100ca031c4ca8447109a25641b78c010ee22dfc24689ad17d61c9c0ff86cf0d3641d43fd4c01818e2654223903090f3031c4ca8447109a24fc4d880a7014a0f0425089ad0e4e0dbc1bc81ff180202a405186d51592132c4d2860d09fa14821b7c087010a3ef2032c0c7132a111c81880c7132a111c7c386c3109a25640318065135a1eac83984cb06de031c49f89b10b721c9c43c90759002269243cc69b0f722b244a886fd0fc6375c25782e5057e095c18f84d310f222f2839c93f1362031c4ca86c3109a26b4393806300ca1eac83984471f0e1b3436a87ef0d3607fc4d29075100225641b7cc8506de3614476436f814e029404380851b0217741a5836f08fe128283ac44712b2174c1c0837f072a1fdc1a58bf5132212f45cd5073927e031c4ca84471f0e1b0c42689590bae132c26c8bf50ff620044d28a550d361b32818c84d10713e1e4268c009807021434d89a510023e1c8384b99803a03d249fc93f1332213406389950c2230bc4d289ad1e7a26d442487ff1c2a33347f688171806141c56a493f927e2b4e61789a4927f031c4ca8087010a022481889b515a63a9c5cc8395079a0f3c49f4b99818e265481889b51092029c05284ab086e2e6249fc989130a0ce449f507192b21fea837c087010a022433986751b8e37a431a506d85860b24245506b8ac2156c34b506985820c82833c67920c311a44214de98a8a418a658c69b0df931466458dc6983f10240ff837897a307ac1144aef8f122f3a063cb95109a021c0428959011232646e38c1f134a2bbc34e8b87135219cc40086330c6a151406387fa95df307c4d287b1109a2bbc4d687b5135232c45e889ad0ffa21348308989073e11940438085090211f44ac8ee7132237a4833876918a220e2833c7fd12b2021c41590191eed37a641a84091bfd2bbe4d8906113122f444268087010a02246588ea704163e3c5778d8a9963021404380891932371c5c38673100232c260fc7b913592f462328bd11352328c4d64bd1810a021c0448c991b8e37a42328959135a213442087b1183e1da42a2906317a22e1a6f4c9b520c226241cf84651292026448787711042208c67f8b8716a605ec3298689084637a42445061a0c226b2832c0a701460a4c0f58290a0c70214030906300360abc0b05063810e018c476815f05614186232884112b21ec43dc89a50e722db282fc7c10fd141760ba8486931b032c1b180f11319416e3258649150d35b62708d6ca0b31f643b45057884a415632c8824a0a702940518061028a050c05e80faa09f0e8c1c84acb862a2b2a824c78d06361f8a816c45d1621409e3e08d60a0473f6c243500f8f1a208c16087e2996f08741bf4b6f88ce2dba658c9590c6a1fec1a58cb0818f031c658835111d92f2620888228aff15fc2c487e0978315143194b0981b226124acd0271612269435b8bc9134240b44d8895913592c265848cb713592be61da8bc101b22be273fc1c30d212c268248999205a26c42fe8e7f1792268481689b10e3a41244cc8699014e028c82981ff16121b342679023209e080c0ee81e11312403c1448395071d408e4269022a09f413c2c48bc9134240b44d8871d0d32252404c890f06e61afc35e88ed0156215c42d88d709de1bfc17990518cf221f2827c6731792268481689b10e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc3fd4c1580ca26844ac8b7696a309544d68c15132221b45a84c15932a10dc03289a10112021c60a8c670fae294a633c0651342213472e4c15846e09544368065134225640438089134a1f644a489a91e863a7a4a4c7b906271cb43518bf0846f0224043808510da3a9c1d982551006265403289a11292026448787190e6226b44d287d91db61ee44c88bfb136a10dc4268beb1cba20e44cc89a90ee231e42fe86a3180a2f7c3f083730e9a0c4c33c82370632369211bc089010e02144368ea71292026448780db0ca225c473484b1046d2fee4ac836f1f821dc44d4884d1f4a20fa4b8c089010e02144368ea71292026448785c90b9a1fc4326865117f60d92436c86d12e20e545fac0651abe26824b8c065134225c44ca8e9110db2fd403289a10e621cfc4c48719136226944d687b917e226b443689a50f721a8c41f89a91e863eba5fac9b100ca26844ac884d182a136c5fa87fb100226946858f4f13121c9411c8bdf135220044268c671359342e043808501123d0c4d689a9198a1ee46028c8b0ce6405260ac9590152028c60a4beb909a019476789a092e301944d0884d17d626d468587190e7e1cc44c489ad134a0c7463c89709a17256405480a31a16305629485230bca13d460a4d0b80ca26844ac84db17ea41c440089a517c626a47a18f4f13122fac4da884d100220e44d2843d08ca08e46d9899097d72fac03289a112b20dbc3b88d0b1e9e1ba44c484cb09ce136c4cc8bf50c9e1fec2e288010fe2269411c8be89a170dbc3b8884d00ca268439f8731131226b46858fc1132226a41a5903318cf3ebc63349719072102421e897113212fae03289a117d626c461389990bfe26141e48d5e97d7180c5f58984a06701944d089ad1f822b9c4d44c798ee23d0c63c87e2989b0e5c626503181961732815c3510ff53f063ba836e9f7b19d4320868e9f632d2482f4faf92b2021c04487d91f4b1da483787669e8701944d087710f323d0a7c3c01b01e93d0e1b789b49e3f18342944e918786357a713c7ff0ff537a61ce8ea69aeb03641cd83629a1710444b84ccf87923b1265ec35109b623b21b7c36f206531761cd8c2a86df01944d0836f1979308e03289a1014e028c10b81f50519263620088598ce62d321b7c36f199e26940448087010a317475389851046109c599885886df308c6858065134235d4611898d042e23b4072836e931b0224043808518ba3a9c61180651342029c0518de920820e541e5899508420ce44c64de998460dbc685c3cb132a0224043808518ba40aa1b7c0a501460dba682c0f1078a0df262ecd0518ba00cc2eb4c5d80ca3172682cd7517ea01944d08c230446342c2e98d0506fd342e03289a11846088c4ac8d0a9aeb01944d084e1208d34d611183bf06f134be66680bd16b5333e611806513421ccc6974c2380ca26844c48c230e32333c4d28d2f89fa4112678c4651f99333e03289a10e4a32f661389b099030b14160825e98df07d41254c2398de262440e8949014e029404c890f104233fc41186530caa10244d6884b06e6409c5318a870632108c3f589950d0e308a637c065184e2682632c72f0ffa2062631c1ed0451316621e883898af2194024826298073ec42174ad995b21482600c2af0ed12fae2fd85fd109a404c4cc4bd981e20dfa5eac01b01f52c66243848b05ce0c8249fc0a70146021c3a0901a8c4b31bc2e24419803e13aa0e6c339071d031e35081dd0d9d01f63938c8080cb019449f903680cb0224043808500ca3a9c49f89b10132243c0e68985076a10644c4820b00fa1fb43f88f8f0da20d841b28c2b0592157c2598cce80fb0224043808500ca3a9c20c8989127e26c403e89b5018e1fbc65e8f8e818f243c04c893f13620224043808500ca3a9c0e68985076a01f44da8f451a5610644c48fc710e23d04105894906ca1fcc0668b1880fb213449f89b10112021c04280651d4e106403e89911312082c0e68985076a031c4ca806300c210dc31283651856032c4cc88391aea1772312c0c7132a24fc4d88089010e02140328ea7083201f44c8843713121fbc7c38f8e883324fc4d884190112021c04280651d4e0cec5ea869b0fe618940e68985076a0d7c5bc8949013211ac63b8a6d071a36cc33a8d030f862f6453184b3112e22c4368819d1e2e0faa5eac93f1362106431281cd130a0224043808500ca3a9c1da835f16f20cec12a8949013211ac63b8a6d071a36cc33a8d0314c621f444b88ad033a3e92312c67718ed10664c884190cee20fc3df89ac883324fc4d88089010e02140328ea7039a261420c89b51e8a34ac04c890f10b21e3c5438624913f1f2c43cc84105e232c2312c3b51292026431248599a560ed44a48099121e20843298a870c4b0ce47618fae883309540448087010a0194753893f136207344c283b5018e2654426843706723b0c4d686250196036406689991f0e0dcc42c87e308320834160836090b30224043808500ca3a9c19c893f136207344c283b51d86252404c890f1a06298c2ee897510f118960448087010a01947538339127e26c40e68985076a3b0c30180c712920264487836506c608347c3837308321f8c3f58d031b4a21f40b988691f8110664a480991a6a33c21b9c5a30f7e1f820e6c0c7132a0224043808500ca3a9c20c837306722664088893f1362) (q (ReplayFast.packedGroup 6 0x40161be821500813ffe34e90389fd31acc35a89089fcb01847ae88331faf0b6c1bf4e3b80c2006471d4fc580c233743d64fc18ae615d42ee4faf80c2088c7a786ed0ae63fe27d2c46514293e863fa8a5880270e8c009443b80c210ea7c0c2d91e9b064422b4f4985ba0b6c1c04f4381da0f046bc4f3780c21cd4291851f0c2e013a79ac06114e21da2799c5f10bf218340874ea380c200647514f27830a305277ac0bd021d350e0dd8d429db71c7c34d820b0da13a7e3fb87f90e2635fc73ac3090495396e32d86389c8f1db43b38305056137a60308017002a00644784db98ece1dac35f8303056136ae03086610cc63d7469f4da580c23f944184d9b80c221246e44a5980c2139c52c86e90dda35c42ba82db00e5250e3fe89429b1f164c26185469adb007c2a082b295bb1ce456e4d5786a60d444814d1f991618fc2d687b91fd130560d88c149a17055c2024cbd89f217c265ac42306361212009c41106822d0c5e48ee31b660f9c1f2856102de1dd45e7801303ca39d2656c6270c4206847e24ca5821a022a644c1b701910a0e0308283009d0e4e2358341072531fe083808a98fb3cf44f94c79848a0a3a2c2c843107e188417a858511fd319e34e8d8e98ab0d044f24c2f8ace1522613c9ff04162742611c06d0ce13066502878513fd3056061816097f7018400a8f2697d71a6c5f54bf58d3631525f5c6fb0e3e1c6c4ef4bdd821203ec0a24bab973618ec31981850ada19c25cdc58b0ac60cd25b3c4550c7618cc0c285710ce12d460c6845a9613018400b8019002a244a57cc5250a4e15ac2754ad3809a0a4a53bc30900c7018403149b5972220824d8c341173513c63f684f0935b1e1462049a984aa3b9a4d2c7731e99261635e89848fab1dfc63e47d38fea36aa38ac061030201ca388c7150e2119b63e980950fa919a6334806f0cd926863f78fd69333180457c4995805229da4c8c72517e126261ab8ee6930b14cc80646ad813a1ab24b8c4c11ad921de49a887692b31a74802493f8e523bd2493c59d1b3523b60508d5690db00f4799484d8d7e3ffa15ec4b11e9107a615e81e887ab0c046dc436f83da3e8211bc0c31e6d02a635b8f34814f14942c68528814b018400b8015003223f2051c061002e005400c894681132eac043c061002a006400b8c7e80cb01845b34063802e391a030c06300ca2684030873b0e3226b439889a50e7e262418e8089010e120463c87b910a21f645fd89b5109a20c2042c851106901860308beb13321834031848110da08dc1eb89850112021c0428ea7072e01842fd833900ca26844ac80a70146036461581ff0dda0a4c26589711311018605480a30a4e13f411b80651342322405480a30a52132c1b780630112021c042886d1d4e0e5c26d85270672120405380a500c22d441eb83d5027a032c07d8365003607fc80d43d592b204242f788ed18461fea1b7c0630112021c042886d1d4e0e5c4d889990bfa12044c483d512e2414c584423780c621b403289a112b2309c4d6836f03fe1bac49389850c2e414c1e88989063a08dc4d2872318f108de493898510da01944d08c270c2e414c1e8895906de07fc3758f4300c608dc4da8089010e021424087fd15ca20ac23e8ee70fae264480c870e924f182c088895900ca26841b781ff0dd6018c11b89b50112021c042886d1d4e120405380a30ffe357c617806907a624fc415828d184607cc23e83ff08ca217c4c8436f80c601944d08089010e02144368ea712b202a4051836f130a072c5ee89910ffe182c3fd852906a632f21b7c0651342309c436836e91a31ffc728436f8c2e414c1e8898915a626b4031831d0112021c042886d1d4e0e5c3918f80846f018c0448087010a21b47538065134225641b784210ee21bac0ff8c4c80c70224043808510da3a9c11b806307362612031c237072a01944d0806313621cec76242378112021c042886d1d4e01944d080631362309c4cc873b132a256446883cf130a0ce411b89b506de1dc437581ff185508de03189b1132a08dc4268849121e26444368ee6921f10dc41a48d180c62fd44d8423780ca268403189b1132a02661e68d5e80c7018c5f5899880c70224043808510da3a9c1ce899500ca268403189890e7e08dc4da85fd0112021c042886d1d4e256405380a30132243c468863d0c7e19343288dc7124e07fc14986eb0dda0f2c7a184cb198a261457c82c510ea231c3198e5b0859249e0448087010a21b4753833900ca26844d685b9014a0d941b08c2b019610244c28e5d0796414c4d48d1f0f6a329442048d180ca268439f85fd0112021c042886d1d4e256405380a311a207fc14986ed0796132c656898491a30224043808510da3a9c19c80a7014a249c1b28361130a032c20483cb1a3e32d425042378bfa01944d0873f0112021c042886d1d4e029c05280a306de193c3b88237067230544c283cb05260a440ff823106ca032c4688d1e982b0224043808510da3a9c03289a101b230ac2e681ff09961bc25a8c06513421cfc05380a3010e0a448328252846f0224043808510da37a2031c23716a2018c4da49278112021c042886d1d4e249c615406386de1dc460a89990bfa0224043808510da3a9c1d9825500ca26844ac80a9014a028c03180610dd61ba460c82270996006c07d897101b226143068527027a) (ReplayFast.packedGroup 6 0x13aa8a4c1831829449605f9124a28f030c11b912502893bce51e8a4b1de6293a8a2cd771045450e5218f3d149944e6037807108ad0fbe1f7913f002e44e41f79141998a43ca89fc1bb227b06cc31a513b863a283a89acd77226a28f289cc6bf225d44de15481fca26b292c3b98a4e934b442c8879135134a276a89acf3d1e0e291a4d2ca41134a28fa899c1b70be544c650389fb15be26ea897c30b06061da2896c9e11352281a895c1bb036618da894d1231dce27fc5008f3d1409449e10c8072a24b06040b051239dce28225c0c33b1701448635186fca23f281450a89f310be272288eca210d46287a88dca51149e292c4f1894914890fbe1f791198126445e04a847ea22b2c1c41c511395ee293a74ec5171d3944463278a1c9ec30f047b0510f94963c1c522510d94923c1c521510ba2122102749ce931491442651b87c3146943ee39e90fa87df117458983eea20f0f1c82d50f5878e0de21f7c3ef21ea18cc2c99082a20b28f452289e31db627da881c6bb157943d61f7873b21e944065208a73148d43d61f7801f09d611542b585070e6a216487a4cc9999228dc3518a34a1ff28dc51a8c3513b143ee12881fc8a6b292c5398a4487df19fc29a83eea1eb2134336859e8a6b1b9435a8351012a1fec31a880107f607f439f825087df43d47b683fb07de43cc318853502ae43ec03950fd948e277c51c8a4d13e61a747c750fb812a024c649874308fa084c87cc32d05bd43de41c8831086e214287ac45521e7216431950f186f20dfc1e280f6a1df193c2e247078e0e1fea876ca4f180a292a875cf0513a943a619c8a98a1cf293c5258bed147934ee69d87b90f6a02a447e4f3b900217da6f6c157031a1012460cf3b0fe611c46f644cd831e064431e801500321fdc26690e711e20d045a18c31128e240c1bd83bf11e611ac00a801915322302266c06d0fee06440c28405056601bc7fb845d0c7a00643fa88211082210c3b887b10ce61d9c2a3806d02ce01bc00c8015006a23ac46483dd02ae18d431e8a930cbe3fdc0c781911612252c22e847d0bfa120442186770cf2439c4208853104a0b2426688c1900223f2266c7cb14c62304543842b099a0ce47348aa90715439e3fb8395073a0dec4814c3f82ae1ffc3fb86350ce61a042f685e3002a38ec61f8015007e102421d8189031a3a9c2ec813d0672252c56f8fd0a1cb1e3c1648a88a1c30a9c870807302ae18ec31c8673169a3fda870c2ad055e20043fa806f0a7a43843b3879b0aea29c431c815d02be00640528b091eeb3dd447a50e18a7a0a9c33f90e11b7e438e2ba8766a1c314f415382af168219fc2cd815f1b7e023c2b884c89a1710ec68550df860e11f286eca450c8a28aa86dc71d196143661a98406a1af088c1df8380922f0d2c48b50d59eda331431c50d38cba30f44188799167a060c0c68f6d0c7233142ee50d189ae148c2b184c8a10f01cc7ed9086a19f085463c50cd8ae23f6a1a4c3490fe5432e3fc837ca1930d3c1a690aaa18f182480950c58c12430407885d90ae233747ae90c3843e0e02860c0f1121542fe35787330e1d42f61dc8dfea12b13f484a50bb860e092a85cc4550a4542de08480c8a16b1abc3988a589cab34ac7708e54a167105c6254cbd8c0a32f2858c5db1ae203d2857c32b051142b60fd8d36a157140402250a98a021c5a853c7d10f9e2fea852c8a710e1428e2a28e46a143140428180150089427e80d80870e0617e284ec72d13b5426e0c780f6a1331aec35c8040a12f0b4c19750958e721c42849c21d06f942461128ff90ddd423e27c85f2a11b07d40f7828ca11715d4424908b094e128c0c583cf00e60b446808402a11715d416b8073178e0be41975089879a128c252832d031601ca314c7c70c51421e076837aa10b19143134fdb888a110c0394dbf8c6a18cc0ab853d00e533062108cc1090e29a45e182c31fb605d46df50838ffe181c2f85081887e34f283fc3a9074626f283ec833106219947ae507b842e1bb283cc8491b9541de18e8edca0b708541bc4f0d9dfa416c78690758f7e3c72786c46f1dc63c34663841aa0b73bf4771884316a619f46638a6320b6106a009c45f00250aae1558016a0e711841f25071880a06cc0b1506f886a10cc03950659072418e220843f00e5417e41a883108822cf2623c379188e0dfa47fc84116a623fa826c2c92099019e1628066a0a70e7c1a1823317d1411e0b18073036610fc822c2a307fd41060728e96a07340e44ec8725146940e638e872b13b5402651e872b13c50186030900895170184545499d80c226727fac0611fe93fde0308ff69ff301847fc4ffd80c23ff27fdc0611ff5003e030800e9ebb01847ae4b3d80c22cf27afc0611ebd34fe0308d3e9b9701846e54f4780c23d1a5cbc061172d2d160308b4499c701846714c3d80c230f26e4c0611b912ebe0308bae91ab018446a4bb980c22ee26d3c0611b4d005e0308016802b018400a401980c2006266ec06119b933ce0308cf2976701845d94b0780c22c1a549c06115252ace0308ab2809f01840274ab980c22ae2039c06100e52a360308a8c94e301845384a9180c22a4281bc2c91f6d3ed620283ff03663ed281ac5af0b622aa2819c71d041a2b241648360a037018403180150032005c0228710a02b1a6c38e86cca01b018432f865b00e5))) (q (q (ReplayFast.packedGroup 6 0x1fd43fb91c31ad647a65278a45236a2bda8f3c21303f9470e10f837f08120b3c3b487b1104a29b450451c181221f648e0512b8c66150c2ec912b2386479604887d89ad7478c6b58c5313fd478e5028c3113e547663c28c1a87ab319c3a185170a0e476435b88371002469c2d5868117f6429c3b4871705420f528ecc6b7106e2edc275845500e21db444082ab1c8d319e89a8c6723b218f439c88211c2147668ec8b158a2e2c528f0c21f06f1477e79e8a14a3bb0cac25151d98e72145c275806f0a0e11548ec51db94463cf450f51d9a2ee475e33991d59e064402633c4cb0a2e141c38c874318ce469a58acb1521aa46ec2ec4c678ce6319a8e9c46513f1474620b83e8a39f17dc05e8d94a39b1afc1558768a3971fd42fb51c98d7e0a943b651c182a2056c8e08072a38f281c6048a16a38b18cc8dd8638a38718d48958715017e4706727808aa37b0e8c8de51bfa24a0dfa8dec45f1531315619c8c54a37706d48924c679086319c8da51b9a36227fa8dbc9cb0bfe28928dac46b1411319e2358c669c2328245228e111495319e4ff8c67140546ce3198b1508a9216642c89fea363442453651af9412118450c51ad94061184509510d940e11ac88651ab841627da8c0c65d176d45ee68084a6962b18cc89580931989216622f8a0e82272c5426d811287df0fbc3dc87b5147d0fbe52087c3148d05861e1837a8227058458a91812286130425f811307de15c426587410e6a1c648bd863d10b2332487948599a5210fc23e8833235221648a5517b88ba01cc0ab8b130c752c560898b150db21b947644b15a2f60fbc2b8811302c2141c275900d0e6a0a9c09e86bf162a18ac8414b158ed60c2c690859d162a023a8bdc1130e760fbc2b8811302c218f426584eb0baa197480687410e6a45ec1a5843b18d20dec10c880b17ed45ee89a8821220921661a5917a8227044c26d8858a3530c0c17e82dea32b284c3ba8a1490b30584089918109b221628c0c4c1097e1db48978a6107f618ec0dd918090b30fbc28b85130226130425e84bf02c2450c42c91950cda46a423a80190cfe167a8d4ca93087e3d9a8cad195234f20042f851a5873a27b28c5c2a70ed9445e5248a4317c6285a42cc85916cd044e08984e707de044c8c5851702c2132c2838739222e4034219865d0c7a117488782a7027a1afc3fa87f920863652887d1351042443a88bc65d201a18f422e91a5027a1fd48069117061636c431585f0a34b44d488691a39042439a8d0cc930b5619fc5fd518b8226139c8c5519d88fa450e0dd9142a31b20043fd835306a236528c5c1130e8611745898c92a2ff08dc2f9517b86a208aa8b0c7f90d7e45ea88bc47d036e06ec2f94c69869631a2089c3ef0a2e05845db86d90dca146428387310e7e044a09ed12f054e1da43b685430fb1044e5db85710996445c089912f233e04f42a1876d07f618ea09ed12f0be606dc5fd41138c7a1174886813d152610fc61e8851092211d423b848d22c203fc0a185f3231619cc33f85fd0b9a1a440898fd0a2c344346da917e827b11748868db50c7a19c4425911b00da063c0c5819122c245fc23a80ff065e04f41ec84aaa2ff462c2fe85c50fe20e328b0d18d1786458288bc571069646247fe8671001e12344284161a22e058436c912f22fe46728cfc62b0ece16743ec519da22e058436c912f0a2e141c899847ea3370de41c0834f01ed46661d38a98a32f1fec6c2834f01152ece4248bb2a32b06ec400867f00ca00641858716a22f216488b51938cfe005a8c8c6712312463e3fb834d069e36528c5d18b144146364f98c7113e1462e7838a1ea313063c0c8837ea22f05842739116a30f3f6c86b511787de145c28391870cc6445a8c3c5710ce206142f981b70c7611fc04a8cc4a30b07f4046518393f626244f451818b3a00628bfc1bb08fd45f620b841113cd45ee064808a82c305841f7917b037618ac8b9847ea2f7058428385170be217cc3fa81b7225e11fa8bccfdb06f5058642c83ef02c2141c32f85cf222f45dc2f98cc5036e445a8bbc5f3182a18ea8bad1351041456e34c8717199143ce89a90f2a287024c0d98cc50c7544f64248ada993b3d7464e416188ba2c4c1f78455176e00740b0863aa1e720847794161830a06cc0b04c6988760dfa1f7c85918d243cc1f78bc1153a010402285170be5348639a87d898d321648798d210db244bc1f78bc10a2e141c89e8c69227f01042f94c6998d20052895d15b0c6934861f790f31a4244fc28b85d9224a216431a4db99476450c5284d2188aa44ac8b98d210c66249c2ce902500e236e2690c4551a4218e28b9c30b1b6236e28a0c4e500e543ce1f790f3228145c654e915f0c6545be00a8595203d42ce5038a4914a2293485989f498930d3c624516d904a193c5108c4b144545962fc85f10c1e08da8a0d16508fe02548a050039402400c4e840878fae021a8b5ca010f7228128b4cfdb06fd459e50389f506760f9a48ac883122945960498cc52255458e19d840b07cd45865098f07142143ce86a815f21e6457e66284bf011d457661389e4a2b7449428b85d8a2b3280c4ff8a0717da28128abc3c506f54556428883081771cdc3fe80baa2a70054010493b922624ec47a5151920a3014010514f84722a0a8a6ca57072e285a8a5c8050ff5348600c80151a42) (ReplayFast.packedGroup 6 0x24148b89021004125763398a729017004c089880b0ae22edc21d87310e76316c0af895c9017145c00981131016407c62c84cb0e3244e48a587351b1a213466491350d9a43ca90dc64f144143ce6648a3d222243ca8a5d13909d601c403785070026044c405901f18b20d2c8a5873910964884440921b08620ffc154832f0946129c1e081d4a4370b8c8d3867f243548864a588f5004224dc489521b86961aec00b824905520c3438287faa29744e40098c590226202c80f87190e86363442691350cda18cc440867f1eea0aa4121830d061e0cac1f7914b1625484e44f8a88a303282c5f18a20a2971f8c7d251398e761cc489c5137a26e005a89cc0130226202c80f895c9db721340478e118ece47dc3ec495d8dca0d2c39f84e5087631a41ff8c5b0e2a0a9c151890911e6241447e89490041202e1a5856508aa10ec37283ff18b631a40af8715054e0a8c8af40138996004c90e880b230220c44248e110e821cd44ae8ee713fe274476d8a009c23202c90e9181002620e42278f5d0aca0f54418880f0e82452c8e292132195202e009873510152696773916b237a27fc4e88f0513c9202e90e80130e8244a440589a509c6004c3a0921d07863f6c4c08e110baa40341c082191b1b0234047808b1ee9202e0098741243a44a400989a51c221754806880b2272363290aca452397293c0598a1890171fdc405921b05b20dea8bacf3d13fd384628b89a50bb2384490c51398ce63a72708c9a50026145c2ec85070ffe36148e74d91931227b24d2c9a50026487439a874122512696009921d0e6a1d0428b84eb00de141c22a8bb7134a1fd431986392396310c6c849a5899601bc22a89a507860f5470891c506f538462048c61226a208c70849a580e201bc89c9215045207b43b68e11134a45d42358d6ea43f19cc8fc521d8e76004a76bc9891dae27ca90dc7f710160df290cd1c521aa331490bc093224931868fb82b118c148561ea91c506fd484e0f8897ca42332bc50f51e38c9e293a657c64f1489114e1bf8379079203da1eac639110232ba009c3d50db21b94009851708a6141c398873f2422478a8c8d1911485484632e863d099648448de91831dce274450085fd0f7217143f68990a423198c549865d0ae2003c2268851231e48441bc83c101ee02f42f9867f0d0218ac00a91f723ad114e1ea873108a548468c7916888a7114c8f1ca43149a46463dc8c3194da281a229c01308a60f52595ca09148a293c7858a1888a7145c31e86e50a0e139c39f919122462cac3398452965717cc07f8c551b6a478c61889d116562802618cc311dad464628b85712321483e50f8e251445481e5e189f8a2fb45f490389e4a37f0d3c484401387aa004c41891bf107148068de920f24022742907c98913ce273c23090bca40327e423290bca39b307422b883ea37f139458388509d53262460489e68bdb280c5258a1313ba3aa44e340138bda004c8df83d4a3831dd43f151bf8e321cc439f83ef165e46fc7739002a37f141c28b86e51d3a1fdc31a9149237d46f6502898913e545ae501898913e139c606180409adf282432789fa94fb28042308a108bdb004c0498cc51101004e1ea873100250a166368285094d0dae07785d880270f5436c80130563150c1b5401382260f5436c86e505621cfc009884b09ca35bc28385171ce219cc2f687f70bee2ba40848a7d008117b63fd85ed22d600548fb863101920a84039920101c2061c1ec8c6c85430a848cbc32905bd45ae15588fd11e224244798de786820e9c6f34e719ce20f526b7c093012247043ec8d6f094e06bc31a4a7d974a4732009c0130a8629f2009c3d509ca1cfc90882b10dca1b6473886730026114e773916b107d004e229837906fe0f6c07680e300e6004c15091849ce3139490885070a2e1b9436c86351d3a17cc3fb80c300820aae155918483cf150c0f344579ce22852158c2b1241e0f52158c3d50e620ac2229c7f7069a0d3c8cb808d00250ac6229913907aa1b9436c85170a0e1cfc908914905620cdc1a691bc856319fc33987fb056217b400a91f70c6203240c68457107e0b3c64f51498c6a45242f95211812647043408634a37b0d3c8de520f8812139c39f84e51fb6460c7b89122a41b2cbc31a42b1a30a0aac16782b0a30b1da453b91850fb1482e1f2819f02950b0e3f482c30fc148261f483e705da0a72903c42113f1004e71d80171bd22c240518021119223ac009520595da24728dec8f1121223cc47e91bd128d09c613884a0a407287c59589d4a403039c8b451ff80da0554158c08d056147ee25184a707963402898d13113c944ee36886cd0f12083e852820e962b44ec4ec43d5962a0f548c085170a0e47ec2718831222a21428fec0bd008147ee8c08455239618ca22fc45f141547e6421846b1406301450251b387b625f258ac3d5230246cc33991d507aa460458a83d5230213ac22a850700de145c31c8c151e75476e50e91db144d47de3b383050ed9319e53689fe87ab0f5439c8c6723eb19cc8f9c83f23e347b43dc91ef98ee28128f6cc7714013dd600a8b09014a005c7ba51cb976e13ac22a806f00e218e460a8d910036472c72351eb848607f28e1c9f322570e741b14d6b802a2c24052801711ea00843c2901498cf319c1ea873916ce138c2838517225618f42ea900d0be2)) (q (ReplayFast.packedGroup 6 0x5743a1866d0b3e0064193826aa4631ffc74e521d80261b643828b66a3cf1ffc2fc4805940628045f189f88db31b6426d921c8db31cec37286d90e0a07ec2b8811323ce2a4c331843f187a214440285070a26136c1f8866d246231d439f84db0a2e1b9436c8e9d227e1fdc80c922aa3cf1c140fd85710226479c039815703223fdc200835106a618ec8af85450a2e36528f3c6d90e0a07ec08985070a26136c1f8866d23ce48c62cf862f2459479e08981fb0db2136c1f887050ae218f463a873f09b6145c74e913f0fee446c1518c1107fd454640688409c8708e44ea401380261c1428390828b9f31a41a582cd1c85004e0fd865d201a173c382811309ce141c3a1851309b2004c8a8866d245a057c317815d0be217cc6c6859f0fea1fdc5fd82a30486479a8a8c65d201a0fc43fc86bf1ea6057c6c643f1a3160a9c317854322a23d4c1f88402a27f011489f522d8c7645447a9835322bd46168378402975f21245d74ba7894e203c2504705974e044c0fd862d230a2a4c38291051556487a8cbc30506023eaa555c43f155546165d3870503f619cc31e84db226a2084876505999fe21da5d3c705174e2982382c1fb0226004c2b8862d1fee19cc8c284eb0e0a1cc41a9835120b146162b8862d1fee145c80691511ea60d4c6ca515186a20a8c20351058cfe1a0400c50fb8b3a1f5a822c34b0ff53d567aa8d8913e13d566c48e3f13b92ade1ff82f9094520168378ab700e507ee0fd84bf0c6607ec25f8805098208bc90f4f318656128413a830c9a4311944f3493b93d2082c4ea480583f612fc260822f0c72055c440893b09ae348433f8019022601cc14f8739100a0d2c721c43b07fd35ae26b8072900b007c11588049a431b9426f880500e534367218a48900b19cc61d8805197310cc55b4c3b908609246028fa4956f0a7c8cb493b83f612fc260822f23ad20362328a1690172e1c507426b853e09ac16f48058cfe0062158c3a3074e274a155c843107e478c3e18249970e284a117c881056247dc00c41fb845e004c40584cb049207ec20482ab0c6618d48b89231155a33141fa9103087e0b6404a88050e82451488248058db243ea155c1fb049208bc00986731c6a407c31c83f3055620c4402880d1b2a440c8ea47058db21fea155c013045e07ec1248e350c720fcc155910323ad07ee124822f0026044c41c81fb22e248c41a8904483f738d4440867305560d4468e83ff055207ec00b85990b3a3a2c8ea42ab9c6a407c33989051276407c3978f30849308bc0098ab70e0a2a7431986351b7e48b4556815d07ea0b642a1801318761afc12482aa9877150c0468d210ed21b6465c4705956e08bc00981131a1a1c14220843f106201cc402880d0aca407c6ca4705956e044c0098d0d0e0a30ec80f915119731adc6c64c3b8e0a044c0098d0d045e202c2b285950c6232e422a906f0a2e1cd42ec83f1031a3d543fd4ab7845e004c0898b8510722adc54e8dbf011a023c1538d2116bd0ff61fe876c956f044c0098b85045e1c1461d901f0c7236343fe86b7156e1db261dc63108021cd41a98d8c8e0b1cec117c705045e004c0898d6b1a1a30ec8c28cb9203e18e4046808f07ea1f643b54d0d909a18c461f4cb98ff218c465c4c3b8e0a004c0898c3b170b0d445c24c3b8a2e004c0898c3b0fea1fe4200815f1b2930ee68685070a2e35ac3828013022619cc61d863108aa10042ec87f7239d46168a885650e0d416647e8b6900410fc61a983f1011a41628a8c63907ea1db2686c6d91ad61c14117801302261394383c2b11c2218c43838c3f86a23432383c2b10ce61c1c3fb8407054e0ab461f80729ad71c1411780130226132c54e86330c6a36fc916854302ba0a9c8a8918507fe0d44484808d1ad54616153815d153a2ab416c91850d7e36328a8c0130e0a36fc15386d90ed21b943198543045e454416f82ff0fb1454638280130c66150c31a815d1b7e0a9c36c86e5153a08bc55691848e0b004c089822f22a21c148eb8351099648c415183ff081210fc6dc91351046439a8a8c0130e0a08bc39f9150a46318cc31a856502ae01ca917c4651425454636c86e509ca475c1a886330c6a33140ab809500e609449154705845e004c8b886731c6a407c47e8a73120908be0098113045e20dc7bc870506a20abc00b815d080d1c1611786b70026044c8a8922d0ce61c1c35b87f70e0a20e4840876708821594039522d802636fc21f8838a2a31ce4117873100261adc405811309961c6428b91510ce648b43fb870518761da42b284550c620a9c03985d9031a1002916c6730e0f1c1c912c3530ff51c1e3838020a2a32a74481802111e623d491289128e0f34ec41f422f8026044c11790d502be1c1c87951378b32167438b47078d760d4486a815709c601cc15183ff05b21c1c915422f8e62004c40584eb08aa01c439c901f110218cc117867322a219fc1a882498d7644dc1248016a4570a8c0fe52298fee0d44043522786723dba135c26b061946ae8d589e2a44b1e1471f4087811a023c0458086a4471ed452752219f4a21028f1c465142144e68f18a229a1b0abc203480b8026044c1a5880b227215c42ea900d08763434634510b941e119488551398a2e44e28a5c34b08623d8289cc1130026202c2ec80eb01e60d2c271843b00e60ffc15382a321e7) (ReplayFast.packedGroup 6 0x2aee64692431575471e27a8044a12301c48484f4787720eec4db44f18a7a44521f8c0eb0bb90c46919920080d70fc4278806b1e8e1ac43cc86ef0622290c52687b90e7e281c8e392391dcd0c4639f84f107e23d1c3cc86b10dde446c035871923e20c4491cc447240308945498e5c862307fc3cc86b112c236d462a87690eda1ec429e8543222a1f6431e8a930cba0b8415a821b237a460c0468ee7015624844ad898f140227944e88d171b160d9411c8a990bfa05dc1c781a316620c428f8d1f108124804919c2d90f321ac410e8f5d0a7a391a90ec06f222948361128a93107144364fd8c0914153d1e0358f47221947c64288c3ca04b0fbc4024f4780d61cfc1894eb194da2812402ca6d100901ae1f8806b167a198c0ab87991d613b5e4ee8bf1147d3ac61f7920c9c7b196432b8bce986718ec0c28f5e87e330cc5218a4d0f720fc46184c9f84461ac47a386ee98673b5c1f884f10e321cfc61983131c7a29b48f88589107a1ec41a08e19193e1dc47af879d1042059c8128eb10f721f044ed8a1f074e195c7e488769d63277c8cc8a40993f0d04358911b0dde1da43b38c9f044a087414a836f0a7a10241f5808d00e6051c1a780e701923ac41bd4c33940228144e887050f7226443f78c3286270fbc189916f87de29b2189ca01140a27441898a029daf0fc438c873f1dad14362fc850d0be93b5e8de8c551b6a3b5c619c95b131e28044e887b9132208e48138fc9107e1a9438085871865454618f87e8a25f0e744f45043990a23f2812c0f3249d327e1f28841052a327a7f4c41706760f92552caa506c91c161d389d089e31b8400943f180d61b8c1f8879b1ebe13c40ab834b0876462467b840489e301ac1f88f5f02ae1e743cd87710d861cfc2788a43149a29443dc915100661c12278c1570ee21c642788fe90e0b41bc31c875d0a8a4614202827f08ba0d443824fe996fa19cc6df44f18c7a197c410894512fe29144f189f7149e289c3dc823913221f842fe84f10e012df6421883f1f4a1ee48f147498ce630ea383c3ef10811b5e3398f0289e710cc16883fe87e301ac37086d70e7e1c641f783f10f5a15a42ba8d5a87e30b5c16882dd0cda49041f7840307fe05741a8923283cf403431a406b822601ac0f386b10dde446c1f88a931cba1104039853d203e3b6a1f8c6b105b204f41f88e5c83cf1cfc0f3806b21ee2a4c21f83ef179a1fe490e8fe883cf1cfc279806b02261bbc126866d12c243dc54982d9043630f413f885103ce2422279c73f00d6044c37784f304362a4c87b44f38dde09344b083ef0cda089c16c8c3d04fe214492681e792c2089c16c827f09e6079c23b8475003113361a88407061a057400b427f86a6410a126cc59044a2a4a0f3c22705a62584193815d247d01ae08987490d6209fc035824d03ce1c1c89781bb1c7509fe3588351109a0abc812853d0a861da410d80730fb2055c8978c3e849b446c91c890880d71d24358811300d60d2c3778223044a0874126827f0ce6079c708853d0c6210ec5a68c5a84ff1ac488d923915ce09fc6df8edb011e022c046900d0a7a1334338406b8e921ac403581e71c2218ac2a28707225e06ec052916f002e2df4010470783ce38442a2862b0a7a1c1a13fc6b1223648e476d89130a7a150c1a882af249207f2035c7490d62044c035911b247209fc4898edb148a293c157821b0a7a1ee46df8073108211745e3427f82261d2403586b1223648e476d827f0a7a150c157924984361da46df80730fb244bc5e3523986a6057c9228a9d0c7604f4897853d0a8601cc91c801484ff044c88d8903011e023476d88fd00421f6429e87b90ed22104153896108ba36fc039827f0c7a06440c58bc318da251a88dc54509921d9c2cd8e10a04b213415781fd0a861da418487d88e931d2481291d706960fbc39f884108ba49147f45025a3ae1d2408986ef043a089488d8a4d14a229243ba8a51204a24240199248a2370fbc5e6911aa49f40342ee50258696057c8128a9ca237088c10e834b248a08941f7911b0c6a18cc0ab80730a72493647988fd120a0c4c010511b8696491431e90250c5e0d2c88d882508120ffc159808d249713d426447498e7e1d22924c6350c66055c29c8072a48f18f473452438c7a14ac319474987de49043a487f91fd2475c9224fe9a4863fa2922c15f153a3d4c200863b201a06442b38670a4871ad4359869911fa26444794749a482044c3a4815d0dde25841938351080d49061f78bcc8e9348f438c81132482089c1a8801b12c20ffc20381830e9210249214749a01a17743a485d6a48745b488d524192c20fbc33682d305b2086c919523f849e0c3400c5233979a0ffc1a9824f061a13cc00c8ea324660292279c4f3011d48f608986eea47710cc68e922a864f25841938226a10f0f048435239836e48e271dc0151c7548e60c780c89a6744bc6994edf884e3b7a91bcf53201948d666388b7064548ce61a89048a7f14fc00c521d82be1002611c0711845409631d8567087625f662d840506060aca382c90311fa242447986d9874e43a2193c2d9080509ae1e1897c83f700640ae863a8227004c38285070a2e469a009c0130e0a48c2009c0130db211540fd8705243a198c28b850722ee004c36c845503f615c42758705243a18ec5498513204a141c089843f2316)))) (q (q (ReplayFast.packedGroup 6 0x85485b90590d321a6c5d687f72086492c26586d4a19b111c1bc8381069a416285bc4471b5620e43b890af83fe1b3a82cc44710721e7c53887a11f2e039c8e2854502653e5e0ab8cf71a1536ae1df84470cba2a4c331821f2335248e1df8447009a36ac41c8a7101da074c4914dab9b56111c5498829043e0cb494d82a12516094a402c28510a236ac1f78805165e338a402cdab07de19845498f5d10660b44383880508ba401a73eca41142a2f8c5234dab9b563692698c21f00e532be0af8353216d247e7a4900c86bb1174698428580d60d7448f8743050a27b451e8a39146a1ee44b5899f1262120412a87191dc234ac41f8b310cf2409c0418ebd117a4542142c06b06ba28f451c8a350f72212c48f8db90e861c6441f88410cf211746578c670862316c6808284995f2cc41ab87b912d6267c4988481181e287488888530bfa20948138d1714da1e2c81b81771cfa298a1aec91f00d636e43a18caf06b9170e30189cc8b4f180c4e2435d8e32169c2e1835d22763cf43c289ef107e2cc44108d2b1e8a1f04329905886bb3e5c34d87b91e7a27344fb86770cf20ed430190db12a226cc4bf825510820bc41c4887d10d2236402584ef0972046c25787f306ba1b42657c06b0e8636e448f884b0b4e170c657913b07963cf43c289ef215e19fc340882310860294204845d23b932be657897f136629144fb869b0f7219dc33c833921b608fc43e88d912a2376625c87f2995f3cf44f786770cf2314c32986551e8a409c43b45c393e6290452787190b86290434d8a4f12ee24f44d585c1249a3d14695883f23aa210c5b18dd90f62492c22e91cb1409170e4bb893d135619dc33c85c11e8a484a2d3c3bf0b4e170c65790cd22772da452250cd8c0a1e14629863d0bb2175c41180f309c613642048073231e4782657c5c316d232ba607c60d2182433426c918e8b871c644d5893d12ee293c520869b0b86272430185c119be4a5444f8b6311d1170e2408a410d3625dc49e89ab06ae170492692492182288a2d3c7190b86169c6078f97948a1e1433b867918a61a1c32986550fd61f8441182e9058221da607c3bf06ae095438c869b0f723cf44a2897f1366273433b8679249a375c4a88b7114da303c5048a270c0a4a3480685d6981f1a6c68b823f1cf621f402c88d92276133c27745a7935624f44bb8a4f1482272434d86770cf2180c2e09295113e331c4738bcf0b4e19547cb45c38ce61204306804d1a124334657869b0c1a19cc2e1924d12a22eac60745c38e32290444f85c2a19b430486390cd1ec1170e520869b149e25dc49e89ab02221c642e0924d21824a8c94a85c2a15f29145208821183620fc78188430c7a28043d88bc108ba472a121c243215d49be4aa8288a4bf0e744f951cb9b4e4a046c65049873a2f9a7b4c3a91391304e15781fc923f01ac6dc871924be247c51c8a35141e1ee441f87b9147a25ac4cf8931209221042338eeb24b5247e38c891f148229145088c130f0a3da4410883f1662210c32986550f8211a443b4c13948a24d44b789a30f0a3da441086870ca61f843e0925a923f472c38c8f3d135624f44bb8a15182627cc1d7926f0b8233045b18f691a56227c48f4c139e7a25dc49e89ab0d361c649378c13249a43044e4525f80d636e492f8caf948228d45228a1f195e314a92fc71924be24c44cf896b147228f450791110f7220848248841107e1e2c233925aa4bf1c6495191cb1e7a26ac49e8977142a49bc5b18af30d3620fc42184570f721f2c4d58a4f252a497a684c7f71a12463a951ca231e7a289a1a4ce1d06922a02915c35124554a861a88404a53f0c0c2004e299c521fca94ec01b01ed4a6e1df821f0511305e60b9224a5332a4c315862d252f10fc153918b0ff2101258cc40b075e12120bac17516314a563c886cf058a208a949d06f24c14a461ae85c8a16f039485b528f854e09fc9458908a51b10e410f834b06f1428e00f86bd21454a2e10982a505bd4a2635e854512c94a1e5008b431421484e6959212a48b193c4a54c8986a649146448014a50b342c29e876c9a170d2c6858072a507478c420528182be0d4c9228b41080e49fe34082ad0029369e35f83511b4d49f60cd8692a4870d4c9224c0b88ce490a474c05f150e23a453185a7181549ee8068dbea4971af42a2924aa4f3012413252779b9a180c4c152758c0626f2609cc130c0620fc32a86530f921f2c7b48e98a4e712e4938c3850fe549be2e08f69113e496a936c09d013e1222751c0151d4549ae348868f0336331c47385a709a2156c36652699eba20e2933c8e70b4d49966e692638bfa265a930c40107fe055c92b525f8b82490a92ec1cb0c0641ac34b8557202939be737884105ce0bc412f45c38cee19e42fe864f198e3a3c41288e70b85496e33b867914c62a1c32a8425104949662b086cca4af0a9c039505d884a417441245c18f1e170480a5255807a00ec37f5253952636fa928c7cb1ac1493e29e8576a0ab10a482a503d8ca640f2926c719099630dc0094c63859a318a924c5fd10a6193c66f8eaf206e2092921d057123d48fe268878f0d9948e671781c90d2d034633c80d09e7f160c7dc44b98b0e12e42774bdf95f6161c5ef87d517e63c1c0d382f11e7e298c06d8f7f1cda48ce19c87f2a403233426951f184163ffa646cbf113b1) (q (ReplayFast.packedGroup 6 0x1e1c25784ef11ae236c46684d31cd2215c11d8841034e218a30fca6d13c90a86196928b054e09b482082df1202240c0ff83b518421fc4615428193e6288c7348b1881fb0a14330826f160e01ac3a18a93065a4a2c089924b0cba1b54009866301fa187c33f862d0c561a0419a8e110fea1fe46ca80c9002a17ac15082810a41187e142866104de2c1c035874315260cb494581132496198c32e863d0d36004c36a8719227e02ac58c90410c3e144414085f322ee0a84086854317f5410e30189b8a0830a9c13f4b19935625dc4f989c914460ed430180d918421fc471485cd03fe265416f835f054e2812137c7190daa0a1432e8851010a2c643dc8013106631542048a6d2261021633090631065004e142806b0e8602141e58013148629343dc826f1492475433990411e0e29b422e8a07086e410c5498829065a128a820d0410026293413790cd9492290c857c7b914e619cc821c6330a562562820c013149a09bc5248a4300d61d0c1428085079619845498b07065a1dcc0268719159207fc16f828911fb0c040f98252917710dc549832d251e1af488d426f80d61d0c14280850796013430688fd00d618340098a430e860a1404283cb009a044c45d924b149a1ee43308a93160e0cb49478c30802701ac3a18285010a1b5400989ef04de28fc1f78a410796399c42a8a93105e20a419692410945399e733885592b2301429588549ccf19845498b07065a01f467ec1ff15b333f416f426f8c1a0f2c026826f11fb1e7c53886631ccd09be1e5804d0e32044c925826f117720e421b8b07089614f431c91c5182a0502137c3cb0c7a19743308a93143e2c1c19685fd251623f408481410286032c05f81d10b8e2d043f687f1014a0a840ff839d1c51004e0358743002609bc3b890ae84df22ec009806b0e860a14042804d0c1a09bc41c843712a23c0c2768673229109be3dc869b0902095438c863d0cba198454982b5208217f477f925516e22b642d083350fd21a3c2bc82e504dd41063dc826d1d3329b44fd48bb8c1a0a1404288bb086e2c1c22580610cc214f408985770a1616a470887f50c72393e60a85f6917701ac3a18285010a0f2c02688bb1c9e1e7c5388e6783a605140a180ef03022d0419a86390c6a11547334e4f9176255641c8284917701ac3a18285010a198454986630f420cb49458113002601ac3a1804d2496187e4a88ad909da2e6c19a858f0c7645dc0af808e802718340358743050a1b54042861f148e27cc38c88bb1446197482085d90bae03bc27184d9243243cc1a88f07002601cc22e84f2917725dc49e89ab0d3629cc1ce8bde8c3f0f2c30f8437160e0184330853d022615dc28d8831238a12646ae461f8c1a187c34d83cb009a1c6445d879f14e2074c0a28181249a1bec276852116820cd245dc719022620e434d866115260cb465886fb046213b4144852112aa2e6c19a85910ed5187e30687cb0f921ec44f98977127a26ac34d83cb009a1c6430f88390ee229c40b381d3028a032c0778a230bfa1b3c1068e6b202a19e42688e988c3f25dc4d5863d0cba2a4c51187a11c9e17f4089861f24960424010461f8282050c06581bf0b9a1a4434b84d10cf222ea042c61f010a445a30fc08507de1b5438c8e7d2086102430f8a1113de28fc1d787730fc220fc34691e3090d187e0358743010a39f402690cd0ee2187a866c851208601ac3a180851cfa0134142913b219a284a89dc04d07de39f460488310cc2187c8318773140543363b9861ea08702141f7928300d61d0c142808510a220cc3b890af1cf9187e3069042810b0a140428a43149a285c30f8851100a2a4485b48058f72201285bd06320e71984418461f850a214412e8a710cc620d212ec8330509021636a82850c32187c042840920e642dc3b88a711522063474b825d00d61d0c857c04d2086146c85750b790a2187c4188284a15f01343068ad884bb268c4b78a1113de287c53e8a01075e0cec1b180db1812210c5a9825ca0e7021430f86d5050a1c64520869b249a21444188a71152206342ee8b18a0b314f483140858c3e02141424b19942a27cc58c840b1409410e3dc87190fc2168456c50238ce62df256cc7190d361ee49268ad89b5729b4621cb9513f1248e53888388c3f1b54142806b0e861c6432e8a930cc60ad46219043081210fc16a8b191b560e5462a92050c3e248a6d5c04d0512187c6d58a11181228026d5c23121b5187e58c84570f721f043df8e851b560ebc4d1896f126a287c5008699067641cc5bc8e290fe6077c30f4b19935624f44bb8a41142a27cc5118a050d360ebc230833b1c521fcc1028e6d20462c62821c28510a2198c69f49239dfe29b44ad8a0113f227ec65884651a2e0adc11f89229b571ec422b87b91d0a3cd4500829508160cec8394c43850a2144549866305b234fa491c91b01a120166048a068dab0a140358743100a111c36a89231b5620e467383bf18862e241bc8381069e0f541a680f722be3b32621c77119921c648574923888e0134491883919ce01341df860d218e310c79c837907aa463c5cd845509861482621c21f042a01cc2b785730ad2148431c863309ea17a46218d9492470efc2238a93043e0cb494d8379069a094c1838301094620a416f46d5850a201403587430e32111c4918dab10721dc41df90cd03fe) (ReplayFast.packedGroup 6 0x49624cac9ed0d3627ba4b2c0c3152e18ec4aac5670c6924266118634920715145e08c3321451b6e3fc86db06f124061df8c9e91771a8c6c9486b8a862592433c54316e906b60d681b7028521560bb85c6900b0efc10a83808dab0efc8bc461f877e0dea2d3c53d21c515de19684a08a3715d4319450b8ace18ea278c9fb1c8636ca269cea7082e37a220ac62d246d0e1e37f83870fe50bae90d8a4a845f1af42a2822e850b057c65f827e81ab1fdc1bd40d182120102035c7bd0fb63b545314023a38a1772009c06b0e32004c4cf896b147228d40118cc9146e2bec5418a731e0e2cc433c82f110c6236c9394023802601ac1428a3514721ee401187a1107e19cc9298c66804701ac3a18285002628e451a87b9004603440118a3514721ee441f867309e218ca068c66115262c1c3d0832d2516044c92588f52082319a011ca3514721ee44288a0f181227fc137808521ed004e38c806b0e860a140118a4d0daa27d400989cb01a203548668a490ee6290c3dc82eb142e2a4c16882d7105220bc420845d23f6100c61840d5804629340688a4914860a1403587430e320354857866115262c1c1968a490ee6290c34d86cf1492290c3dc8cfc85d726bc4bd863d0cba28942ff83ad0c4a2b244978e69132a0a863f88c0681a3008c5218a4d00261b544fa828501a229c43d0866305d628943dc82a085d71ee434d82eb140e37142d785b1107e19cc5e089af12f6250433986770cf218cc31a854302a2055471d890905c2076c53242eb965e36fa137ca710cc60976548883481a3034406a828521ee4874089828512aa2c1c29e924f18c218e4285851b0fea393a06ac023149a290c1428851142e097485b880481a3008c0898a43149a1ee4142806b0e86034445d8c3081a3008c5268a43050a214450b80851009008e03587190c32008c3b880d112de290406a8cc907de28fc36687e10fc6256460288410aae16045a48fb904b3237c47640d58e321b5406889ef00262714520806b0e860a1401182590ee20dcc06a8a1f04de0a8641f86730c6a18142bb426f850a0344011871900d61d0c36a801304b227bc4e28a410ee20dcc06a8a1f14e21ec430285d902d206340c386351eda18e441a86730d021d744288843014a117479840d58f420ed4520893512de268c06c8f7f054228046df86730672405c7618adf18560b1473d40d18e3201ac3a182850daa004c01182590ee2095430c826f07de169c20a80d10b720352140c5d90502175a06ac2eb10aa016c4e3901512a20ed40e380d50c0612bc08f84d3009621ac46940d187de1a6c17580590fc2034432886871be5105638c83ef0b4e1a6c20a861f21aa145c2bbc1690bb10a060b490d484df1c640358743050a1b54011877104aa29c40b3826f05020bae3dc869b15e62b243f187e124aa2dc410682e51d7a19e441f428180d61d0c12a82850daa004c011877114e2059c137869b0e32096492690151d9a1dc44e486cf041a0ed44bb893d135629c40b3881d14460a04268899507ba2a4443a8f2d106a231c4288481085909be34d871913e63a144c5891d0d9e1f8c6eb8b71057e031c10742598ee2095430c863d0cba2a4c15a87a11992034413789ee81a30fbc0688415120609644df8963132e24a4510826d076a27ec5f6837315ee2b04769835f150d03461f789f3131627c482189e90c4a2fcc4ac87e312a247547838b311f722d2446f886c8047004c36a828500d61c6408980d119920fbc17580231482215451f402387de169c30f80230bba05a436b86348047008c1f788670ee625643f0852b0b4215dc88a486796e249541f78af3138e28841da825901b23dfc1f78eff1e061c1c59886870cf20bc41618e7a804721446fa80228c3f3b3420a45a793e621544f84023882a0fbc5798eff24aa25445b88867076a008c79691811332133c7818f8d0e0d10561f78ad914450bae06883ef00d6332400986d5050a1d0c38c863d0cba198454982eb134625bc52089ef138a28fc50f85a7076a3084733807d1cd22fb43f88a11180e2652175c3ef05d60a0430f825912c6265c51089fb0ee60cec5f68f6f15ee1f841b984b31582155c90042eb87de418c20a890304da2b6412ccaf31dfe49544a88b711202271c2fe877317da2afc5398f071cd2031c26782eb04b12b664d5893d12ee272452383b517be20fa481ce7d15e649544a88867230224061da80d918423dfc7368f0311ae12e2433c9bd17c6271a20ac9f313e201f441981ff10a20cb456c40d180d61d0c12a82850026034436a89ef138a0ed41378a41126a25bc4d181131d9a287c06c8f7f054243dc50042a1876a0cec5bc8efd06be2cc456f8c2b058a2ec2137c9c5076a24d44b789a30c7a19745498a1f056a169c06c8c211efe17347368e1d09a2219c5e7804b038e047a068c0d10226004c142826f222a14f49278c610c72142c28d87f5046e17da140c9ab127a25dc4f989c9144628141da860101b20cec3f98e2906c616bc2d88205041a105442d899510e219342e6426f850a03448aa40fd97360cd42c8876681a30a1454982b50cc2197431e869b0226004c36a806b0e861c64925826f160e0cb407e85fb05021ee4150883f16e21ee477f89510d36495457985870c3e24041028e99047e0342480c9510b0e1ee477f8b710d3649545798ac90da2))) (q (q (ReplayFast.packedGroup 6 0x1af435f8d8d20460a146a38a9c928f0214034881d0ffe251c81587ff244a36324a3c81d18c246048118bc0810b48543ff8085158e02143fc894702be342c5a0840524fe0a124a3c6bf0d7a1ffc6b989471a762e528fdc60b04df1d04409408584de0212685c82d20c614f480f4ac78ff6182c09e45bf87a2183c563413d86a20d4c6ca8545027a29c44148f58827b08bc94c8c6a80d304f442787ff0b7e1ffc3058068827b342c358879920c604f441c51b1a362462a8fbd089105d47962a18638a33f0f3c71c511b844643d2820c34510b533866708a229563057c1428ab10c753e5e1a5843d1f2e4104840808d23c93e5e5498c590f3e3e5a558c53d08752a5e3d78a97156131862a28c61223647dc8cf8b66a3cb022c23e51dd80de01b43d651d18d620d2c10e8c12a33b10ec039815712f93b6e86989b69a171ac43cd853d23ee3844630919f130a18ec0af8eda953f0d2c21d8ffd06f60894076807290371cec40d450d8f36342a126c34b0a1a10f48e58a9f105219843318a93049a114c7fe815f04fe203c5a5829f233a1bc254fc43d18b22cf43d187a502ae342c5a58f5105522a7c23e51cb8d621e6412691bf8dde044c375413d95260a9c8c5813d236318bc20146959ea60aca024c865179e0124103826489070f444b441c78ca2071c34843158fd20c5424186790cee298c91c8aca89071a5442284830fd10216042883098fb27bc4f68c7d13ed2a9e30b8741154d07ee2a281faa33715143b7518198462a5a8bcc843107e11743d88da6a2eb02440ae86350c76159c6a38c230ce210140c78c8922ea152400f82b2a2eb1514157808aa2df477c507516584461cfc3768f311f5e136c8df516184463cc48aac293051e0bec1295153997e210a8a8d0230505453e86989d296170f1c58544f18fe63044278514d8ade0cd28a4c32d04422b4a8a3c0db0ca2171a89dcdbd22522a1c717913181b6171a894c789041a2b22437c7c710dd106e771841a82cb006c0b2510786a6441a845c801211520be4178d289e8711147a14a8b86a22a2a88fc7a1252d434e391914ea18b1af48b05085878a4312823c5ad21092ee68698bb89d5f37347574e79875a39e2474cdcd11d1374e3e28dd2993b418c64e4f979f2e01ca644c15f191133b67ec8cec82cb411c0b25117813e48d2883c7f924512ade23a8ab692fb0d2c4be50f386a248ea84fc1b1228d3dd600c8f74a1172fec84f482f905e422a7f2c0711fc93d0e0368f4295170abc54550e38e3a227a7a8c34b1ea143361ab89a884771a9c11d45cf80e2173a85bc5d5243142be3ff91649d3f007c74f4def977237ba851c32d2535424e0ab91fe9f8b0cec8e84fb9869a441a7b7c5751f892b764008adc9d6b0ecc75a4b758d6a2dd279fc65d0bad15462a88f3e9d930d5c8a64e77869a424a6b6c0951ad9395e2a88fb89aaf0d2c6ab417f835205fa1f1c4bf07c5267616e899c95a70f2c5694cd9813a027c2454be38f3239da11dc7bd04761bf2423c467108d117e0579208850709ac22f8f6f050641cc3ff860b0bea20645f18ff517361154294428384d6117c7b787ff1b36182c2fa85f11032204c5f184f517363b2422a8e5702560f4c11b828319b218d4549882d10524a2c16f913f0eca03143fd4ec98ffe1ac43cc8ec90ff603140f78354a0e71ac43cc83110dd535164158d451eb93e362b487aa9edf3dbc22f88492049117e3ff845f1f1a0f0c1e68de90c1617c427691bd1dce1ee44e882391ff71c8c3804f8d909e3dbe3ff826b164d117e6af845e9edb3cc41118293051e0cac1294f31843a3fea793ca1f144632fc57b4ed581c60dea74cd1f706de1db273ec3c91c71399e35986e89be70f4471c4d9187922062443c3971981117e7338e991cfa3a6490a8e9919c6117c6c883d105aa3cf46f9445f872a0f1c443845e9d330f0c1e691289cfb29149089286910f193c5a1846b110e274a73dc3ad1981399e1358b009c9f02fc0c080f6954f0f4440c44f1866e1fc4553837a88bf117c2784df5888a063c06a4dc993da1dcc4f84c3193da273c60689e690f719845498f5d05b620ca135c0130e7609aa286cc3d18623d72135c0130e8209aa16acfa5223d09ae00987ff04d60b54286860b17c617c4261859310f63b9c4fc8de9016646f243dcbaf1092372443d4df3941e27fc4f68e0b138537a67738a0084d7004c3a0801305aa09ac3ff850d0c162f8c2f884c30b2615240378661182a18d26ebc2db1e920de406080f685ab0b546eb89ef05aa280400987411311375e16a8a0122de004c39d80130e8209aa16ac0130e760b526dfc1130bad0b56009874105aa36468de912319c63cf46c84d93860e094a67ec7b914712fae04991e4952f15d43d7475f8d6a360a171c01722a50b56009873b00261d0416a8a3d149e1ee400987ff0c1617c42768bea85ab004c67182d50e8209ac8d842d580261d0413587191e7a291c61a89de84d7004c3ff860b0be213d427c8d090a1a48c46c287fb17c62a5c12791fd0ebe1d941358479061a0b8c16982d506fd338e8ba8a04997f11ac4fd4c9f8f862882619c65d19c530c63d1907297e70e644fa4be38c663c9c31d4bdf84420b7a5bac7a504361bba58cc2250ddd2bce2cb854895b30e8c5094ac1830601ca54bc50d152e04345fd4a97a496010428649998aba) (ReplayFast.packedGroup 6 0x10128c0c4c31afd45d635c87faa20f185424150a1802a006401f50138d62296252fc01d003e0d546c0491f8c2a404c07883c9123e18541e48a5f02262062815d1c50bb13f8e19a851e9e6f0f1c946426f8c2209ba570c73b15c12af61a78abc98eb1f447f14a678ffa299a635d201098629da34ac7d10edd17866d98a0484ff0f2464b41f780d209fc34a86b90d761adc0fb815d03762ae2182c6af0ffa13f43058c0d0bee2064095804e83ef01a439a8c6b00d21a5435b86bb0d721fe413f87fd0cfe0c1402285e12142057c40981f7103131ae034873500d213f403486950d6e1aec35c87f904fe0c1404a808f02be2d6623e84cc860b0c140328e8b0e210c16182901b0e2202341808b58860b43ec1828b5901192ae6048808b06a6133234ac27f0d0201a413f87350ffa243c34a8a769267119450c490f8b32167438646958bc214048c644cd8d2a101a24bc301060a1c3a13fc069092e025448786b90d761adc047815f153a18ec2b384cd184619c4159819104fd133624b890f00d21aec35c808f02be18ec54e85670d6e025404984cd20c609fc69b8d2908f9243e24b84cd08ba01a439a8069012a024c3fe8b110111142e1518404892f01a463584970d6e24cc487815f0a1631d224bc0690e6a133424b835118d601a43fe8ab908ee01a479b9174892f133403487fd092e11dc6a38ab8892f125c6a3c73500d1125e63584cd00d21ff455c8d47245205740348f37092e18ec26191069a8f05746a34ab994ee019455c870e9a8f01a479b87fd0c6a18ec6a385670a8a19c4902818f06a632266d48c8898d701a439a806918d61abc35b86bb0d72243c3308bb724213a2e18587d698d701a43fe84cd20561ff491291810ff60fe431a863b0cc631ac04384c324320c2c1838e8a98d70fdc6cd8c6b1e6a022c66d51818ffa48143fd918107f2198c31d8c6b098648a2902c043008a1c4a8c0c6330c6a057453b84c3008924ce03486b90d761abc4994f3786962af2685c8491a21243e03486b90d761adc79b8737240920de424890e899b01a43fe8d0b24724874921918116ce48dc2668837246948ee1a89102899b01a43fe921d248648dc6858b67247246042669235a46a0d4455e52359846021c85584c90ace19c45e391970565133692184cd1ef248b600c8017187148760349239243a140c30591a6a43b19843fe921d0d6e31d491b521d952619843fe91b10ff631d41a89107246a42ac916921d245148e654e86350ffa48d491bc6b90d7630e291ac7fd0ff60d4485590ae8a7f0254049853f0c6548c619c89ec92672d9c5d58045007e24ca914c7130e1a0c243eb4f3780d21adc35d86b9153a18cc8b8804517363cda74fc4f71d3d487654991b1099218bc55592198fae02ea909ca230f6a2882908c33518ea011401f8522a40b2a743199171008a00fc5cd8522a36319848318a930cc629c415391b0955b1fec9298aad0f4220e2635ca7118d529de3898a770e19342e03487fd0d5e1cbc6e487fb06a630e485587130e1a342c74f82470b2e15143eb52018b2e164c3864d8d9b1a27328c9ca97232547fe351874e97672ecc42151df9b5209fc1a8808ca327477c508516f97661c1a5acc35316b13fde7fb8634a2a327fc5008a051e7a2822885c6b1054e3d7c3b65023902e1ba42b480729aeb0ce46ba4d8d938a272479e89c29767478c7d284651765305e8b78a1097673cf450749658336121a40bc6ed05b61ba2266c1fb02ba490c61f808a83f7024404981fa892f024c8ba4283841638a2034c06923ea0a0a034c0690ce6305c8ea41f7892636a2034c60b1766305c03487ff010a17c42fa83cf0216467c27c84f512ca2fec3368d8d08ea0aa41a883ff0ffe205c3fd849703ee13327f8cc9f143d3b1649c8973134e2a2261ec93112d6267c5444c39808a01042fc4c1780d22ecc61e8c170ce6182c3ff8ce51b2a441435e8545055a30e261ec60b0ffe17c42fa84f909ea339489f91fd250211d46444c178d0219fc940847500292ece76280690ffe21246cd8bb3105e2b6c60b847708ea182c6b9919318793b1659080689cf327dc19c89f718ba273271cc253052120be424882f121d37e626d8e029b931ad48154da9a53e10126b9cd95021e2cea685d0af0c7533961a88ce497cf08b48aa40858be217d404284f91a152ac629385250ad60cd2034c06922a107661e88ec480d3182c0348be703b22ac2685c237185f18ec617863483b3076464ec84f0ffe09ba5f3c1d9109e37e20ecc0690ffe076460b860b00d21ffc5f384bd187931862ff8e78987b17d40428237021e18ec31a8093185d303629284c115f12f9e03481d90b7e2ac6558910a958f1dcc6064ab1952e28444e98a131b5230d254bc4650e0d251e6e489f2850b0e5c5f341d98c160762126c2210de107663ff806903b21acc35a8d9502be12f42f885f512ca164c31d41d98c1601a40ec824d0ffe1fec1a88353050a12f633982aa850b1ffc6ca85f1010a12f42618e030c66198464e8c3d101e38e20ecc24d0c161cf43ff87fb06a60d446a988131b2a0f4407c80850d02076408785f7097a1ba459e882b10523fc2042c5f10bea130c11b863a80d31ffc034834b1b0a2b9c3fd8d811f2e3634940815f15622d04340801519b60ab413f843b087214f454b876a80d301a4042881d128e)) (q (ReplayFast.packedGroup 6 0x14842c78682869304a43a081070e7e303c085810900261c6430683cb009a0d245d084f50a42168460685a90ac62fec264832b0d7a44d465784a10812360c6864f7b949a290c5418a489a1b49645254caf8ff21a6438c812121960dec0ff84090d9e360c51e4c0d8c1a0f2c6068d5d03a61c2a606c3cb01da04847bd4ba1a31e010410a824317f613e429085a91fb60de21a4c10b0212041c30683cb009a0d2409081d317422fec38584d7008208541214ba1812a2e8400f84d704a6428c0394ba1a31e40121a4cc0f02521cfc2658741020e004c30683cb1aba032c0768f7b09ae47f40ed91db1b72212c25285fd0862172471e87ed0b5a16bc5198967133624b451783491dd915ae10a834d088e43c2094c10b0c1a15ac657812909f22fea094c60d195e04a41958ad3042a042427a85eb187115ae083860d0796013407880ed02422e848fe856b09ea14925d0c01f042a3cc45d0801709f22be22b5d1fd09ae3f6c039832d1a19041e30683cb009a1ce48678e39020e2fec27d8caf0a4e149407891fd0b22136c6068b6c820f1ce41e5804d219e183408381b703a2022c6ae84f701da149c292856b1ef73f6c2bb80729c73091c19582909bff13ec2d485229b072e444124d0d9c72019604a809106560a4403284a0995f0f2c0268d5d0a4e14940e9856b0e173f6c861807282530f2c02680d502520a4424a86d58c1a3572094ccaf07961fdc1be82150daa01340e88f7b009a04a468682470e16018c2d485269a1b094c04a85ef156132be1e5804d0276179c6ae4c87876a0cfc0668364986f1abc6434c338e7618447d04bbb888e21244194973821242648558faa8daf0d2c1bd8ffd01e60b6c039457b884237fa1b9c6b11ebe1bbc112821d1c8e159c03942ff8cba19d44fe425985fe293c52587b5248228f4941913512fe18644ac92350af6439c3a78c051082395c176825885ff04ac1b982fe8c5b048c2f942ff9472291c619885105fe324c52a42ff8d3a197431982ff099615946c4877122290bfe32e86330a5618d479f8fa70c1202fc9278237088e20e43b8874d07de200491b82fe86e704ac619865d0c6621441b98a370e4e3b3464984cb0aca332461b911486e704ac61988510cba18cc29587b512b218d43028ecd19261d1c662856509b242dc51a8181017e32f488a8073227e2bdc3fa82db08ba43ca17fcd83215617e2095c12b0ce647543578731259d066606d817306c5065e0cc8197071904ae3398d0d0ce643b4339812b0dae4402095c7490ce62eec0958a3905fe1cac4ef86810cfe13f41718ba515550bfe51185fd148e24f44bb89ab0ce647e4421845d0d0219fc40082e305fe4b444f942ff907e1f1467f87c714c61a743ea8e2f24d504ae33991a10ce64b34400867f0d0219cc0958c0523f2241423a92d0825719fc3408673180a28848fc8905086e11d4316883913e20e7417084750bfa269c4b989390ee245341b982ff138e1b4c09580ff1942132c0e692551eaa08c456e42ff867230ac06c8ec3041a071c735412b89fa0e74400860d0da6147c29080ff024e1ce409581cd13ba12841188f8f05fe456a5ddc7490cba32bc51c92d30e322eea969c6730d0219fc40082e305c2291c34e89771356197430c91f918ee20fc67f90f708ea1f143b892d114c61b3c6c489f31162237c3ea82051cae0a6c3a851a18e4e4b325ddc681100213f430291a11d9a2eec3a384d9239d32be33987490cfe1a048fc8c05195e2412968c34b16961fec0af9254995f11d421b8caf0b5632847f04caf995e18240548f3f09b24632967c67f100213f491452cd980a28da5c1ce6118cd118e0e28b8308c54b2e1d089caa593089437542e380320b8a963c14b24114b163998f4ea58726ec6ba89e4920b006400a801712094b064e983bd13793c863c58f20a57f132c38c86f0a57b462422952bb82ba30ba916c4cb0b993b8e30185fd137d394e0858e529c7b28144ff8a091ade314a43cc0152459106e7718e3d08351ef63de8878a57307cc1254aada3622ab295bcad303d6094a95ac14b07d14ace16682b2a5470c6c3bc87e286331de418c87e29e2b35f452692a3147135f66be8f1513c14ab600e92aca56317f44fd52af93f62824501901d14094ab627a8f32a5572904522901d147d42e65cd90b8959749b45658a87081a1212954c40d150d49e618e9278a47b1e6491e8be28313128c254906f1fb60b740c484589c8b102c72252199e0a283a555c739243118b6549862d15554a9e08e89828263129c09884a29fdf3fbc31d52a593163bec4c352a38e56277a1ebc28d051e0cb41eb4fd7933a3f5a764ca3d16e6291252bcec914ae27d283dc73f20f54a7e1ce83a913714a6e68084a0a52f0884145528f8e621abc40b4fef8b26130c6174b9d87962e72561c21d1fdd070e0e18ebc857b0af45618e56a34744d48d15287a4d23d747eb45578aba155c347528394961a7451e528189ee132293fc9f30e4e27b2939ccd7107149665278a45147a1ecc91a52558d721aec0464e33844a38ca929c6b1102d493e31a81690bb949366638eec84371ad410d86eaa4930fd45598838a4870f147d7415b82b630ba920ca4f0e4e28f291cc6b90d76022a370c6e1022548d63b987e0a43b0d4428e4ca783a2329a90cc2470e2148460e48486a38b0d2c6348439059a) (ReplayFast.packedGroup 6 0x190469590e588921ab434850cf802e006400a804517f63d6c4a586050be5430e8618017003200540228bfb15a2182c03486830be5430e00b8019002a1ffc3038d94910f119444350ad8032005c00a8bfb008a2b52851cb9501454286619896c893700642fd8015002e126c3ff8d94893717ec00b8019002a01145fd8f3b093617ec00c8017002a004c847c683227d126e71d85fb002e006400a8045007e2fec03185250bfa44fc847894b014a139c24d508f8fa62004389508d802e006400a804517f63cec89f80a50ce62da4171507d970e028a6adc06d054e3cd22d3c7f70fea117467982a720fa01cc29e85a71ab541f622e806f02ae2cbc7fb504b9002406e0528b8d8f720b8a479c015002e006447588c9006a252c92285fd108633fc2388cdf10a6209422490e491d334ec3dc88010149126e3418e3b0032005c00a88f50d361c7426588eb119200d402290a10ce61b343688a7318ee1dc4163890511e2126c58488e9170e210c2fd80a308ba365457c87f709c64a4a24dc1ff002e428471d801900c6005494c8c591d4e0e7410588f3051a0a3c187849b01461194825449b886e126c41d48e99e7a170466f90e316c62e1c67f88e91d1d22865c688a1200b3ff40344b8d971a48527fec84f1cc93e9e3fe8737109e204a7b6c5db0ae233325c6cb8d14313d9640085eb037229da7b1c90f14ee06e479d40d781ae171a799c7ff172539d61e38b1e9b0713f46168ebb0b2248a26b5c7fd0d5e378c698ce750e252b4e3fc843b18d21c542028da90eb642b2469c57106fe46242ea866a8d8b13842ee899d0ddd0cf61df928c801316b424e88210b8a0b240bb855f179e218402f888b11a623e400480dd06b60cf456987f28013002405886c509a90cf62e2855f1cd20cf45404d2f801202bc8238f1b1a1b160c2984cbd8ce6324a657c06d0cdd2e365c68c929943103c9544c0d8cea28ca5a8c6bb24724954047901a95fb06d442149199416326450d48a19432326451946c1880a0ffc0d98cda86631ec46d5424d88d6474a0dac465141904367a98b510801031630387ff0e8220640ec8c0d018a139c3a08caf1fda3374414824c818b181c3ff874115fa07640628fed0bb63cfc858866519ba05a400d801d017a03048e78b5b0ff6363c33986c1223e47ca062c74103b21ffc3038afd195e03143ff8ad509f22d6c0868683036a11ec27184d906620afe83182bf08010cc68fa8b5a821b19cc27188490c0e1ffc3a388a10d0205a471a810d23e504f650289ff12a22802086c13d20c6498407acda908f9031630387ff0e822bf40ec80c50e8e197448c81b91de903163a081d90ffe181c57e84d9195e212465090830a1203140368667199a34bc7b291fd1dea0244198908d0cce20e43fd86bf19cd03162718ca12106363c3ff8cbd046e1364424807301ea34bc08680c5002a34c44168da908f103d611b88490c0e1ffc6ca80f50bb220b441491c90a160fbc68682aa9a631ffc65e8849003634bc08680c5002a20a47a987fb0d8236c43d88b7d1a1b29b417f4ca19092181c33981b91dea043c34185d9012a20b423e8ca123e533d631e8fec8a170d442854ce1a3c201ca450c7470cba2282657c7ff04dd30367f085ab192602f408687470d0636b42ce827321292bbe3c38aee857f0d4c90e425795921f8c06382bf04ae083a5d0cb91146618fc5134ad39f221aa43c9433d9e820cf43c985a98d561fca2ccc99d20f9162e7b180f1105a3d7427185de8ad732fc6704513a4021522260d149228108b6148828f065a08b21a4c4f709b6148a13dc073167a33d2121c7f9099104a60718132820f183402040438796013495b8290808301041e5804d02822e7407181d10086041c12185f309ea44fa083c0430082423a021c107008201341e5814101e2032c0218dad0b32163c39f87390e82004c29084cb1b72476c2fe85c90b5a28cc5158a291e7a28ba021c041173a074402683cb0282038c12191c7009a0f2c0208b9d03a2090c0a080e30b1604a40214243842a090c00b4043820e01341e580410282038c078894b0fa6010c4898add0c9e09ec39f88f518a6008213dcf6d15f104a600f87d31e7617dc3ff8683002645548688d30820f01045ce81d1009a0f2c0a080e301e2162c223856b026604a427a810700e6087c1968ad30e721d045d080130d0504a60948041009a0f2c0a080e301e2162c2b584f5026504a602085f2820f135c29085a9229a15b441c404187960134306810702521d040098c0f0212042c2c58349088e15ac02084f5181a34247998bad06f21fd4090821f04f601cc25084d70982144c2904c0d8c1a041c09487410026303c2c58349021215ac02084f5021601343418ba1812a163c1298521214635aa547c5750cd50d261a48ba10983042c084810702521d04009860d0b16058c1e5804d151e0cac183828921460854039804109ae14ec27a84c109912a3e5fd847f09f210c41a58405054e0abc039804109ae2a3a5d0c3490c1a04a43a081070e7e303c085810900261c641e5804d0f4e30345d084cb199236e48d18b911de53036306858b020e04a43a08013009a007c27a84c10a26148426b8fdb00e6087c85191a904a5162e1e580ed0a97074c6ae45138a2613242b1858b0a95130627a810b020e04a43a080130c1a01343fa84c1255a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1252269c34b02c636a423e8c5a8937023c046808b218512561a583c906f6038c0768feb03ee1ffc3078495011e022c847449586961fec3e986bd0216058c4be435f869610f41af43d7869610f41bc837b1302318c079835fa0e2401a1aac34b087a0f1c7dc91e106f61b5c07580f30f3e3d440b1809103660acc80343178c0e13f439a8c9305c736b45584235942a301441f8a130d6e115a0d2c34b087a20cc41a8ae3167a1e940c29189043a25f2099c7851a29029622688328147349450e40458cae00fe3c08820806b3c84543401986ca0d840bb82c91f7500561af8015014a20fc339880110f1005e2ab85c4802b430c71d803f1d4604cc05183b90e4a126c00b8019002a011447588c9006a2fec11c846520a60e445f487ef0fe20d145c383f510821bfc33981a50f96298c43985f310ae224c25781050c0a252c2e28edd062e38ba099c35502662e3441f867310f104ce11a80170032005409988f10de600843ec87b90b4e314211ad0c31c7600fc7518725186a2412099c03f002a006400b8235122604cc4c48ea6846b0f5c00b8019002a0b8c4a5849b218638ec01f8ea30e4a232401a823510860e9c11c9199072208b43f789a1070e12bc8774235a18638ec24d803f1d461c9411a8b630032005c00a8239074e0f5c46c82e31296125437f84d30b5e13ba269c49b218638ec01f8ea30e4a005c00c8015129608e437f88c9006a1fcc4d084af248a171224ac94b119200d43f687ef0d4e1a941c7885b015a49142e3423587ae005c00c801505c6252c24d90c31c7600fc7518725119200d441e8235074e08e41168bf10fde1a941c7885b015a193c2e343d787ae00fc75190c31c761c9400c8017002a23ac01a823908e211cc1fa887c87af006400b801511d600d4420884316a61f2c82842e38032005400b82e3218638ec01f8ea30e4a1fbc5f8804517f6412c56a42e3a18638ec01f8ea30e4a08e41fa83a705c6006400b801511d6232401a87f323323f2435386a508e221f41eb885a87eb2d8c3e485870e010f5e01f8ea3218638ec11c83a7071e04047e8860921190b8e85682e3209620fa171d0c31c7600fc751822d8fe21fb43928bf1107a46620eac725186905fe3cc86b11d4102a639986af0e25018e1d78cc0807f00fc03187b120fa19cc845901a80c7428c01fc019002e005401f8133161205fc4788bbf11ea02a4339867500c623bc4208879157620041eb89048153006400b8015007e05fc4788bbf11ea0d5c6ab84310152430c71d813316120efc42188f308ba368c0ea8c6c80c7006400b8015007e05fc4788bbf02661ec403190951ee905fe8618e3b002a006400b803f02662c240548fd1075233fc47588c9006a0d045368d030dea331c77682e28153041c01fd0c31c763a9c1ce8ea70032005c00a88eb119200d40bf88ef067202a4761822d11e200fc219843720de1024584854f06c235d44118d2b12961dc41638bcf07ea24144378841107e11c433b8cc687eb403429e927b0c7219cc1fa883f0f621daa01fc019002a005c753817f015208b447888ef06be00fc48284950d6e018c56e449590820f5e41f867310f21f642d3403f9d4e02a41af8019002a005c0bf90c3045a23c44778111007e018c3a28841107e117433988790fee20041ff801305660b341eb435f85c6005c00c801511d10d5657b82e2845b0ce47618019002e0054475803514da32cc2358c7706be36cc3d88d0316a619cc531908b112e22c4052819d1e0e08f41f58ce905760a72054cea70672005400b8019007e2fec0318fd101520f2c204836106c607fc0658289092a04ea054c01700320054054891306aa3f441e58ea702fe23bc861803f00c62ab42698a6d11e20ffc5d28a930566397411687390025134e00b801500322ab40108ba902fe23bc3d884d31a761ed423587f5120a23c46798c39212610025d4c019002e005433c847311d22112556ccff08ba134e19c84d28deb1efc17144d387160e3400c8017002a23ac01a884110862d4c3d886731b86422c05b80a50dea1fca054cfd11d4e005c00c8015008a23ac01a8bfb01521174420884316a61ec433986790be6422c19c838b1b86182405286f5005e252a054cea70032005c00a88eb006a0ce47e480a911e2134c5568a6d08d60d8c0578e9481530d547e883cb0032005c00a803f00c60ffc05482b3174b0cb41668288955b006400b801511e2134c67440a98e8a005c00c801506aa3f441e58ea702fe23bc24090c3007e0ffc93082a70a9e14f455686b10152004c5f34aad854e126c00c8017002a2ab493d87fb0ce62e948704aad86723f2469588eb119200d44a5924510a620943b884270ece3a3c3d88d6086ab005400b80191d4e05fc47784810ff20cdc3fb8c2f06aa2ab40ab8ba92186006400b8015122630e40958878987346c44914c2f88ba1fdc00c8017002a210c3398c38955b1fdc19b8015002e0064753817f11de430c2408355155a2c245d4cd2b1f9221e47e8849b002e006400a8045006a2fec339883f10862ea417a924521c92ab620187f9103a2ab409591b119ee20e2556c7f70ff22ab4617417f8936120400c8017002a00fc01a8bfb0c3219d458d8683107e117417a83391f9231dc47890cf1fa20f2c8738913086e05fc20080210fee34ea0bfc17f02c6060409d50e78cea) (q (ReplayFast.packedGroup 6 0x1e646d28ae3001e06441b94ea181ce022a74ace4f06f52cde4248b369ccf1ffc8224df586960d3c72384bf01150cbe25284ab05fa0cba6bcc18f078637d45858d789ca31cdc0ec41f9a3be36a40fc835386a6022a71dc611202538361f185970ed137de34d86a1048100d665a9057006903de04980f69ba30d2c2024d9d8ed2165c3b642878f9e0a1a6ccc7690ede15a42a34d618bb215c42ed4d57863a1ca412f42578e3644a43c482569a7707dc5908d259a4a08d65c3883f16fa08d43d88eba9a4b19cc33a8a2f1a4a299c5154d258cea1ee467bc1b5108133ce20283ff036611f2670cce71065332e3ff91fa995341bc42491f698bb10dc41b8d29109220bc3cf908898a303a40454c49886e0ffa61cc33918b930be33c924c953b2f0454e808a97f71abc5da86eb0ae63fe25f4c2af25412f9e3e5846d10812ea63528e0c974b139c83d4b978356064a5c6cf3b1eca469a594c7b5138d2c264e4860114452b4e77191b695a300541259136958b1abc398890e94ef0b6c114490f921e29da287c7330a1d252e4a58a2891eb1adc2b48d8f11e92aee33a8a28955b3f6449849a184860de24c0c7f706f1201623b83fe8f5f1f3c1f8c7d10029073e23b8014811f041c04741298ff21ae435d81291759061e3878ac50fad023e0e787391002061c223808f077e2dfc2ba909b07020dec402870b0ff242ac0c5871304ce12aa0e7c187088e0efc1a78bad06f2039c16d80730aea2dfa0c3c7391002111c1df81871af6073c3fc834f010e42ac9148093121e32a20e7c447077e35ec0478bad0ff6393c35c8f5123fa487c6b141878d6e1fec5388829039e061c07386b718ea1e641f88447077e1dc41a6834b1f5242ac3d7870d0f6223cc250830f18ce2104758846b0fc61c9c503494b8e4e28ba479c1bb1995073e35b8c7514e2111c1df838106f620141a5834f1f5242ac3d78713039e099c47947af8d6e00546358d988a1f1abc7d740878ff20d341a7808687e31ff439b8912811f0efc047828b0ae615a42ba83f10a1e111c3d783789227212459449058f6a293228eca29145a01f4517450f811e0a2c2b9857507e2320c1df851d048a085435d81fd0f4e1d642eb8739051e143c388451d811e0a2c2b985690a391ebe10a851d8116023635c92808117022c046428b877e368c7ed8ce0811f1ce428e87f7069e0d343fc9205077e1364641828b0f560b6c047428b8ff21eba047c7ab065a0a2c12384f725021c3490087d6811b023c04680148a3b14741a687f701d61adc90284d909ee4a0447ac7570e191ebe2b492808a3b14747e083bf1e92461c3d7451d877e3d240308cdd175a20141a78d9d0a3923ce0c981b3094123c60a8863891df41bc23b84a691d728943228a3091d308e466a48c985960cba449c675187521e6508872513a520266fb8cb2900f17f450547d3a01a431a37fc5710deb064433746df840a001c7bf836102ee374236ec3c5009a1cfc11192431e6245845da87f7069e136c9024023a01a008a36bc039007607322efc83f05ea210a2abc7371311134e39f8b76897b1ac43cc88310dd2126e2b88b9689171f74245445387862c121aac5730bad02f6229849b017903de04a847c817b114c1aa855701ee212424a834b087a12f472780bd1b521ffc23e8d431ca1114e24a843d0696446c027845307ae03dc00d85570ffe1fec57384d302a602fc59e837b122e316440788110dbe19ac2b6852889a70d2c21e840512fa01b403882d10cd6316225ec3d701ee006c1a5843d1f9601c4036866b250d126e1aa80f70ffe0f5c2ab8849069610f46248607018a11ec631847d080a0254061902888a703dc2ab834b087a03ac624837b044a204466e85d887af03dc00e801b0aae21240fb86ff153a407c1f88f971c690d5607b801b069610f45a580bf0b9e3f2a07bc557109212541a5843d093631641aa83d708a60dec07b8e4f19ce10146d48c5b0eb611f46a181b7097a201c3fd44bd8ffe17d2229c55707ae0d540fb849b18b221241a5843d078e202425e845300de01b456987fa897b0d2c21e82db18c608a480384050d820d7c00f81f1036601bc673847d0ede02542a343d787ae126c62c8799087a0d2c1aa8557109212547278da918b6117423e81b715a21c1a1ebc43d0696126c62c855706f6245c40486dd0ff50d5624d8c590aae10f41aa8b3d0f4603cc36b891710221b9c2ef4355897a126c62c834b087a134c308835500e61eac07982af1f950d562ab84950ae615bc79f8355009e0f5c407852889a7155c25e849b18b20d2c21e9007080a06cc269837b0dae3f4c2b985a78c223cfa269c34b080a2044262c5d70bb215cc38a44bd893631642ab8849092a0d2c21e807100da1e8416886d7200e10141af880902ba08dc23e87fb24aa12f45ad449b8aae212424a834b087a20a437f8fb50b4e33743338f370cca0b34151804f06f2234c24d88111012134c3fd8093098a3f0a2d3d2bd03da0b3424d86f5031e169c1bd86b310121fea37ac49b01ee01cc1bd8fcb0ae2203c7334557887a20d437a85570dff19740fb46f5887a20cc41a8575034a0d2c00d85a71a7e01cc7a880bf1fc9169e036818f1f95155e21e8833106a15d40d2834b1f6a0b4466e8073257a063c0f68fca892b0d2c21e83c906f6038c1bc8feb03ee03b41af81ed059a) (ReplayFast.packedGroup 6 0x32221a9cf5f02ae1e741a9875d0c763d7c0ab879b08760d2c6d48d43168200521a9c6b10a1a4a1212cca9d0a8618ec0c2815f00e6261404540e786a20d4a044c0150f9e0222010c33913e621ec19b844706f207fc5d680cb149a1fbc12c8a23108a18fc51788390ee20b6c01086cf1472087472e87a3233a247a010ca4d004228e452a872b011e277a010c719149a08741118b3d13be03b40738725009e00841b98a4084b30ce44f98447066e3d8443d8bad01e6248c0758259145e19d47f091d484b3248c40e8a4d10722cf412c487b866e0ce44f9844706f22eb443d891f8682281243dc63d019629343f8835f0fa6288a1afc18f19ba197407582cd06bd21163f887d38bfa171a36fc44716fe20cc0c7887b05b629c42ba8f6f0cd516ee3f688210b761b320c5c575094a128c0c582d700e512562388d0310890bf617e90968887074c7f9426b81de197c2ec404184d601045178af300d20f3c8508a39088627cc5208617092a0ce434d83990e3e384a221c3cf0fa6247c078844301a9125658f89de808309ac56d826b079e01046af8a38808309ac4248a4f008204445798a41067226ac4bb893d0d3612544ef83990e3e082c1b0842708521fcc7148fc70dbe3ee224ac26b079e2c7a020c7ff04d60f3c30b89f300822bcc5208969160a293c33a8c7719c60d2c2188f430c3212546318ed5086237444028162966f07ac12744959e7247ba135c4951a4e2cdc13544959f4a09ac40e89df142a185c4d58977127a2f944f983c909292ffe0488cf297cb0e7c66044958ffe32ea135caf3149e2f944f98ccf092a2df4339867504d628ba5f2c5bf06ae46f45278af317ca28bc5f7c67516f92f9630b80691e7e2d442719062976f2ebc21f8a9119ba20c25d7c8350cce34fa5c7cebf109d1f3603f80810f992d4630a80870cba1d1c0778922966f20744274af38e6a1b4c1a781098212426255ec7351ddd0b563a08b1f06ae0f441e689c9134a288c16a81f71eb628ba4d2c0c50e91246680685d70bb243542718714921b03c47be48d18c2232ea407c74102b6021c3a4c6070ffe3854336c5931031144e0ad86110a2515363fc8bff0a99030e061863b22be42c22c9c3cd109d144e4a183cd010e3e9a1eac61507a2250a1a7cf7516d90a0650589fb242630220adcb21010e4012061c01d0126056a043c281010e2a4c2c983d50a261134061821f078e43d41c0834f2135169e1a68fd08b3f013c77145138a26021c2c982810cc201a439b828d14ce13f43058bb70cfe3f8a043c0870b270a0403487fd154e030e14080690e6a299c18292ce810f030c73a828100d2021c0618abd050201a439a83048187167c06187490c65030e2cf828103ee021c00e80690ffa169c2a485950b2618d406185f88b4f15a4939459f850201a45d788491a2220d40278b070ade30b2043c08707ab0a047e98068810f021c1ea8ce71072060c31c454d8d721aec04543d5810e0a0403487fd03ee0f542a6917501151536043828100d207dc1ea910286ef1aec3fd4087850201a43fe859f06ee14e404586bb0a9a20e40fb8baf19ae021c3fd459f8502351a2a6c28100d21ff42b483770e6e1cbc3d58ce705ba20d44078dd70a270a040fb89a486ef0ddc8c08b510a250f5e2808d7e86ef165c3eb8af30122495463542d9831a0b641bb845085030a042d390b71c550a0632e88370b3e284c50a83d713ce03143038fed199a274c14080ef0a9a4862140c65d0501167e3088a970cba175c86a815f0ffa48ec26c8d948a9b13a459e90648a2b417c66e87a51fcd0c1e18382508a1311942424479982e286211ac92f1379076639e81d9046a0a3600f801d0ffe182c27a85f10bee06e46b9427d83ca2f9211ac2351fa61ffc59b873d19962c7c134827d08f20c1c6c983510d6a07cc5c78cf284fb08d458f826919961cf413e86b503e607d41468bef0dd509f611a8b1f04e61ffc39e81d90c163cdc27c80c51fa601a4129808b04fa024418090d90d0608dc4684235846a09f2146cfd30ffe2cdc39e821717c6409213ecfd3018a01a43ff8b370e7a2c7c30590250d621e645f186e904fa3a642728d8f1e6d08d60628fd300d21ffc59b873d03b20a343588919018a01a405e8509018a01a411a8a2b036a3c1a11ac675046914264e38a2d1eb627c2146c0c51fa601a43ff8b370e7a48940458351042e07f49158be30dda1bac48682a91996182c13d84e510560a342a685090a2a19b47f5801523ae167a7f5c14f1a8644cc2004fe5848a2b727e9c6af1bc713f47ba8de29fa30d3c8558d309f87275c2d689d49f7316cc4384e0b9c1627ac62f89e49c17382c5058f5b1419382e7058fb5993227f27d4ca0d08c227f2064c0c901153e5e96189fa9d133a244f6449b893620c27bac60b0e6a13f4533859d17193d961a5843d122e101405f818106bd238e2c1829b116a238c041867d0aa137d627086ee91a71e643588011247a234a698cd310e19113e227806d0f32397400891891af30d346fa41c38d22070c3474a8f906a2a3c4194ce1889e33825ddc849088e23545dd8d3f0f4235e27a4c3cf113937560768dd49e6f0b8c2f84ee38c161cec61684fd14a616445584edd9d3248041f142278d6a089a75dc34d1d4f0d3c04548d391a620e2751ccbf19450dce3578349229a16445b6400f834a))) (q (ReplayFast.packedGroup 6 0x3a43fe8afe872f03a41cb827f13c90e5e07487fd072e28247a4831701d23944126830515790e5e0748ebf1832481a18bc4fb13f20c5c4f28c1916a203141cb831709f63aac07444fb81d236cc0748d9b01d2364c1cb8317009e1cbc30884e70a4a14a427d82269b2728144ff8a090f0a3064410439781d20c5c4f28c191d7e27e41cb8b51978628221cbc0e91d7e27e407483d513a2281418e831713ca0e5c2048b511f690c5e6c98ff5062e03a26c9c97901d135fe6c2808a983328146bf89fb01d2364c4fc8c19141236ce4248c258c22309260ccdb31b2627e44e88d7f13f618f4074861112f238c42eb83c313fe306426589e50e5238fa6d9cd9313f235fc4fd80e91b370f344bc4d939afe27ec07487351b26366c4d289d09b3703a412a8d95809e0c5a6c9c0e91afe27ec4bc8395090209340748d7f13f60f544e8831d09121a245c34d7f8b7218fc6b789fd01d235ce0438d198d6e0d3e39a834e81d303a40348d7313f9310e54c87ef17e1089e273914d066a2ddc3788071044d03a650080e913a228143918c43161e400a570cc3315c103a65028d19079a03a45004d19a142310a671c6071a312ebe359808a8b332ebc2cc8da4988728045028ce30f7228246b989fd01d6310a6b9ca0116d628126aac61510311bde3f786f7071d351e33a91f29a5f081465d8f40963b16241748cc68c47182c3ff8b1d009e1cd427e8f36810316b431186211a5e052404085309817196406b4045a0ae01145e78c0b0c522102544c5c121c62a2220ec789083a08347a58a749a4f1f04688c4671081340e0998a0499af19e40cd8690999f19e473f40098012075a665c33f01a60d9265dc7ed0fe238a2654c4d90bad322635c86bb23f906860d081a722cd32163028a5898eb06e4853425780ba095a284c71b22750e5e1cb850888c71c84231457b875615ea635c72724692ae60ac8ab8838f17fc0e34c4d8e3644a23decca9106d057e38d87bc81d7366c043408b81d6022a0a9c153011505660ac808a81c3038404540e581ca022a071c0e3011503e60af808a8183030404540bf817e022a055c0ab0115007600e80f881f7007407d4163803a058a00dc01b02c5043e00d810e985b13e45f2c60d0be52e3e4e889f9217a28125bfc6e50a412d063cc802316733034703496981ce2b9a48dcd21123520564f5898913f91d7e02089c889272c3c3af88150e761ffc3058d5f10261234249491b9d0a2102249c73b0f321dc435889691026124c48d8b8515ce37e40734b0f8e7638ea572c457108120563cc875f102a1dc40118ae5161e136c07386b11c4d2cae49e89771356293c02089f313923e9473d8a14961f1d7c358873b1c061bb40f78e2695cb2b948de481598662052572cb2b2306208407490dc92db28342d68a0a8ebf1ac473387ff0ebe2b941e1896c95cb1d7c3ff8799102b213c570475f8ffe1e6401187711d221cec427875f10292a7633a8a2a920719d44eb475f87862cac41082fd1e4e1914286ca2f1c4a27f217ed0dd143d055625582fd094903a63dc8daa80471dc47af825900461434074879d0f361d7c3fb890310462084204863d23e619cc31a871502aa0dfc10e808a8ebf008c3588c850ebe022c481c4db249503a601182590f3a03a22f1c107130d1436011879904b21e748da9113148a03a635880e90a8a240c2809105232e1a52074c6b110021fec3af8ea680471e6412c80e90046448a074c2591ebe059c3b880231dce46f4490898f12b627944118427104233fc59890270ca62a22011c79d0bc614343cd87992016008c10b8ea480471e7412c85e3004640347af808b01d2376a2f1c79904b2178c54e8ae514a2281c4fa8a25161e272a572c7710f320964572891b9236448a572c7990a1a182c2c9c9430b262b92587c0d9073640fa54ec5e30a1a1e6412c8a9d15b744b45c78e58953b178c286879904b21e6c3ce900b0d6239445038c770ce62004729891f98ea02222f1c7990ee2178c4fb885313d1178e3cc850d04b2178c8918a09236a0e7440088411b661ec411890be8bc709643b885e310a627ea2f1c771183514363cc82590ee2178c286491b90a6460a2f1c5e323d2246c50087b90e421f8441f86871041246e60d89ef12ae24744c5887b96d219dc77e8c2e8bc7293c5028c1b13e5143612c850d149a28144f9806913121cf44d2450d8a1a096403491908a1b09643ce900d1c624642231c72322ca2782221c15501150d4e65f8b38856f1c847c240238a8a1384011425984b20d4c0fb425984b219cc4218f5f04b2055c22e82b70812100c20080e7055a441215bcd55056d0dce2328a0a86a709647af81570f3a0dca15bc3530f3209647af81570f3a293c52882b7144e0dce80686390a8a1d7407384051bda2b9c2f18b44856f26cc4bf89f7128a19cc0b385fd06e60e7480b850d0c7a19342218465083a0adc48d8e2f08c6298a221c9b3128a0f740b38a1908860b147dd444393ee0e7419c8e7906ca032c221450d86721a4434781970b463af420e82c518721ab21b9c6730bfa26cc4bf894502ce0ce41ce837315be28644e68363202e032c221863d0d221a3c0cb85a30d590dce1d784650672313480b8fcd1236121c04b81dd038a2ec212ccf5f02ae09645f481910c6909667af8157161e039c3ce8799153a0964045899d031e) (q (ReplayFast.packedGroup 6 0x3f123afc2c7214a078a397c3cd1aa5037e1cc8417183620942b080df23b23d145ed875f127a2bc432a887510c222d444d8ce908d60e6c7f48acf1e5a3c5c2abc07f0295037e2ab881d01be2b8451a8cfd14d9155e40e80df0aae1d244c440df979634b406f91d91445037e20b88250c7a306c3b88d2b0ca624a4034839906760d5c1ee8a1d0e5e1abc37581ff191e0d9c511916d1dc208bc8c18861042e222c055839b01bd0e661cc80cb1c910e665e589971d2226bc03c807700ea01540288053082e0cec1b18367072a07fc4d583990736261c4c1861507aa21dc79e899f18361cf46a987710fea1baa748c41706763924065912a9cf71e143f54e499796265c20b88250c7a1b1e30285d883c71b1c0f144b38966392272cc64b104938fe65685ca9c1b13645cc85da9b0736040454d799ef200526b5d1711c6a18e21adc35b108914fe611853e9537057454d4c0d9d761fea294c60d0a4214a427e80129777324c2d581b9021d2c0630290c11d9a176c6b8804f011601cc27a8ea895db1cc400943478d420d1c3f947b78b461edc63548f18e7e12f212ec25d1061231e105872d0766231c75382c11f220122463c87510e2231c43492790859204e0c8818d11e21514064474782e605dc08f459781ca176a2c9c01f0d7e165a060c7fb03de03043a385db109e044c40944f181f218e482c8aa08927124c18b884f09e239944818b7c89e34014249c3c3062e124c39a80690b26476c5d0890316722bb451c875f145e29042ff85ad0d3613c2576cc5316d228d2481cabb18ca19d46068f3d1455164e223884917763384547449387862c0218bce991d2239ec40d83170b26013c6c1881b062e240c5138a33148a16b4249490390362e8418b82491abe0e544818c8b13d5240e124883f1082240c0d38471067231944128429084e19d45768967145a28ac75e87750e461f82632c675145d124e4fb922714950c5e74c84931cf63a6418b84938d621cec1e18f3118ca124c37586e9044a139426d8d791fb638fc0394c658e760f0c7988e9f18ca35ac27b85051cb230da18bce0d1d323afc18b4e0d8e76124c3588e0c9d33206c74c4d838ffe1cec3578d829d33213c71043758d620dd47508f5f0dd5383670686ea90371cec74c8ef91e3a3c9c79f881b00813cfe1e98d5e9e4f1ac45f187991c1b25843748e0d0ed93c764248e209df339ec74cc73b017a3a6483980869d331cec05e836f049229b4074436f8d622f8c3cc8e990dd20f8c27284db012a0dbc2cb4ed581ce1fea74fce9f1d753aa62b685208b1b03c42c64e798d6e463272cc79b1ebe3f6c71fcea102c137ce07285d8978b06cc00d45978ed21db42cb85468b272f142c94adb981203a22c9c0410b2616e4619824915b638fc13f8cf703ee3aa40744adb9be61ff40348cf68b2709245708d0f0c2e200c03481f704fe164c56d481b810e092440d8849186633da40dc0871866206c72c83cf1b2306d47844c338492322a570cc3315c236448cf884e9b232b84850884f07860f340278226826b1cec2738ce3026a242a595c611216915ee045837a85ab0f3c6aa4249849215ec52780871dc60fbc3fe8ed50cea2cac16a8e81122602f477c80e896572cac1f78ed50f620c145b64b2b84923b541f78041134a36522bdc24900820fbc76a84fb049215ec40e8b2a8af70924020862307dd0f461e1897884930fbc3fe8ed51e3a20643da824914960f4473c8f1d1b2227741e78e5f245e15ea6c8c3ef0ffa3b546c88e8087a339e41e883ef12863c7630b8e789ddf1ae435d808a9cf31ed41248a4b1e3a3a0459487bf0f823bbc90982eb0bfe0364667839b104a39e421484270f163b1273cd02f207e39e45164eef87de36547778e5f1b360fba78eced507de1ff47778e5f15ff0f0c57f4eef84920fbc2408ffc8493021c7718eef0f6a19d41244eef87de1ff476a889d079e13ea771ca2f0f6a28b276ac73507dd37d653691509bc329b409e4d378e5e3782550caa11b5218d431c859500292a860ae8aa096eb1ed44ac4b4596a2331c3148f1c8d8b34dc201458d8b1a08945a285db06f6138475d458d86fa1b141c0445f81be001c22f422789ce1cec30885290a4a163411346c58ff21b1475d444d99ba11345ba4baf8d6a2eba5bac66719ba2cf41128b7506fe1fe46fa8eba96eb33741128667167a17543778b75175d3aae42885149d4f1e2453a41f589fa1abc40087310e2634c40fa87fa9d4b2004369860d02162b148d34e7f939e279c69089b920ee27ca73dcee71cf307dc0744e679a422102728ca4f05ee292a71fc70723c611948a7922e9c7706342014e2b85a2100a70ac64b10e1384e06c89c49c17270406c8a1a99eb1b3441084cb19e90aae33a82aa801319140044df989f2149a486c3c51219259623489649a37192c68d4ded82ba29ba6edc6810cfe00526ebcee701d116a61a185a88213200479d85f1021604244874d519aa206c400d4d519ce206c40b14b6396c61f246a84db38e66004a6c9c39d06723f22675c339073a30662148ceb1049018e232806296a319f483043978d361fcc5a783591045056e3648f9c81d303a439a815b072e03a427dc7fd0c1613f479b804f079a250a18bcd5f1dc60f34027415b89f60e5c4dd831701d21ff430584fd1e6e3fd4027827315ba1adc0ad8e0a89f7) (ReplayFast.packedGroup 6 0x1abc075419f88420eac66c4117822e26bc0b7c0231356014c03c805500ee014403a8ec50492027c05087e71dfe1dc43b98719152a267a08bc05300aa01d403b807900a20c7c61e8023033e26cc0b781171d8a2f6c204837901960e5418881e8863f067c4d9805300f2015403b805100ea008c76286af063e2fec1ca80eb13550c7e04f80a10e3226ac3ba87ea8623026c04e83950782047c4c1419f862205bc06581170136027408f8983033e0de41e081e983d2264a188c39507720de4223899282df0c444c183bd02dd0c461b383c106f9045e1d3816f0196045c0789262822f200c04d809d13062b4c2d580ff022d05be011816f13660dfc0cfc409088e33644c9416f80a601e402a807700a201d4762837f0812312c4d540c19aee2082011c801018226cc0cf802302de0c444d786b7063e17f43018997181e260a18fcdcd1d6619cc31e864113362f0460643118ffa2bfa075c09f01421cb407581ff0f521baa0b7c99302de0c7c4d7416f818226cc04f807900ee01d402a80510142014c4d5831102de39ec61e416f804609540b74311804626ac12a8729133e05be13f859e804703044d9809f00f201dc03a805500a2028402989ab004630f43c287290fd5008e01189ab02de067c35b809f01421ff437589af0ee21cb43f54023862226ac0b7819f0d6e027c05080230dd61ec43b887e6804705bc0cf86b70dd6008c47a876e8623067c35b839906221c3a1ccc16f033e1adc6ac43118d6e067c24b8255257105be4c5825500f201dc03a805500a2014c0ff8311187a08ac0f589ab018226cc0cf86b7013e02843c2872902de26bc3fe870f0f621f92188c9ab131609544b0831103fe067c35b809f014205bc4d787fd1a6e38043b8870f0f621f9a188c1ff0dce26ac0b789af0ffa1adc12a839914fe3b5418843998d6e1da43b687cf07c50c464c4898e82df0ecc075c72d1ce503060cf86b701d6267c5f18799097a07fc37484cb0182264c42489af13561cb40b7898b076639ca0b7c44702de39744cd863d089a265c2d685fd0b89030624080c084c72f8c1b7816fa3960c42060c255033e03ac4cf80c110a212f2060c79917c61adc3fe82631e4e25840b78a7f01823a62131c7fd0d6e1e643748be3017a41cc76e416f8f322f8c35b89610ed21f4471187fd0d6e1e6437485050e2503ae0cf816f135e1ff4075899304c60e541db88190c2e260a131c19f02de26bc3fe80eb1326027c04e8263017a263c230848884c726ac39486c304aa4a92075c89d20f203ac48983cf132e266c4c58f5b130505be1d383991326200c4d587290d86067c35b8255013e026c05087eb1dfe4a9473982630ee21ec40b781ff04621d9c41c870f0e2218f42b389811b1e3acc1e0865d15a50e6640189ab0e52027c05084810772336420487eb0ee23d9a1b3c993063f0ee40f4c09f013a078e2328488833f067c39a83a7135d067e029805500ea01dc03c80510e6230f4400871904aa4a9473981ff033e26ac0f4837f0812078a0f4c6b706963aec4c784f71361078e04f80a119b2264c2238e7b1365068626c85da833f027c04d871904c608c4739873104aa4a94400805300aa01d403b807900a230f435b8fcf1d76067c2fd85010e2e17c463a85f6833f032c04d809d023e260c0788997033e1dc436585cd0b9218f42d6822f1335067e38c809f01421fac4d5416f813a1024223848b1325037e5a4831e81731ac4964407f92561a4203dc3bf171100162a280e68007037c20b882500060e746fd40039836105c412856102de0b1c01483990676218443888751136229c45a898904aa1d7c3f9800303c6001400381df07ca0fa4237814a800b05bc60d82c7082e20942b08399005221d445a8871114e218444d833b04222f6c90480b9029601fc0cf8d2c8007000c03d800504222bc45ed92c681bf037c60d8417104a15840b7802907320cec6d786191a5643343af87f302de00a460d8417104a1584163839910c2226c06f835707ba33a405c814b034231da0f1c16f18360b1c20b88250ac200a41cc8acf1c2905be0b78417191e037c1ce8a4c82df037c1cc8417103a0cec1ab83dd183620946258ee10ee215843c281e90b7205bc32581e3191e0d9c013886110ea222c45a845f076a0ec48598a3b083627820f1c16f082e312c7708825183615841cc864b005221d445a83e70c3a22a419d87f3219a078a0b7c3571352155c2368c1b0f0a105c4128ee1189605ba2abc3dd06ae207406f8c1b0ee21e140f490b3147644b420dc6b109a507a61cc80df0b7a2504512841b115e225482a88eb082e209460d833b219a155c0f483668b7b23ac60d87851dc2105c625882508da43340b7c55702de3f141f381df1c3e22ca2abc02918361e1420b88250ac23b8462583990676218443a875f113622a445a87f304220f9c05c81df241511b620b8825183615847708c4b07320cec6478367076a009c0bc886110ea226c44588b508be07a62de80d30fe6155c236846f03d24ad22abcfe91702155c0f448eb882e037c4128c1b0ac23b8462583990676186424e864b11d624a44b1886110ea21c444588b5219a2b3c6478367076a117a567c417104a192c60d856107320cec5678bca9a5b3c5c7f443e7882e0cec1f38fc505da3c5a5e5c75f0fe529964bd894114c92b3e30e85b303be)))) (q (q (ReplayFast.packedGroup 6 0x3a2c25043b18c1a025427c8e230a3e14840918c2d0b3a0ec4114874303e23eaa1d8c21d0db6365c07143938c1a1fe43fb834b069a3aec68484f50ce617dc0858683124e47e204fc447065e027c052437d81c60dea17cc2f911910d9e22389231cba3d0a18fc5c71f7e286a0cec3e507d605b40ce426188ea33e417c84a0807b00f47b041e98b5a18fc3e94037874e00da0d0c21901c5047e59e920c81432d34252403b9d76184c01d40378c1a00dc083834b13a231dc3398d08813f12ac16b832e807b3aec01dc0f1034100de0838c0f13aa17f40838c0f078200dc01d89d90142047c4f18bad06f23d0c06581ff043200f45498923013d00f6083803c823f00ec607811e826f1aec40084fd173e1c4a08fc10713b2047c62989de823f193c4ea40a1806e0f041bd80e30196041c01d89d9006e303c1e0837903fe318c53b803d14fe027e4ee807d13bd00f64ea89d71f8637aa01dc107006e303c4ea83c110060de41bd821d044a032c07680e3210e1acc4ef80390e0a00ec4ed8463007a004c37189d71f86075c2e389e30c7a316201ec4db0d661ba48118f5f13ba392c627403b89b61acc39884f7177a147c09b85228073277c26d8a6d0afa1ee44ee89db0f3630da01bcc0f020e111c4f184091ee22752018c11f12f600f44af8031006e0e9c1d480a0806f00c408f826112f500c608f897b007a257c0f480370062180c4a78c0f013d00de18f896b006e25fc3c289768063008c0f4803112de324c339831f12d613f408f897b006e25fc01e803b120e34544b38ddb1042208c41f884319be194c3d88aab12a600e43958c8108d63eda01bc037063f07a4018896f06231abc3988c84806f047c4bd803706220e9c4a94311823e25ec188894f04c242140f44311823e0ea44bd4037806e027a01cc96b023e25ec3958f00806f047c4bd803700720c444a78603063e032c08d431f807a257c01d8039071e0e4419b834108ba2eb47cd895b18920efc6314311807a257c22381e9007600e47b08337071d00f608f803d12f507a608f897b03d2257c01ec03b007200f20f4c963023e25ec188894f0c0207a44a9803b006e00e41d483930dae0e3c08d895b12ae0cdc0658366862300c44b781e90212254a130c39d12ad07a60f4811f12f61cb44bb41e9823e25ec1d38037007609844b1811f12f600e41c981cd071e0e444ab833708ca17f40ff895b12be10c401b803906fe3ce4065811b129d042639c84fd0c1a042208fc03112de3994018896f03d2047c6b98966823f047c0f4c03112de067c4af81e38e6a3afc27d419f8902213a08fc849023d053e23282968143254c083894e806302844bd803112ed00f6232904e806300ec01e87210061028601d80a112d62dc44bb40a18142254c4bb803b007a1ee47fd411f9932257a050c0a11cea255a050c1d912fe1bcc050896300d2259c322811f0132257a08fc1d9178625fa050c73d19c60e5436b409f8dae255a04ece8d0442337204dc6b50d66165a03cc7310d5e13f45b6851f0b222e3203bc343208101d625888cd11be13543bd853080ab27ec504849d13f9014e15782a702b2053c29d807280a3195c6dd402380a6008c4c38051163e26ba029c023130e01444d7809f013a0e541e681e313250146029805500ea01dc03c8051023e30f4050871d1346067c04d809d100213f418889970bfa373433985f10bf218340f4431180a6015403a807700f2014408f8c3d01421c744d184fd0e32324c3028673021249da050c9ab00a6015403a807700f2014408f8c3d013e02841d887eb0ee21dcc3c289a713660c444d1831f132620040cf837d046237c44c784370f621adc3b482a7077220f441c8cdd24c90ee60cf837d046237c44c786b707160ce4822898a823f26ac03a807700a601e40288055023e0c4443b411f8046261c35783b9258a262c0cf809b013a377c4cb83bd1306180406c811e877326ac04f80a10ee20ee44d187e7079f1ec452943bd89fa3a921dcc7711356027c05087210fd50ede30284e71ae10df6011898700f201dc03a805500a2014c1be89a3076e30f484a87b1076226aa1dbc37d1346008c4c386af15b90ec63938efe863f119418f43ab8e7e088c1bc87f907332e8c75d437d93560c4604f80a106210d9e218861e863f067c93643118f721c843f4422b8e7e3e820f7c15300e507a607f92a6833f0e741d483a31316260c4c980230bc505be33a91d481d709346514023935601d403b805300f2014402a802310ee1c8c04f80a11dc9008e011816f135e092407589b3010e322c4cd40eb81d6264c188819e82df014c03c805500ee014403a80231d8a027c05089ab0e5a05ba075c0eb1355045e0f7822a81d70c444c5831f135e07a408b87f90e5a3bec39880ea863f0c444c581e9022e1fe418f8de31df50c7e12a8ebf009e0c444d58729133e089c18b4311822e0d2c4c7805300f2015403b805100ea008c762857d135507a618883a7135e0e5464b411783d20c7c4d7811703fe014c02a807500ee01e40288c3d0e560e9c739431f80a6015403a807700f201440f48c3d022e07fc18f8e730e5226aa0cfc19f13150c7e1ca8c9706230e944c141e984aa07a44d78b2b062d07a64d587310d5e0e9c075416f8f6a1fa208bc117131605bc4d783b303d21c643988efa83d326ac1d9872d1df6) (q (ReplayFast.packedGroup 6 0xe44c0838101da18342fb81230142035675d83788143135c2908563134100e60768071013e303c3068037020e0f0440180a104520ef4272812109ea1acc26485630a76148409380d506f617dc822833701fe4abc901838f255608e401c4127825e04f2090cebb06f902860ff80ed013e047c01b81070782044410e81ed03d607c409381210252028427684f905521a0c23b8f82814340e4339860d100605543a18525025e02820aac4cb0ae615943b68cc90da23c8a094c60d09fa200479d913702161a0a090c34d01da01bc08f860d006e041c1e0811101aa04840e8810b027d049e1a683c106f607b410e834d003e03b4037811f181e00dc08383c11af6049c400801b080a04a209ec84b02a904a6401860d02220aa427685f302461d0c57c41278c1a044408588050be613b427e82a88243076c00d84050d0616542ce91370ede0cba076c11f0c1a0f040948121034203b40e886831b5a049c09780d50bed03b60d08121023e18341e0813d027e17dc07687f7130201cc16982cd0432128417181bb02c606fc341413d8342048408f8129013e303c334860d020e0f0408586831b5a163c091851f07020984039813d03263cc426d8e7084c30f041c0811f00da0b4c1668d5109420e4c0dfc40522310686090811f0252303c3068107078234240df91a70be6042c1bd8379210e03b409181ff059a0b6c11282d31aa2149481c84a1080a132c22a847f22e6332436891b88243047c094809f0c1a00dc08383c1100613b427e84f509f2098416b81d300e604842fa80d503422602090c12101a208641c042d790060f0408882e31e620aa416b810b002a11d463642d7827e17d40769127130109861e0868303a206ec636413d883208a2094c12903a601cc0e8811f013e183408383c11006212c13086730d06210c27c845d027a0b4c25142618c1a34240df84fd0a0e1d0c36d9090827b0e044c081210bed04de6a885f68253027c30683c1100604a427c85110286051408580ed002a01cc194884b095504a604f860d020e0f0440181291a12469c1bc9087044a1d0a094c3c10ce60286401884b0141047e3068803023e0b5c7ed8129026e004c09e91a6826f183409b813d1a1104de1e0811f05ae3f6c306809f02520ee409b82e3061a00541308c0f027a0ee47ed83c106f6421c8928908861b1834607867f1a1214fc84341378c1a027c08f82d71fb604a46078037020e0f04088801f03b60d34798813709d6147c186832f0d7e0ec419a43b982161a042f943b18b22219a197d039016a400a186c2611bb62eaa094c60d006e041c1e08111100613b427e84f500263aec1718f3105522a6c09442d7823e027c401860d006e041c1e0811100e2212c09e832f08620b5c27684fd09ea0aa417180131e610b8e07180d1027d0b5e03785f322ee30544aa42a9804600c4154834114da31dc23580b51f9216240038dc2855328044ff88e913a102d60118031068229b463b846b19663eb47e485891b86020c05b80b5116a1fcc67483eb05761d2a0dfc60d1a1217cc090837a82530d2c21884f509f2005423a8da919f20aa407c411f83a2027c3068c0f0782200c425813d1a122eac0df84f9023e04a400a41bf8c1a469c2f98013024e149a08fc3c1013e0744401811f027a183468481d3037e303c088848109fa13d427c8013002a0b8416b8e7706f603447ed85f509ca1fd4811851b0dd10b5e011803123e6476c8a88df50bfa19e41a0846b1936214c8358b351dd23864747413d9bb619cc04f88031096303c1e0813d05ae10c41a58ab685af47cc7528c771c7904f604f880310960f0427e84f51d7604a48f9411f9006212c607860d078204bc09086d30026047c3398ddb05c613b427a8ebb01c63cc463b813d025310c455b411f8da6004c30685f3175613d429480e31e622d9a04fc60d020e0f0440184470252027c0e981d105ae04bc09086d300260ec46848c2d0be60de400a84ed0dbe047c59b8491093e318c67c830c8763183417184f50bd235ec07142d7888e20741c080d5175a047c6bd8ebb1a12318c53b8a7f0255027e40e860d020e0f04401809f175a342409582d70cc60d9a04fc4470c1a041c1e0880301da0b5c6848379023e027c41c83670c660b6c7c6409f888e0f043068d0906f2041c076811f18c6027c549882905a6086425080e308ba13d453f91a70e0d0b5e223881d078204ac6ed836714e20984549862b065245cc250412987260b5c223860d020e0f044018bad06f204bc09083b1012a13e46168e231b5a163c2ce85210dca1d0c0948faa87630b5c1e08bad0242111c1bc81d103a6041c607860d0d0600542f98a8f09da13f427a8491093e2cdc071821d03da401c186c30d0f62378216bc3e30782041c04f84470c1a20a41b383b10ff21fdc1a58ebb1a1213d42fb810b0d06365c88c857309b6128416b87aa8763041c1e0809f10520d9c3b8844710062eb41bc80ed05b62cf484383e717a215cc2b783b107ca13f41dc8faa87cb07fc81c8cc90d9e2aec8ea43e3820e303c22383c1100620e41c98bad06f203b433580710ada15c42b383b107c60f941f3c1f101c61acc11443e583fe041c4018e1107ca13d4071821d23aa19d428e43e58c1a147c3a1821d0992038a1f1c4470c1a041c1e0812900f213f44008bd118c61c5c3b683b999de) (ReplayFast.packedGroup 6 0x34a42ba87bd08ea11dc00a8771017a27ac21b87ff0dbe41e469f8a291a7606144eb8be91882092c51586b70f9e3dda121c24301cd1d0e1a58f928e7b2404274828a874b0e9454c47298bd204a2381cb0721f11b8646682608ba323640f8458d8c2a0f242c6458b856614c22a9c773141d15263ff8611172600ec2c545399f121a0a09ac0c5044e04d402742e585ca155a04ec73f01390ede39f8ecf013b0edc59e809c8a6b01c46574377869a0dda193c8010e060c9a266c08b0bb10c9e86487fa85bf21241e942cb90520dac53842bb90720b7c66e4135826a089a159c8df04c109de0798baf163201ca0bfc4e70d62134c0bf425983722ba210dc489058211b20fdc9eb200e27f2000c7210002079e3dc857f107d0006602872103ce2bdc0d381db11ca09843dc88bb23fe208c410817b0576154c30d812f000214ba0f3c7b9169247020c3c7b916921f8a09cc249043504b635986b501c504ae10384271b15030e10a807a802702440ae8259003e04b4009834b099a06ec0db863503ce3fbc32d91c50ba217ca009c12d02ba004c40e865d010e04ac31a40138122057409680131bb63fbc8414013825a004c061815d0122376c7f786350c7a04e4400865b1fee11748874139962e03fc09c80c113ee24cc824413994a2285c5e189f4825b09640fd85450d7a220480682a723160b747c440c384b2007c0ae809108ee0c9c26687f702723fbc13b80c2824b29241ce89f0818711dc6f6815d027218d432d918503ce0b2c19380930c7633142198259003e06f425081250c0a030a092c12d024a176a09cc32708ee37b412c801f02ba06bc0c388811ad614e42ee85d7056641bc8c2806d05962e6409c84a0830f096400f8327035e11dc0ae8091099a1fdc3fc8ded002618f432e900d0cbe196c2199185059623bc2508535030e31bc6538e0c8a6b204442544158efa00620c3c1af0ce6024420a884b174e061a20ac0c10a690c9e23b825902ba15144408e5b201a0a9c8c2425984b2057419381e7054e18d40738f5308ee2ffc4ce84150fea40b43b4441582ba0c9c31a80e703ce3d4c12c81b719ca03242e885f4864f096407381bb03721054193888084b3024c34092ba84372414524401382ba024c10d801304b2039c3948f53080e1fd480681e7110206e41938549157215a40f691be864f05742008f530a7a30fc409807284b30c9c12c8a7f045e0a9c806432789c21acc00f821b0026057404884cd06960c9c15981e6864f205c6d983268567007c048900d056622042ee8f890a72418c0c6906f08b5086e0ae80910ffe372410d900d03ce22040dd86e10bba1ca429c854500e60acc0c68f888e5337244b48ab88dc313844b490d484371ffc0ae821b09c2039c4b491431ea5086e3ff8dc902ba086c7a987f90696205c39e8327864e1bbc16e8e2a843706ec39d8728802705740dd81e70e86086c3948013037605740f38743251e086e0ae81bb03ce06dc370914309c20964073821b01911d0e0ae81bb0c6a079c2ea8aed0e53024c40b92530d664aea388c39d06c11c3e3c1878102511c166da8bf313c11b9e570831685c70b8c44d46e5883e4842371caa3143d1b7e39d8dee8db704cc51a46d7855204a2365c1eb02511ab651a80b3141d01de4ed8f3d13b100c601880768047008c532466980463f52314c0231b81187e0118031118d018e018802300c5002601880230011187601880231689185e018802310f517a601180311639178e0118031151101160188023008916f6018802311c5095e01182568b67008c650459f80462bba0e1c031038500d601180348b2f00c40118c2e8b2300c40118a788b1300c401188868033008c00c420f8046083a2c2c0311595158e01880231c99142601185088aaf008c45c4315804600c418a453f80461e52024c023009101ae018802300d514a60118fb68a4b00c40118c608a4700c488b451f804600c492d451d804600c447f451b804600c4660451180623e42282c0310046395227dc031004618a2275c0310046230226bc02300623c3224bc023206d122e011903488ff00c4011858488db008c6014463804600c468f445f806216ca20cc03111d9105e011886c87e3008c77643e9806239b21f3c0311c390f960118e2e87c7008c0188dd2877300c44ba43b1804600c476043938062008c5d84381804600c4735437d8062008c747434780621ab2197c0311d790ca60188eae861b00c40118dc285c700c442e42d78062215a166c03110b50aa60188a8084c300c40118a6283e300c4011887c83d7008c0188cc683b700c40118862837f00c40118872810700c401180828343008c4304155804621d202fc02300bd04f60118870825f008c543412980462f3a093c023006221ba091c023155104862188804823f1dbc2ca8d9881db03b48cb92b881db1dbc2ca86831b32024400f824a81ab1ce435b891e813f200414383f080f31ae435d8ca480ab40048fe4039877e0eaa01bcc8b14da27f2006c60d181e00dc083809f023e00e42048fdb0862153c02a86c309ca01e400640a18e4a2902006c031174220945198945144e282452281e90b5a17f41a08ba90fe6171405086a7015a003202ac409022201542048ba1104a28cc5138a3d0b5a0d1c05a40a1904a0e3c4f18239148900e61e08039014213d406a40a18782))) (q (q (ReplayFast.packedGroup 6 0x27022e4c73f202516ee34c869b14521cfc52c451188160cec1ee811714620ebc2408fa9181230742438485033617a444283630762458c0e481cb1d350e5e7908a2e82b700344e040cf822e28c439387850b7616e406789eb02b6082c4e089d702120e5c51540cf941a0b1408b8a310e4e1e142dd892d06ae00344e0860118160144094852906821fcc3648511019e1722401c39d07520e8c4f589c1001a283209dc3cb01c204ea3fec35118251e565e18a0a8cb301041374399877e0e62278c6b5174912d610b873318f10d662eb85d909c631440394005976e197400280e709e1089e3ca822685bf0be4201422f92f20b7c61240058cba0014415822e8653337c3478821104a0ca42ad849685fb225c0a442a99e8e4b020adca1b1872045c5188a1b0c0203642e38659125a195c770813d114e1724265881d03fe056c00584cf095e12cc25a821114520d6439688230ee21bc43988c9505f9056e06c86010b8e196432b83b51dc204f4467812902b60d8c79681e10551056e30080d9076a171c32b85c906b21fcc0ad84d484cb11945a98b6f04ca46640f8834511220412132c239209d0096012802904c91f960f58129074e32021ccc22307323eba3e9c4db1d7504b609690ca8f7b0e8c2328fdd170d1e0e19c8f2e8c87020c45e452d8a5a190c310474b9be208cc05a40678e3a41340338ac88dff005434185f51dea08dc2ec85db0dfe36a201fc653007d1d265a88f2503d50c1e4f880d9138d094616688e081f703ec068424f849e094418383091b4d1b6e01580270b950c565e2840482d7132c8184149815e05ac0a4430587921a4a020c315060a0102249c69b246501062dc8069022e19d440e8317092631f43a4804116d21b6a3a4c81d0b5a193c4978d8c860b1cd418a85b9060a0d3a39bc7b119150c5639b85b9062a07dc08b86750e822c0c5be4737903a1c6a18ac81d0b721d2433a873706291d2638d91f28e6f01a468c85128e5f0eac64184e51fb509be137871b00d22ce238dc1e31ff91b9e0ac84008dbf2d4436bc5df04c10f262c081eb24cd09be13783c90e6e1d221e4c26f07923652336c377011517fe06683b884df1ffc30885ff04de1d0433645ff93c617fc36b8a3c87931ffc55389e30bfe28f41e486d7948a08e45b88a4e87931cd44f187ff05aa35544998395079227dc8748af3148917fe30585ff114118b6273809b14b117fe3ff872f0dcd16fe2a3876a86030c0495c44ff9e2212921a6c34d196d0d7e45882608597034c06d86d684d70e8c50a413f827e31920a0c4471b9641e41a58005028243dc66e82a721023d94246835f175905061a58dcb0f3229c43cf8da301e60a2c246891718c6401a002c65d1246055c7ac8005154104fe3dc8a9c81df372c30482cb20f203bc87b843719ba199432e854b054e050407380e501a20ffc248848d027d050630484d909ea1af427f890b01fa14e4316852081df18240a0826b140a27f433a80ef14be20042df40ef9b96182416586df01de03942a585fe8dbf182413589fd0cea372c16585d90a9603442d585bf96d2280227fc4ff19f505061ee826b1dce0f2c02685a314e217fc2a585bf0d7a039406881408bff248c7948b068b7f19942a580fd0b7e242c0a084d901a116fe07284f51cc5168e077839e84d71974135902b124614f458345939926200427e8681121d142e223808f107105963328cdd0cba418c0b2850a8a97199466e865d054a164a1d6c3b31f150e7e1e5854a86d701341e28dd5121906a60aa88bc828706a40d881428667108c836882284e720cc6738a8e822f28bc18a8a1b0f0628a408b8a331e7a28ac13982bb909e3092139c7831452045c1398a32833f1efc1304117862a286c3ff8803022e21241d680e9033e330c5b0419f833e3b9a08bc19f13ae28341cf8d910f0611946518a2d0d6e0c7418a8a1b06d633743d09077090a2704204827f102a356c1538f790d820ccc08b82ba86d7067c4eb8a0d073e1194506819f13ae328c516831d062a286c83b84851382102430a836b12450c5618a85bf017a03a42358a2f0e960c542df80bd01d211ac51785a30f0116fe18a8a2f033e20541d681b51b22328c51685a38d6e2af21d6c80310921b7a18aca330b722e8418a8a0d178627ac2dc819f09250c565198783145228bc139cf3d03c628aa0cfc7ff033e1cdc3058b1f09fa3cec79b91a7037209cc341859d2129067e51585bf145e1ee41d68a1b0ffe2a9c4e087bd141a067c3c18a29125a0c544f580bd15b50c563dc85ff0c9a194438d8c4d062a04a42d186871086211c23481ea8f7b16fc3ff83cd161916fe1d68ba1033d0eb63ff83ad16ba27aa1d6c0c50c0e28cc1d68a2b0f7a28ba1d6c92d12860f342c48a0c833f1ffc1d68a1b04de0eb450d819f018a28ca0cfc3ad1436067c50683cd0b7d067e40e819e8f7b1e0c3d4cf3d145116fe3ff880319862dea1d6c3ad0b7e27021d6c3ad1cea27aa1d6c5ff0ffe1d043d48a33075a0f3444e43ad941a0eb451781cb036a1a5c65588408f532c7c1e68825084228323c1c783141a2c843d483168ebf130c3af47a99c421e0c506884915c11e0e2408e21109e12043c181d91d321e562268e308f0712040ec81351d311e062358f088ebf13fc70846df946228bc69488370aea1ef422e86df0e97328c51646df906e) (ReplayFast.packedGroup 6 0xbc3f985af07d207740888105071a073441e827c83bb286c01e8a2b100200dc4f589c11ac630e407f81dd03990a1e01e8a2b10021adc339809f13fa08fe27e89b082cb045c51885fd1926286a04fc437007a28ac08b8a31006e27ac19c839d0232027c281850102b1027e1ce88010d6e17e407f81cd04621c5c389809f0362100420187631d3a090a0accb8501ce10041ff8159055a371a08cc8010d6e11740e7828704620e2a01ec117146200dc4f5892d007a28cc0b2843706b6286c2fe811908ba073c2bc8339073a3c1c824838b145a08f411f8b4d0cf2122c0f8914711220e4c8198a291cba18f47348c210209046601e8a3306b6286c0b28437006e27ac08c87f50fee28bc3dc883f022e28c439087b91a2e0ffc14a84010bfa24b433c867706de42041f886fd17e208fc24589d704c214245148e5d030a1cfc13d43f1822e28c41ce83390bfa24b434d86a51f5a28a41308e5d248e0b5a1b7ca2d0d460dba08cc11714620d6c50d803713d624b45178721023228b435187b32242301459986790672047e24587f282330d6c517803d1466059421b803713d62da450d8117146228bc2fe86f3125a19cc33c8677023228a472e89690d621e6431e84ad0ebe39a42fc80ff073a047a08cc6730f72286c08b8a310e4217f44a884ed0be217e430680ff1382382c1da81190d121a344228f990fc10dbe33b8a2d0f86210471b875315f6448417884b70a5e237c20b435b945e1ee408b8a310e4200dc4f5860515ee20fc0d38677067211c40f888d905ca08e44eb85bb1bb21bea172c6fd0e021a94277416582ca28a434d89fd006e27ac6e28a2f16d22f9c5bc8b3305ca2542193c0370db9059601e8a33006e27ac4fe833b022e28c4773873f06de28b40b287c30d461fcc37d8a7317ce2de459982e58ba212e204ec09d1dcd048e08592ad01a100f601e8a2e823f048c0e640cf8c260d62056c4270f1a209a01ec117146200dc4f5803d143620745d080ad0bfa4154390892d136a3c84770812f025201ac0678d1707cd033e3f985c70d4e1a94165406b8f7601aa056c35b104900f63dc803d04aa02b408b8a31006e27ac3908481019e068c7708d2b023d068e2d28e1a823f24b46a48556819f045c51887210fc61dc43c2841b145102b608b8a31006e27ac3908481125a28b454187b3007e47047708d2b05c900f64eb8117146200dc4f588030e4224b419c90d3047226b4095838b071e28b451481a3023e1ac43dc8d1713221a9467585050ee21e2c09e82cd015602b42708aa4806f045c518892d100600f451583f10a1a28bc067914b138200dc4eb823919fe2ccc3dc8b6913221c0411681738fde1bdc0adc10109d500de0678a2f0a1a12ec3fb803d145600dc519854b145a1cf4193807a819f28bc286803d07e228ac01b8a3302b6120450d8ba1019e28a45df89d7047228cc08b8a31125a33fc599902716d2209479087e5045a215203fc2c9117e239c215805b02e601fa286c03d0a1a28aa25dca2f097627f401e8780897700f451580371466152c5168c910f51033e3c28b4f019e209a193c1ff169e28a218fc43106960dfc1bd83bf045100f62a58a2d0d6e1bcc01b8a330b2e27f44009044806f152c5168037007a200435b881309fa26c45c589fc807b152c51680370d6e20043fd8801022e28c44eb83a70696169c19389b113f900de2a58a2d145e111c01e8117146224b451583f10f7200dc4eb83a70472436c5148c431cba2fc468b870108e218f422687ed09761bdc50d8b690b8e105c05682d6806f28bc51587b9063e28a45df8036863f156406583bf0a9628b45178a2b0f720fc4223803d022e28c4496869b006e05041a58b89143607fc5b886cf0ee23164006863d13820c7c6678b63091515661df8a2f14561ee4223837b069600da0adc1171462180c0ad454b945e152c40c83f08a9728bc3a283570a963b8c651857d08ba27f40fd834b052a2afc5148bbf13ae434c6a78a2a8a970d5c2408a330e8a15f42ac44418c7a03021f8ca2b022e28c40b2c721145d04fe3338164823f047c1f8845d108604fc42043f1823e28ac08b8a31125a0fc4514844114662ccc2a589eb10c227f41b68b791dd2178a430cda7055e1ec43a18cf68a97045c5188b33125a3d140018d2b13fa178c33c91788883047c5158a2f1c4a27f46d38b85187e2fac220801a87e3047c1f889fd1b4e2e1461f818317d6006a1f8c11f07e228cc5a088610a96087493484e9002121862788ee687e3047c515892d16f22ccc5f381eb07e228ba08fc11f1925165e1a0846b100624b463b86790cee3eb42cb851c823f200435f801f10c21a0c2ce9137023e09141804861837216aa0e0c1c10206046242ec5af05990d666548358899b32a4266485b861606ec2ce80148a6f32cc7618101024507be19c8fac80a70ab41538053002a14dc6b681ee90af409c13041cf88ea073a423c11714621c943958a2b062228a2415c153080115664968a2d1dc61dd46258c7123821f840bd82c10ab214a240cc1171462252c08b8a310e5a275c397c3bf0e5d205e59f84cc9007045c4018a309027045c51883a30752283408389c090231a6c5b185e286d7041c309836b218d1b764f58117073a28c2096c223025a1b72063c0c706860e2a364c1770a5100f608b8a310bf617f43018a1b007a)) (q (ReplayFast.packedGroup 6 0xfec0d98d8101ca03e405f815301ea336c666816114e2199407b85be82c303d400287ff07f2360407280f904de1fec35b8ae712062eca07ac7ff000a0fe40728d8101f2054c05f9079199a07e433740e58ffe3392002c00501ca2fa415786bf000e03d421a8737151903d60728005055e1afc00f80f7205a3662072c0050ffe0bcc0728d810d7a0fdc23d8cdb0ede130c2a086832105039607387ff1daa03d43b2840501ca2edc831882d0aca3fb207ad02d0ffe3b5407382f301ee039488f8cdd01ea00540db90c518a229c449183ed0ed503d61818da915221daa072c2f301ee1ffc0738161000a0394303847b0dfd039607380e505d2032429a81b705de03d2179c2f3039e001400387ff1b021af42a083f70e6e1dba179c00520f211743ff89691daa1adc481884283f3181c7b641618ffe0d2c6c081f9086235fc0b041f98ffe0d2c6c08ce5208a32446bf80c9036e07e466d82f3054e0fb47e542f39ba21dac7e0843a83f31d946e8843b0ace15942ee4005802607e423e80050606374421d853d1cb507e60e791e50a86196c806863b20de0a9c42d84050ff221aa002c7ff19ca004c23e8cdb03f218e42a282e90ffe3394002860705e507e63ff8ce5000a403494481f9133a36c4315860716b60344179cc9d07a62342177c19108b50ba630a8df2850b1afc3fe42758d7a1d6c0a9840484cb0c541ff423d8ffe2fda108c0e9140d06d666e8358822f07fc00840b79a6633ca022c20b1f1e0eb41b081770b3d00be35f8c00800f00bc506804513d633c413a81171462099451582110e3a00bc506804513d6419c5b78b3304c20ebc05b800700163d04697887e816f045c51882651456084438e869b005e283402289eb20ce2dbc599826103d60ebc496823d036a1b9442081290df2266492e8339050a0e1c05b830c836b00bc0da423d8e3a1a6c1d7903300ce083419f883d0da20b5c2578b72842300bc67b8275022e28c40178a0d008a27ac833826514562dbc59981f1112207ac45b88a3075e20f43dc833919e20a1454c8097047a0c84108848906ca072c7654275805e2bf2132c02f036a00bc506804513d6210c3398285043703fc6b241fb866606be0f581af01bb337c1778128808b00bc0da802f141a419c02289c104ea210c4208b5303f6037451941fb805e28340e5811714620eec301892d1fbe108c24482e9035f147c83588a481bb00bc50681cb022e28c41dd860306ae207424484870bd20b0445f88e7085e016c0bd87df0d2d011613a89fd06960d5c08b8a31005e283408881b5008a207421e80dd1d5605946238c6313ae07ec3608bff01ee437c29c906704ca28ac304880106ee25cc2fa40dd822e28c40178a0d074609d44968a1b0bfa419c5c3884116a606bc05885c70ca21a24326821b0f7902c61798885016203740bb9210816302c474142f3911a07ac76582f3072106be3f881ae850f17f42e38845035f16c41864045822e28c40178a0d074606d44968a33050e286c5d085fd10a60e5c66b905d035e20942118b8716a60112143c117146200bc50681b514660e8c088827513fa0d2c49680f1218e430431e8571087631a40b281ff13ae211c42188250cf2108c1328e6f1456147c400803f171628b2022c0450a3e349c33441af835e28ca13ac117146200bc50683a3005e283408b8a310a2227ac13a85fd0c06286c4e0836b050d09d613a802f141a118466b8c09016a00bc5068461125a072c5fe84890d2e103420782e9065e28ba05acb53068202d4003830c850f1d2c4eb427d889a3b3a13ac02f141a1184421802f141a045c5188271081e103431e8461125a19cc33c86770d12302424482e90bd2098409483e50ac2157450d8ecf1452405470b427188c23f7460e426988223f7c42142678c0a3a1a0ddc7ed1f3d06be5c88c53145d0596078915681db2edc41480ec82b320e4076cb5f054e3372054c0ed0cee098201ec6790f9a20fa017c02f145d00de400870c805f00bc5198eeb007a19e40178a33006e27ac7708b311a5624b40978856807b33fc0178a33007a28ac05481650bbe00dc4f58ee11a5624b40ac832f025e194c347415996621b5a054c0a90ce600f46fe8a2a81db049c41f40a9945219cc41f80a90f7e28ba054c02f146600dc4f5892d108620fc17a8f45207a34ac097809f99fe0982017c03d1456027c01780ed02b209c463b89fd0e6606bc0dd80930d5e200421b8d4301ce1404054922917c6099c13484a084e3027c0768159035e06ec01e8a2b022e00dc77389fd086e3e246a1827d01ce0f642808ea482b300f4515809f10021a0c2818ac481db28bc514803d1456027c400803713d605644eb8f05145a1adc13886830a061674076913684e300f4515803702b2045c04f8815086e11dc0d781b91f1209f436983d882b300f4515809f005e045c518803713d609d43d88ee30d6e0ce41ce8c7713fa10dc08c8287012606bc1388158850f00f4515880101a909d6017883e84e31404400871707ae09d4138409f805e31dc4fe809f145a3014517427d85f21282017c327007a28ac3398c93005d07767ca819c805f0a1c5168a1b022e28c401b89eb007a28ac33981650cee19e449683391f5a09840f88891005e1fb435586a9228e0e4c16b80d319960b141b1402f91be00dc4f58339143619dc33c8673125a) (ReplayFast.packedGroup 6 0x431a04cc00520fe4b2c50b408981ce1b9a029c76900a61d9a043c439053e3742042d0c10ae20594682908508763e02034c44d1069010627f84a8800b021c0028317013201a2002c08700d2078c305800501d21ffc020808508a63b9a020c26f0082476a043c7ff00d202ec1e18b2d0e32021c308845315c2303c13781130112290451a878519ea1a643fd4089800a03a42358af7000a03a423583410ffe01a404380bb0c22114c5708c0f1b1a02241d289de8177022405d408783c601a6034800501d23b9c04380898e822692043c16100d20014126860b18aa1ffc55e84fd0d321adc2f887f30ce602245c3896c80d3043407280870e7602f43ff83c716ba2c2c1d5822300d235140a940e5809e021c07282271d3103965708e98810f039405e8087142228d473a89db147e09245638a40810f349407280bd000a1ffc034808716ba093478385ec81cb02f4072816180d234920a9c00501d209bc5d080411686282a072cb0f0ffe043430880e502273aec68484f504b22b52072c6110ffe36142668d811afe176c0a981610a6a3f5c08980e482c300147a68fca82a7001405e865d1a8e001a09bc3711b05043600280bd1e66213c2a48069021904d68d382591e75043675c800681cb1ffc4278b26817b09fc31140bb800a375a042c7ff079a2c1203cc1ed2565004e1af829a800b0014009808504de021c00380790555021600280e5002601e48b740138c1604d40728079000a004c04380bd227a10dc4248837105e34a41398cdd08f6339c16881371c1a099411e401381ca01e4137804123b6039400291350f4e09bc0868007002600cc05d4013802600143ff8137010a246433f8ddb08660a7c0e783fe826f1ffc0738ae9167504d6002880f000e04360028c3281cb0394086813504da076432c4135821a04dc0208134826f039403c80051442287c4ea90d3144504d678e826e821b182c08681d9193904366af810d01ca07dc0038079000a0f4c05e826f00823fc4645410d8ffe467c07287ff0c1e120c0fb8e7d103609bc5d080410f2a27a2072c7ff01ca007c35984e1021a1634883873b1c05043607284e10d661ffc3038d710bb641145cc40e58ffe372407291fd04cd039607280e70192022c09a8ae081cb039405f826681cb1ffc6e440bb8ffe18546df82d48113021c38d40798e36022405d807915e608ba062c9d32432284a05dc08907a202f415d808880f302246cd808907aa001405d834f177616ac14687f900f2144c6448e7103f22d6466686f51b5102ee06280898176010413781f7000a03940448849086e206c139408981ca02ec020826f017a001404489e7142628544e98f051036283a072c0bb008209bc68580bd03ee001c2d687ff0112279c07a8aa7046902ee0f180e4811300141248b94800b022405d826f0082001454280bb04de010400281f71a1d022600281f7017609bc02084c722f2001405d826f0082287c086826d0112024412586b7000a07dc00387ff1daa1cdc85440898d6e00140fb87ff0e6a022435b82ad1ef223d434a410d817609bc020800501cb282c0fb8c99000d02ee00280e5017634a43ff810d1a762df441f86b71ef21ec476a824b2151043600281f70cea001a07ac63f141502ee07287ff152229c409b87fb14e202ec12e8185152203d43ac8403061605843ac800503ee1f6429c8a6681eb039c0728a91000a02ec12e8d3b14e2061407b81370ffe42a407a40f7860242ec20140f581ce13d400281f70ffe043407a88f301ed03d634180f4821b00140fb80e701ca2a4453881370a821dbc1fb80f798ba043205dc0e5152229c409b800502a6039c0d980f7012a02ea0d9c153000a07dc4248a910eb2058429c8a6702190586049859d0b3603d20a9c0e5152229c471381378ff209d207bc0e5000a1ffc07b82ad1daa02ee42481f7021a140405d410d97de001a05dc7ff017503de00281f715221ffc6cc85390ede130c3fd80f7215e100a07bc7ff11e603d205dc0bb0e1903d63ff85f123ce183c574400581ea00143ff8ce501ee04340a98160821b181c15740f783661ffc67280f5000a03dc03981f9021a04dc0b0c0e70ec23b5209bc7ff01ee01cc6c084dd0a760582086c0bf1b021af429d83fc81ef06cc3ff8ce50c0e001415380f70bae333408687f901ce12fc8c540f78ffe001430381b3026e10fc153807101ee3d4c0738a7f0cdd03de3ff80050c0e06cc09b843f054e01c467283f301ee19ba09bc2a707fe100c3fc80e7231629fc261813683671ffc07a87550eae1fec76a84d902c313d412140f581ea0a9c0b087f901ce181c0d981b700e60abe26c8d70836f15d41aa41b38ece298429d8d7100e505860028da701ea0a9c0b0861106b1058600280f5054e33741378161080218f4608416181ea1ffc0028da71b020a9c0a980bf00e605842b886110bb505863ff80051b4e360405f8ccc81eb00146d387ff01ea03dc3fc919b01cd03de6c080f9080d03d60028da70ffe03d407b810d9b0202fc20340f781ee03d400287f90696039c3b784bf0bae18545cc81691c7503de07a8005178e03dc0868a710cdd04366d38b5f0ed210ec831906f0ff21af405f810c81eb333407a80f78aea159c3b540f5800a33345e387ff01ea3b5479a89710cde177207ac00500e61fe4840866f199900163ff800507f2))))) (q (q (q (ReplayFast.packedGroup 6 0x170e7af81d30b86210c63b845d042210d425245c38ce619d430684071aba063c23e458f88ba062c23e42b78b860e7494f877105a20aec1e38321056e1e6442989f6856f4a7c16885c30576074c92f839d0ee24774225858f061e0adc2e8c10913dd170e92f839d253e0aec1688b3d1ebe27dc092800113de1ccc02683c307a637fc03945bf87860b422ddc4070ecd169e0ab847a858719e433b883d0fd20b0c5a4864300b106f612b847c835b112c13d4143821607440d68143082e06f22d1c6130c5916763dc87210df61fcc5b485af0b62161c33c84b88a431c8494f860d0576013416883950e7e0f4c79580a709da00541958acd052103ee5ea80fa88ab18340a28d23000e11545cd85208b1f0e5415d82d1253e013439f80650212010a2b6c157000d0cd63028ecd218213f4649804f0a4215b42c783348b3732f460243b38e461c8411e430386ae0ecc1814597a53e06dc1cd81b284570c4411544f1839e1002115c605045613c4133873f190a1acc8fe91d70be9164e07c847a8b2311c40f544c38986222225fc67308f5126e2be81f686f715f410a42a386f60dfc1118242800b164425f8005093606dc0a982a30e623a7a2c8c4bf000a353c0a9449b8546001425f8153093608442c6cd4f01ce1cc4040449b93120a8e25f8153000a1abc3b887330976078c37482a3044e126a151c4bf000a1dc425d81e303ee08541518ca28a93136c13d813b83a604ea151c1530aba1abc39986e90a8a027622e87330d5e136c13d844b08d60844073882a800b15243b884bf02a6140c2a18005042a058404e8437107210e420d807304420f5c1518be10a7314e43fa8b468a732d1c3fc85390801027625f8153013a140c10a81d902c200145df81b703c608d47838b3319fe11c40f590550e1d0016002857994da08422b3d05f1066106c831409d813a12ec0f145458d6a334214ac2950e85004e176801289c31acc27086e8813b151425f81530ee2027421b8839083a156633a831123a9140e0b081f7042a434c11e409d897e02742ac8160813b02742a284bf02a61dc42b38839088e2c1c27485dd0a060854088816912ba11ea2b3cd070429027610884bf02a6113404e455d8d5e1ccc6a545598622054a2a2c215097e054c2a2831102c114b621c852c8aa70dec1bc854b9c9e0f52257c60509ce3b345618d71089a2c0403884ae8247048c2fa4549800a151e13788408a8b09bc7834543800a322a2a0c675065114f6295847c8a7303e435987fa8a6b19cc6b2401b830a006c10c852d883601ca1eacdd11b5201e2048c09100f20f5225fc6c3097d021e4008c5906960ddc3fd843908361ae403980f9079a021c64483fd1ac9147e83384fb10810ff620b83fd0029144e08481b28a23194406b450d8c1220042fc81690a0219b2284c47d2376001a282ce35198a485c23d4503836613fe3098b5689eb071424344ef8d7646320e2c1c9038a1b2a266d0db1481131e0e589c8898328542a98a12897f08540fb877302a512ee10a877503ed12e6277823b91ae236c16b823b03b50c9637486ef0e7e258206fc23105dd016606f83248093016402443f78a020fda1f8c35907e1044e302811280a700bc02940018eea0002227c6b1089d12de036910a895f186433744ad8c321a0a250c6190cd5006e30c801a82c718640b144838c32151a003c639000d11f6319800688f718d400340f981f2001a221c443000d116e32d800688a7197c00344398cc6001a217c62f000d10ae318800682a30544003415782ae001a0aec15d000d107632e80068837198400344178d02001a203c543000d0ff633f800687f7151400342578a7a001a040c6b91002007c2808d3080af1914040404980ae095a012c02500910fe638f8c2883df0e740f743f78d7a1d7a1f9cb8f04210fc69418ef287db470c0fb40e981d20842089c03b02250f6e2c98de4875f0ebc20e43d98c02302a1d0c5ad0a5907061d081c087af01c438142cb804e0b2a03ac55f00e90f564028bfe87a71cfc26043d180561642107c029041d0f3603891c4878f184c2d14121869604820c5c99d03150f0e39f914887570efc38543498e620d221d2c6b70d290e5e2e181e2825b0f1409643919ace08d2135c26b03ed0d463328f28827f0d4409f40b98f3a02e21c6c6bb1fc90e1e40083d686e32c240fb436f8e1207621b5c6af25890d7e93f81b686b74ac41084359a482078a1aad043036d0d3e56c8214864f46940a94321a25e076218bd00903c50c564a68234861b296c0ec430b94ba06da181cdb504790bd631b800685e718ec00342ef8e421bf213fc1f702c208f4391827e85d303cc36340378d6e00da16ac3a9138900160028e92824b001409242d1800a295a15dc0050e090abe0028f14855700148d94023800a008a14fc0051b3d0a6e0028e2c80430014010428d800a2b4a13fc0051ef509d60028d7c84e7001487e426f800a2032132c0051b7109660029158849700148964249800a43da121c00507b508f600289e0846b00144a0422f800a285a113c00510a108560028a4883f300141ec41f7800a29320f6c0051095078e0028a5083b3001451241b7800a27d20d9c005139505860028a4282a7001451d410d800a2952074ca0119aa27fa072c21523d502f632089f6817700145288a09147a39144f14085810a) (q (ReplayFast.packedGroup 6 0x2abc560439b880e11f2190c6af0e6213f4698427b83663d6c0db407990021abc39884fd0e26294c18487b1000a01e442981e31c4629b441f88410442084433a845d04de09ec21b8157080507464008f630be1063e6bb885283171d443a787c50a5d049675d905b0115048e3fc86bf0d7a15ea07dc05314dd03861fd86bd0ecd02ae0e88526814f172411540618156048c2cb82bb031602ac03081250246078c0fb82bb045640741904043808603ea030c0ab0246165c15d818b01c2048c05580610b2e0aec16881090d621cfc5bb83c303ee01341ca81610f7229b4108884108ba07b433a860d031e074c1e98073014e084e12b8e10831f129421a84f881c302ac07081f682470b440308499160e20e405582d10576165c091841d0cea07dc08480ef1e05048e0c782d109322c1c05582bb0b2e018402681f7072a115421c8073065a042430684f902c214843dc83d704260e6c33981230fee20cc2488c490af10e6e15d8499087201cc16883950b2e0134196818f0212148405581f70c1a050c15d843900e6018416883d704262c1c055839b053e12ac2028d9d0029137e2028d9d085d10163fc86bd01f21012255c43900e6025423a842f0ff242020c7c2d109322c1c15d859700c20e541e1807303a6063c41c449989be0b44255806f0576165c030839506a213e424c88388a4323f493744f98c1a01345ee84f889bf02ac0fb841b0cea038607084b596d20582255c2bb0b2e0424255841b00de12d426f80ab09c3317c10844df85a210dc69f44b58156058420d8d07024912ae1688061015620ec21b821103ee23542be8124885f0a9c8c581cf085e461224fc407039d1066328864d085a0684462439d8c9a3b4c2e642858d5e31ea122d027107e10644204217842e09141424383865a10cc1538bde805f3de435b802f0ece101c1fd8257039e00548378088833f1f040cf4327a04e33fc0cf883e828b409c67f883f0f7e0d1a06fc6b70f9e16ea05ec0df0ecd02ae15d859702120e744f7925f1d0a02ac193814516e102ae1ce838305a2165c25580ab00e6074c74280bd08120e540f68bcd09490e0e1c18125095602ac039839d1d0a02f42048e5d191610e21c1c39d1d0a0c2c24f89ee81570e74742830b13de02ac24f812481571ac41ce925f1d0a0c2c4f780bd0812247468b8e2524a221044f2845d070611cc5c282ef0e020fd40f886a509da0b3405584df0a761322255c2bb0b7e165a24fc145224111660ed88f903d6193c42982c900fe1e4c7748349868e41aa0a2c3831081037e12b8072817b0e7405e80e11d0902f60a2839d069227dc412863d017a20fc06f871905760e74030867308f6051c67489e506be13842a285928693037c1ce806105a229b441f89e50cea10dc0c1c41d1071051606f839d00c20b4453689e5028a27dc21b8839191610720a2c39d057609541688481104a210441f8687058627ca06fc39d0576165c0c180de81c30aec084859681bf037c1ce814513ee0b4492f8a6d13ca10dc030859719160a441a48157087211ec070867307373014092434980e60b441ce82bb14da279421b8395179a15da06fcc8b05a2165c030839d028a27dc53689e503a60d2406f80730523106c12440df85a2165c15d83c305a20e5415d859700c20e7421b8833093e497c0268109052227bc4ca80de8693497c1ce90270e322cc467f81f111b20d244f78e8510820e0c17243498e720aea0a2cf71064101860308596827711c4239837c80c305140fb81b702760c9c15d818b06920184092829b24662ad4128c77104a20764309841d0bae132c6c44251846a16c42d7810902c2079c5fa86cf16ea08141288e5680c30b4415d813b028a062c0fb839514e2018422a84390735115633a8b69021205821cdc3c703a60134070860d09f2115484f85eb08f50d2615d813b0657042408642b783a610e4070418b821209920a2c13b05760e740a2810918f9051692f8145024a0aec1ce813b064e328c1c1810916e227ba0c4c57d13c9051615d839d02760c9c1688a7100c2074c1e38321028a062421c80e113c9062615d8a6d03070424742414588c61742070c15717d2064c07083fb000d04ee15d8183073a05140c48e8505a24a7c7af82b7072a1ccc0268e39096a453400a834918fe04ea0c4c14503060e74740414585760514190822b028a0c840c1929f05760b441e38f5e828b0aec39f8183073a0aec2dc929f056e0b441ca925f01f604240e881d30a4227ba07dc60d009a13e42938145002a03ec0c68064830706dc1cd81b3056e0aec168839503ee15bc0f181ed030607440e980151ebe0cac09281391916301422c86730312062c2b4847c8953073c25141838ade07b40f181f7036e0adc15d82d1072a060c195801508b2062c25284a908d6084421a906f1ebe15a40928139180a322c339858e8953328c42182150ce619d47af815108f511663b881cf183608420c1c4ab0952267416e845d039e210c22c86730cea060c23d456f856e0b440db839b03662cf40e9844b036e0e6c0d982bb05a20e54026873f00ca0054293c10b09f318345ce430f809a1cfc78f42b78ee20aec1688395056e07dc0db839b03661cfc2b787990272010e0268095021213e430680430a4e0c3c2d087e6831f063c36a456f8e7e01341e181ed0b861eb42b7857316a9) (ReplayFast.packedGroup 6 0x1a420becd5b017a10e412e41658ce620f410d904881d3004c11390451d7203aa051c0a31729009e01580270052404448e40c59b4a03ac31e906717f219d40f48f1b05fa1b7a051c0c50f6203a4009822702ca326407589ed014633c20b2c013044e1f043df846519320e8c07581650f121e1c3ee8489038a05c61c8891c82cb0e8c39386b71fb22e1c40087b10bfa19cc1d784fd17a617c43068e7e81d7369421c841b1eba34fa074cb950076287406287b10746200400986b7007613f424389b117a608c44fd82a505e9031691087b10026028c1358fa50026178467882a513e5028e118848680271134051801307de089c0b7840b1b55028e0098cc9021a0fbc01d80a31416284c50a8a0f09822844255817123aa2afc4ac84f9030e0bbc1ee81e5057216f2052c0c517d9028e54b801380260aac074801301d6028c0098227235a029450140e98146004c1138165140a029658d88430ce60b7420d843900e62cf42ae80a51dcd028e01d801301460a040b880e900760a040b88b3120ce349c13088b1044e03ac8d68a0306762c6c4f888331062106c7ae40a38502028c0b8c9251cbe284c50a8a0f13f21edc55f8b791dfa21041f0829904c20fa477b40e98076004c14085fd01d1053608489c281d300ec00980a30502089c07480eb069d03a659890671a4e0984673877101d224e451b91ad14061c9c0b888430ce60b7431e85750c4a01cc26882b50b6613d2074d0671a4e098446f87b5180a328c604867510b20964062ce5716e9028e1408a4702ca28142fe90671086210428f8673116e1f1c51c893d100213f48d385f90c1a03fc4e484c707762ff42448335023a103c206872b04b60f8a009c2270026417c051883320c615c461b40a3844e004c82f8b3d112610e204bcab513e1004e1ee82270076031428682d10146004c26089470bfa03a431e8e69012e24c451c8a370ef230143bb8d2720ce2cc433a81bf038a30f444d841f01b605340be40978bfa130404b877312720eba04bc4c1148e1df4833809681d30924062c80100761dc46738013087a0d2c1e8857500e63f5c09f87fb02a21ae4071401387ba0314051801302120a32009c3dd01d20b44009835f1426285427c8727041a06c21afc35f0e4e3f641d7c727075e349c8338b311a5e1596130852587260fa48a3435f84aa24f408485251391004e1af8e8913e627c44f38e810d9e1d3c5988ca320ce4a8c0ef80128147288c1b780a28a1b10f4419440ba0be159c21c8b3c87a310f4286433b8676102c78c8bd6867f0cfc1e892910da114be2d68647226114560b087b90a8d13fe7d289df0db22902267ce2502c1121e27e8fb2823f281449e85e106823f2408f403789fa00da19ac48920d2121a18dc26103d604bc2cf84d117e90bd64ea893b1aad0aae72f8daa818b0abc13982ab1b6e028c0628a13146e27c44ee8f55075e3e3c105893f099e1fbc35082cb06c903163da8c310fc6031418d8b15036334bc0d840a38146288216cd21317290a964008b8a84571f443e7801502ba0bd412b875720c905c62d6822b0b661614243864702e2171a115c5ad09a23bc205eca71017907f61dc87f281af191c06b40a3814628744f4869d14ea083410281b0812f24f450a8fa510820ce427d8097180e04a20e8c5a7167906c66028ca30f6a15fc0d381d082a34a747278f5081d3283c51b8a7b147102fe5008a031292274201dc03b017e03a44f3833513f20edc4c440e981d200ec05f82271772145411583ef02a2262441f8c8b0ce60bfc16e415193e627bc78589e481d30c4405fc3351d7202fc19a8fa2817f107476684d90c0a176419a806906a200ec649847b224a05a405f871502a206c472986bf054a14342f987f71e6a0b6427687b103fa08c453680e889df0fec22a4159908620fc22e87b102b109be1378842866b0cd433a835120c6181401d8b1b107e11743d88c3b01da13fc0da43358076107427784ff0c0a3b3419a85d889ff13fc831850c89df089c5db44ad9002469c2fa850109de034204ac0950959138e7c6824886ef27b44f8894706be36220c6c5d709b2138c0c6816906ed14160ab8b3c889b07dc155c26f055510fe7408e6686ef418c07384991eae20e20dac5d9031b05a41bb818d087e3e1c0da437792462fa403681b4866b05a400342ab9946085210fcd9d090507460098abe82cb1184502403b80760d447ae413f90020dda034c21f0bb100ee297813f007605945ec806918c60aac20e8b1b08ba401c126413f8556074420e813f1d710aae0e886c6800f001c71a847a83a3143420e85d502de181427e83351dde1ce40e84069844e01a210fc5090a0a175a09fc44d0cca337409f834b18d2087c155452f844e1662293c6730bf2148611b8b9715d11436113883489f3285403e8a0e89d30a142ae84e919ba4452255ca0f09821b3224cc7ab00e633742ec818d1071124630280a68897124433a844a89231d148ea444b83ee106c602867308fa15a412483d78afa08420c0cb1b083a0f5c0c08b07086e112c42188410ce611f423d856504ae30542eb85dd0a1a0fba0c0c1811085115626c808c886b001c5598402857f107441c89230f3e055c2b6859507f6073c15f4181963619cc20e847b086a248c0c086c6886b324c38343d7883a089c58982dd906220d416e847d08f6))) (q (q (ReplayFast.packedGroup 6 0x11740a38385023e288a0a3c00f069629bc8408e4f063d047e6d09075051a177c4218915070a28744f489d5137e24ec19384730672321c08dc1eb01230ee4022405580aa023e20e833a80ab003c0a081b4808f0244023811b011e47e43398675023e3ac402a83ee823f023c08d8091051a47e433a86731706011c13580550e4e47e433b867907de29b40244055801e142c1c68d650872106c02a83aa811f046c0238091028e061c51c8a231392281423583a90cea19dc0478a410d36047a0c3c11b028e02441468675008e0954047810d0cf219dc0c383530092389416a41878cee19e4086828d07c2012477e81f1037e22b444d815f9c4a37c4659834108d60772024caeb13fe26ec50087b902be32c4024848b0a220c6a0a3c11b0791023e04780d50fa20ff208dc00f008e0efc048834b017a2eb47278a6f08ba2c6c1a74047812205c40a3811b23f20a9433986790cee19d42b58187008e0fbc53683f28237051c048828d02e2003c1ee826d038619e433b811b030f018451c8a4713e6272434e833901b21fcc0f78f7f030d046e048828d028e0f74007826d038619dc051811b1d0227b44f88c6b014a237c122411b81220a34030814707ba003c13681c30ce6028c0b88047021a0fbc664811b02ca48c40d8c59d146905963b987d50361046e51b8165147d011e030828d0e7213f46b280ff046e0bcc29590b9008e046c5ba8f131385046e4e383070235070e0b88061029628e452389f313920ce424a80d915be3b0c61581c7107e0b143e28380829705c4030800f0902207460289c713e20ce424a8adf1856071c16284190385028e14683850cea18fc60285df0742028a0a3c091051a01840b8839318aa0f343a283d50ce619e433b83e101aa0fcc1d88efd00760a740df8e41028e226c23d924702950ec60308171147227cc52081ef03210a76030817118aa0fcc08686770cf23bf401d8083116a29b441e87b907620fac51a84131a5e0a721f9c9ff140a28043dc816481ab0e344008d6301aa08dc65283e387f60bca1f0ca2313f638940098a1e87ab0e4c1e443d1858a10621e6c675079347cc1d7c83f07371ec401b43938e8a024400783dd04da0e141a74391873611ec0ae8014870b0a3431f867519ae005c062c0c5107e225c0cf40378e7200da05ec00f088e0d2c5c4854b1759023e00783bf088e1adc047850b01c210e475d91e101790d7e1fd83f70991004e63b867300250d3e19d800f086e10e420d8a7100e60a9c196928b09bd0cee00784371072248c2b683fb080e1d7407381cf18910bf640086b71cf21fec2808134857f180c4e4409181220afc20e82fd0c0a01a217ec2bf083a024417a860502c617648f98169097d0bd6007835105c70a2c16ec7f702250afe04882bf059f19d48fc42bf8122351c0b1c7390d6e0f6a048c00f086e0afc1df8141067a01ec061834b175a337427183d50122022c6d1850b02c60fbc597847c857f0afc16782cb883a0b2a167c00f086e18141a8849900da3834073816f0b56324c11b898c859718140c685d8857f003c21b81b5083a0afc2d38922836b003c6e584370c0a06d4414867502b10ae6502846b03010aae4e289c3092626e2137c26f14390a960c489f28543003c2238d3483ab291c52081d513bd02fe05f8a04831306244f8403b93de265474282ef15ee2da40d3803a8533069c2c3803a81a7003c240881d01a6332c1b182c5085909be51089e904da43aa135cea3144109766028b750ce614f212dcc05194619cc22e847d09e63e3203ec98922d627fc613807c84b3031473482e284570b5c113c88f04c204143c141bb859606ec1b2421b8696090c2a94209846e47f41e6897c83d3287c4ea911d193e26420f2c63f002f19d42d68cd708fe005c2e286210bbe3c94258858a838b0d2c7df41918d361c745998d2f0fe6061e1f4826080631fc44888030802f193400b40c58b5a03120bec5fd144105263fc8d1301cd03a674f8d4e80cf1a743bf8066818b171c0a48f1a81471a3c66b83c880cf0824367403b891649c2009c21b1965003e01d883f007621040078675045e004c113846101d2084201dc03b044e004c007822f00ce003c1374067836e07dc3dc81610cea20f407482110496217c289403b8026003c1178227193203aa007c013044e019c007817d0f6200ec4f38c8b081627e447889888077089c009806702fa1ec425e87190076003c1688799106218f4571819108121ac4051896519163024205910d140a0d6c49089e508a2031415a82cf1b3a23c43ec83f305c20cbc669417d8f3220c457181910d621da43b382cf155e01ca033c0a30076019c4928a0b142a283c22b8a1102cb2dc434d8841070a1672062c2a1228d019e5ca803b01460314168810d15d634e474285fd00ce1ee41d78a3480cf03140518e85007634e400982d1021a2bac1138a391482118c03391cd140a03a612e84390836418c69f40678f961f2433c883d1a5e1b940338392818b028c0098227007603ac0628d39191503166d2863d0bfa112406240a38026089c05187310979028e05180130d6e089c0748c8b14da27e40be87d10f9e00541fe815d04560bcc20d87570ec60fec83180e7016d03a6051803b141628542fe80130d6e089c3d8880101d2279c0b2803b141631dc4fc817d0c7e14bc0a2cf5b028a) (ReplayFast.packedGroup 6 0x1c9c0138b31204e3f240f5826103e222fc44b88ad02be27941ad80ed13f500ee33a8b1b18ee019c65f4025804203bc007401b8042003c006801b14720094523869d001e10dc010806113e60ce401d8a2319fe0ec408482af0506277a01dc9f3148e28e404482af04e600ec3b881828113291c51c800f0796022420e8839011e15cc3d5832d05b6013414982890e7208c41f784cc811f1074704408994720cac01dc67506721a7449e8111107e1f1470787f30b6a33fc1158609040a3112012c021001e003400d8a39004201844f98339004a023c1a7811f14460abc4ef81350416290434d8e28804b1d1400780ef144617f40f2401b801e0084006801b004a28dc7308931004204440078061246227b401d82af13b220fc81386730cf219dc13081f10632434c4488a35011209bc2fe83e51cd204140e682330a49022630484ac80773984088800f191600ec1368931029a33240d8403b801e28dc21b841d1072184c2eb84d901ce096a012c01b00420444007803b001a0f740078061004a09bc0338088804b01841ee85b9008a024420e825d13e22cc4012409180c2025c83a802480770084007800d0036008403083dd001e00c401d826d011317f439380271662409c67f81eb03b6098445f88e501da02944f8403b801e10dc20e81811072117467384350c26175c26284d901ce13ca018c10902dd006e010800f001a006c01889d9074e0abc49883dd0042044491889ed0076023c08f8135143a28d40ae85fd0f72310c68b82390fda1a94238847307ea451c11581eb117e034a01dc3dd0076019c50e403b99161ec4048401b8042003c0448031004200ec00784371e860d9c79c8a7118c61d0c0908dd108ba073c00d8b1b080a367201dc02100620f7408880cf011e047c09a803a818b04644e7403b8e4e009c598902719fe03140f582610bfa00ec45f80ec826b29c400786b70492037c20d842f00e5047e0078437056d03b619c8d2f07d2451c3f980d30771033e1ee811120ea322c03387b1012203164ea802513d1024658d845d0cea45e4007843702b203b43d080ce80bb00340074025a04e1c9c0078481103a0ce46c9820b075a07ac6c58177117e10b4160805d00490226006806080630d3c1ee8021001e019c018826c80cf17f4023404987fa0e42023c675012100c60078437011e19d40ac83c714e100860238da1004200c45c18049140a004c0ea4049804200c40238da123f219e433a8b31204e076c47280a51406004c03340318042011c01889df140a0d042358ee718ee466433a808d148100c60108047006201244ff846b15ee28d458d808c8093011c0108031011236841468915055e031433a86790cee02341f080491dfa38946f88cb3068211ac53680b504c2276c119810107d207f2062d15318ee02448f9808d8d6e20043fd8ebb1d3e0fec280808d0a2e04d2048c63f19fe0312044c047004200c40c0846b001e111c04482ff05d2248a044d1f3010f1adc40081130ff500c66d08c551dce27fc49089e513a226ec6138ec3190e2cc481381eb01220982010c047055e003c21b803100420d2c0438a4713be30d45208089023e288a044c2af13be30d4520834b001e060422e81650e85021e010834b0062011c00780891cc228dc4ec90d31082301451a845d0cea1d0c043816598c601547cd408980420d2c018800f086e011c04480f71442019c08fc11b010f0d2c0078437010e339c09f815114ee3e6a08dc5ad0c7e3efa07bcca30f6a117414a8abe8113011c010834b0062003c0c0845d14de1d0c6318f9b01e602243398675083a492423e4089980a0154033c2af07de332476b40559dde3532022c9dd180a2dd45f68b310cea0af2010c03107ba011c6d0800f090220740fc8045127a28e452389df13e609cc010820b0829011602382af00620f746d0800f008a0a341378171029619e433b80551cc228dc4e189ed13b2210406c831908e23ad42b24055855e0154740894713e20ddc4e78e89204e1d3453a874f00ce080c2de405582ca277446589c6808b011c0188da1008a398464582ca808b06041578027059611cc2388675012e41d46458c05064e0ce40f58b2913ba0eb42ff80448063015408d80310cea051a018c0470236061c02a804702360a3433a81f91b4224541ee800f0902207408f80312462270c4f689d901123b1c6158a35058a08b407b4031823e015402382af0cea07e46d08031137226dc19c820b011232ec1554031823e0154023811b051a19d433b867903f2368448a8673204e07c40c888cb007602246b28031046e18f423d419180aa011c08d828d0cf219d40fc8da1122a273c19c81910112276a08fc055008e046c33a81f913d2275419c80891a72287c37189908237015433a808e80ab011c02a811f028e046c0c3ca3913be288c4f988cb1391051e0078437069603ac19d8439083601cc15390811ba2123474a411b808e01541468da1001e10dc0a3811a82bb28d43dc8c8c82333a144c889ee81ef10644974089801e10dc6d086b702320bf44008b8501ee35a43e887af07fa05741f18088828f07e46d0891522f220fc4218b6916621ec422e80f7090e00ec4ed8a35041630e44e240f7a0320bec94d80f68237405c48a8a1d13d227544df893b0672321c7e48b3102360c9a08fc04700aa1d141ee91791086)) (q (ReplayFast.packedGroup 6 0x3461de81e8819f328c60289d50586409c19783bd228e276c2458a82812301840b889f113ba2884734872d012219e433b83bd07de3b5c51f86a5047208ec172409186721a3c3488495032e06641974089801e10dc00b80651dce00740308011000e006c240881d04922cf4044816703a6055c49c89f113ba28840be81930672032c1b183651d6a081c20c842d1cd2171c42e88c2811f377434b834706720662032c01d002e0044003801b001e0f0c296806523f219cc306847b08fa348c5cd839f07a60c3a032c011000e003c00d83c30a5a013439f83cb003a018421b840b04922cf40e9815700ca064c065808913e22c8c0ff8293051e123c68e86c48113102c6028673019d00760308011000e044400d8047003a019e502846b18ee19e405a8eb0803b006c008804718aa018400b8007003a3b9c8c189d113ca24841ad872d00ce397431e8e69077a37a43dc823913222a6438086a508e62cc425c4067801e1024583836109ca045a023c799001e0cec296841b02410076358800f07861cfc04440178022001c00d841d1d590046008801d1446005c523863f0b5a17f433a89f3127a31dc19c8cd70b52383c12c4017803a0044511863f0bfa1d1400b401d80ce004400e8ee7008e2ad40be40478cea30140238a2080cf004400e8ee700ce006a018c6b10f321cc476c8c3717c61f3c27284db12c2120c3b6401d803a00c4003401d80361ac43cc800f000e0f0c39f804d0a8a1ba42a484db01a10046008855900350046047801b0f321ac464587b10ed225842738010800f006c00389c9057e0ea40698a23003a02444f980e3026a281406c8eb081c7003c22382cf0b5a18fc0e240918752291c67f8a23127a006c3618d75187207bc0488a6d01b3004c1f74091858a03647ad800f0902207420c892f1cd211242e687ed0b5e07ac0f881db117e23dc16688e5085a077c72b805b0f2e1d4200ec0d3000e0afc4e48a230036003c3a2809113e6111c00e8e5d13be18f400b8147023e28146f38a40812303646ba8c39081203ca003c01b000e034c04880e3023204d408f8312826b003c22381a5017a0d2c24684011c9e055c2e78b3d0a5a092208fc801027e0c8208cc2cf0696353c0b740e3801e0244223801b1cba038c07dc52d1c6608943e988d281c7006c00780910d621e6433a8b1b107e2da422e87b101f6098c39891ec8123034c14680071dce038c08f86770cf219cc048801b02320fbc05f840b012e18f441481e9026a27bc4f886a3018904d614686c3028a036461c81350b9a07fc95f4145938e3b6c4e2413581b230842e6839d0b5e135481386e0823f30140a58a208233038c06980071dce0a346d089150036353c19b858d23f20a948c189bb13a22cc433c8c2b204e098410382010a49024607180d3051a0242071c00701a63b9c007801b0f32038c6d0811f0a5a106c09089d11376279431e8119230637a43dc823905de1fb449741218d6210bc20384b6823f397419d84091f2d0466773828d1a9e0cdc0768f97230627944dd840918560364079ce5d03fe18f4916801081db0cec21c813481c7006c06980071dce019e33a883f0f623b640338d3881a7006c13e801b01a6107476740d381c6034c0b740e38622006a069c01b0d621e6476784e704ce0d440bf841d0cce0c945cc821e800f006c0078007088e00e200ec2a11d76003c22390d7044600742279000819f20a40e840898a5a06b472e401d8d621e6426940078036022400383ef011e0a340b7801d0ce6029415280cf0e4229b450040a5812e0294110852c819f0224047828d003a19cc003806102de0fbc00d80cf03fe0884296809718aa09ac6158a6d1375033e044808f051a0074339800700c205bc0b883ef04aa006c0078481014a3154135870705861694343873f019e1bac37886990996167470985cc819f003c2408771167a1f8c0b382e71a82155a052c00f086e102c39f8097105214b42a2832d1972094c29c848d252d025e007843708f6141441c401d803a003a003c089001e023c14680070cea00768fc8c77029609b2003c08f00c20a34400801b0e6602240078d4f000e08842968097031227a47408a6d086e0924073814b167a00742808526812f006c00381ff1a9e0cdc40086af06c20d9420480cb10722cf43d185211aca19cc20b890f23f2130c2b640078d5e1bac5da87a5167a14b4003823702ae487c6b240918cea322c63b814b2425023e1db801a8113006c04483b7051a023c04881ff0442025a047c9e91d0a29b4047409780c20ce400d800f09020d841b2840902ee397431e852d191619d40a28d388123006c39f8be281131e640078733050a15742748be303fe353c19b808900c227a4009808f80ce0d3c4f240898e22102472e857100e610e41e78c8a80fb318c07182290d7a01c43b684a107f50096007844701e61074491402187be328a00dc00f00420034012801b140a0d0401091bd00fa288c63b81090cf20ec203ec02500360ae2012c021001e0034012801b13fe11ac0108ee715ee042451a40258042003c0068024807702d45364025803600840308c55004a47e433a803b0312022403e403b883a18240344025804a0084088801b00c21c9c013881d00763b9c8ae918313a227941ad8d8b1976332c6de91470c3d00ee00d806118aa009401d808984aa) (ReplayFast.packedGroup 6 0x40f46958e6f148e04a409e88fb119e00f40f58677107e1ec4017877119d9014650a8fa50a3500660128019001e010c68a4019803228e2018c0051a2a28f200cc0191a2a0092013cb5100cd00960028a4e8033006c00c8025055e1bcc013806313a607bc0284025800a006400d8945062e46ac50c80bb07ba2d4402d806b00d207240188675004901ae0028a191266413202dc05b0abe15842aa86d120221fb4350869f195a189c44c80af059901a60028b51128a14fc094806789f6344430e401980361204157802700321e443c78d1b03de04bc6c982610b0219ec32084490d26180c31440518f22346c3c78155117a0c8c09e812f0ef6082c12f8d8b1b2608cc40f826108be19ec23f4019800a009c24086f323560ce46c98ee7003219d43be855f0ac23adc23f403182f205ec1b4401b800a1bcc00785b913ee24744f6803104aa27cc3c28c530c7a208c02e801b090211945c3843f22fa210433986b70f6211f423d839104ae0fec0ab80f900a62a2c039401b98a61e14411817b204e1c9c3298cff00a2006c16288cd19d901766298785104605ec813872720ea192402e812f00a22d4400d405d98a6192481387850e4e0b141608fff14ea1f8c3f687ef0d3e3f2400d81f111be0ee445685311bee0e2c1c7883d1b9d0146097852911560d042358df11f5a031c120404382c635da018c00513da27dc00785b9139e1cac4f9878518a600c46398687170d00c600289f718a6273c3c2882302f62474813872b0ca62cc467f8ee703e214a446782c519d900962ef8304801f0014007815303c607dc3c2802390a6076200dc261033e1604787400f800a006c8ed8005003604340078a3d222227b451c8a350bfa02b482a8f21000a28e451e8821126204bc03588d719ae2bdc5988c3d05e20b92007c01b00460184018810d0bfa003a011c0250037001400d8a27143a27a4511892918a6194c32a8f45166204bc0f7809e8037006c4f68005147a44442fe8a3920aa3b847908b3119ae409c61e401b80c2001400d80310bfa003c15787272272000c08480c10146004200dc061000a0d640188d2f0bfa293c4a28b31067233fc813826107d236f48a387f30036008a018c00513ee24dc4f94025800a04345758c9b148a436c4208ec9107e1a6c14c4023800a251452789cd067204243f989e3235626247a5893f075a332c06d861e801f3d140118027001d008e3f78022802f3d146958b33002d008e3f686a10d3e01440dd40179b26178a007cd2f1e8a415491f812907ce0cfc3f9400788fa0fec2c940058062001400b80070cea009420e86c6800f00c4002800f002e001c0a0829e802f00c4002827d006200140078447002e107400381f710720854021834b04b5005e0038089042900160078031088e001400b8e5d01f6001c33a805d053d005e0038215002e126c1084017800e0854002803103ee2ad400b8134800b001c018800500ce084462f81f7099e03ac011800f0d6e0234400836707821fec4148ebb1d3e0d7c07085170a32050c3d74067800a00c4011800f06960174075833b028e20a4296843907823ce410c807d17590176018834b000e003c223811b03b10016003829b042a00140a9803103ee0f5c01182af001e111c1a586cf03fe3ce41bc837f1c9e2d2c2468ce102a21432023c00d051900c60238007004600c400380230496001c02e80470046163202ec0230a05011e0238007036e008c10a823d02a63c140fb402380460bd4003800f00460efc03381f7020e02f4021c37b0421008e0118007008e04e410a8005036e07dc007805d00d21cfc03c83cb08960f0c03981d3008501e600381f707ae001c0ec81b31eb607dc81080a480d3001c0ec8139001e1ccc357838d00f2210437686eb0f4a027202ec3b70047001c0fb8153008e085402e81d9053600140db806100d20584086925103ce48cc2d885af180a34bc33c802280d3001c0ec815303ee04240d98f5b2042359411b82f30a562dd202ec00702a6011c14d8215036e07dc007806902c204349198351160e150c20e805d04a220e2034c109000e011c10a808f083a18142ec818d00d1023e0038089956a07da023c089000e019c018c1f70496011c33a8031096902260038067047a054c0fb8089000e019c125808f03b2200407686750b5a18fc13d860d09fa02443d7810b0bed024635b848706021dbc2958620811f001c0a9823d03ee003c077860505fa02260b087b907f1019e033800703ee05845b5834f0039019e0848065802219d41d7405d8c0a001c0fb85d9031a0076712821080370ee409780cd041a0d92008c6b701aa1ce427e8801082e243a003c00700ba004200bc00f07822a7c3d182908023005c00880070222006c0078061003a27cc51185fd19fe07bc03380650c7a14b4734844903e222441e189df020a0ef434281cc80cb33fc088800f090209240328b3d0892059c1a386910ce6025a032c9f3067224f4030800f090220741ee843704922cf40e981570326032c1f683d106c900760328ee7003a001c00d8089077a02fa044c01700ca007400880070036003c240840b011218f42968829011e17f4068408f856a01840b8809101a2033c04787190e5a1c840a48d4f13b5033e4e790d3077a27ba047ccd7166204440678e69011e2cc48138227065e036c8a38eb507d1)))) (q (q (ReplayFast.packedGroup 6 0xed419c805b011a08e40e6810302022da4599822d09d5016e00180150232027c2408255012e009405183b50e420414079805b16d1000e0018015253e01f448e89ef137227cc4e78b69018a08e433c86770fda1fbc034407d80060054240807d253e02ac1d987b916d22bdc0b883390cf219dc2388c1904c23b840d1812e80fb4a7c520893d13be272415f8339025608e41c781010206466439283f508e213ac0f58523045a045406e400384aa005494f848100063a1418589ef06aa26e44f9883f15ee016e23984710cee07ac0f8886511b20b0c02582e50d1a0e2408e400384aa120400181711a56016c7708b3100f2409c67f80a680f31c843dc8af7034611c4026405b802a4a7c0a38d2b02e2005c520925116660ce401f8cff148e098403c812f0ca620842ad8fbd00b501e62138823058e1c4202dc54f0ca641bc41087710ab60e0c34780730ce6055c08f400384aa05c40018a01140a1c843dc92511a563b840d1804c802b005402d80a30606023404b8025067208e41c780ff0766041441f87010ce613b45f2405b802a0444240805b1d0a0c2c4f789f3139e20fc57b82390cf219dc238807903e1016e15d805b00fa02ae4ed8339204e30640958cff1662029e775887680fb0ecc3dc8af7107e19e433b8d2b1dc2068c053817100fa0df2053c6770cf21ee43458fb1058607c411c807880b70aec52089df0e4a0ce411c9199025611cc2388120802b018400b82550222120409d8015017604140518097004a1c8457b833908e611c441f873f0cee168c13082c31a2e09b4343868b1cd2167435282d6802b1204088813b07ba018400b8255002a2474742830b13de27cc41f814715ee068c16185a10d0e0c3c41088250c1a029c265849702ee17344f4404d825e155c02d40158902044409d8061028e34ac0b880170222120439f804d0c1a029c055826d0c9e209466b8427029a3c841be862905c21a5c00a85a11bf10536030864f104a109c2248cd710a634ac0b880170d86290401f9251069219a20a3c0170bf617f4053826c8277051c09d814b818e05260798096828f27bc4f98e2513c904ee62a8061028e000c0b88a01140a1c843dc8af71832068c770813a828f018400b85fb0bfa029c907835a828b340c4ff41439dd22de440841418c8a308209ec55f084619a209ac7711041011602282610abe155444b8e3e826720843a6863d0a79049e188800e82430fd40f5852318ad047e17983fb080e039c278403f9a563b7c01f811f0251003e00b815303ee03440db800f026608f40908f050429048605481f70f0a048410886b71002345409382ad074a0fec76a413381a207dc0b1859b0429049e4108d150c7a0122090c0a923b207da08fccff024e20fc42086770b2100160028e06823700148a84119800a0e5a08bc005244504160028c9a81f700146c640f3800a444a077c005126503b6002847881d7001495540e3800a38f2070c00506b1037e00291dc81b700148ed40d9800a0baa06ac0051845034e002913881a3001413240cf800a35ba066c0052269031e00291b4817f00148d740bd800a448a05dc005128902be0028a4a815b00140f640a9800a078a052c0051431028e00289f6813f00144e6409d800a289a04bc005148902460028670811f001451e408d800a278a044c0051411005e00b89ed003228d451c810d19fa001457b8a3d107e069c7708931166634ac0d18c3d00fb04f4178807991b20b92035c83f1042186c3a6406982b60e3a00bc005003231f400b8a45148240f40018f451a56314c0998b3122a218f412e8a3f00920b846c98876802f001400c810d113e1a6c5b18c7d002e381441f8ec90cf2076c46d83391bb1005e0868aeb002d016638e889f0b821a6c94a8059033611a482e81a90669016638e869b16c6227c4088083084a22f40ba8824808b1d240948037884a396200cc0190036003c01b806b008a01a402c80031dc201f202cc01b003201ac02287270f0a314c5568785104610a4770872714d6095481e805880d301e4002913504aa29ac3938c530ca619545568ee100b3055409788bd00b21fac3438326808b01ac01b80190036003c4c48ee1008a01a403ec9ff1a562cc427780e7197a177c421917908ba03e42008409104a208c3298771187a065401e4069808a006c00c806b04ea3b844c480370f0a40f47ec8823085204f4467903d001e16e42778ced00d2309a022c0050036006403582751dc2003c2dc913501822ab46958653027a233c02280798b3628da022c045041633b2035c00f006e00640338163000a0064891803700ce003c27780698c0a39e2033c005147a292c1f88e5116ea301465182ed0b0615440d382b2806f006400d80371a363b840998043126204bc3208675191634540cf87db24f900de002800f19161ec49118a4b006e001435b8675224645e44008c930b5606e404a8ad080b709143f440438f1640ea017c46b1012210a00cc019005e003c00d8163000a293c50a8421226a208a01ec0df1af10066002802f0032006c52791bd142a108453488250ee235dc31e8f79009100be51c802f0032006c0078025008624f437980031e8a40f46958821140a04bc31e8cff03de02a428e8a4708ba01243e882ad1ee500be51c80050032006c379800f0b720abc527893d237a277c10591f11e8a) (q (ReplayFast.packedGroup 6 0x12042c3a3014901fe042800280fb0ea404f402f820e000a00dc2dd0005004e01780890026006a029c05315ae013202dc017104a1b242e640539252014a02acaf5155900be00d8055005e016a037c0030e62353c0388e9e80ab01bc6bb802f00aa214c140405580aa01be00d84fd100201bc35b89b101c501c6084801080df000c043801a80db1e14069405380da27ea017c00300de00bc00d807100a50086060914501c64444069921b00420bda037c02f00ab006c1888d7700062004302811300aa00cc2ec402f810201bc017828d122a1204026402f80de006c188814510021814017406f8006006c03780718e621cbc074406f803601bc35b801b01c6200411f406f8006006c35b84ef1d763532036c4d71445016e1988a5280a7006c0608013019d013e248807f00b5007e00180f10c263a1a00dc01f0036025c05f80f28037007c00d804e807f287c30089c48037007c1268ae500361b0c57b8a05127a00fa027ca01142229f4134403b8e3200ea00fc01f029500b600182230059010605089de8077000c6428baf04cd007e00f807d00a6000c24080470076220c026403b808200ea00fc00300fa014c00d804723e619cc1f08081122a0244358807100da111400f88530ee2391c1fd8ebb1a6a013c037401f8006007c10e834d1d764624727847a80df000c03786b101fa01b472383fb080e3aec75084430ff645a406485e70bde2dfc558409187de03ac30b8eb080e3000c7af808309ca2b0c0384083800601cc04880b91c6611ec283851722fd0206006800280e301c43588f5f04ae391a01dc46b007501f66a3807c80b7000c2738ecf00b6099a03fc0031d9e15d4257404d802e013203ec0610035014e029801713f62484500848106b6033c429882505922814790852902ee171c42287ed0b3901e603f925103d5014e00d801700a62484240804d00c3000c2738ecf04ce015c02dc2770c7a04d2029c0030c06303c4dd403f95ee2d0c01f8bc91e0e41342b08668807f118482e401b80b6014c126801b141e27fc2088a0f1fbe202a00dc05b00a6093400d811b00c224d4508803f143d0186030805a80c7005c24e86c903ad014e00180170902006c0238053146a27fc4988c67143a44445f38cff0c2e2ccc1a08df119661f0c41284590916056a029c01b00c2280450f836d0c9e3ba467f903d08920d0402940618d361c7418a92950286046a01fc4111686417432b836d183a30244b287290909006e02d803f023640e4575801b146a379c4ec401b86da006c8f6903d1dd22de41a08fad0cee1b2a02dc0bb012e022404780c70e3a1a6c1a09251163621045a98f0716f237c46598083037e02d429b88b5113612cc0ce8f170da100fe01f811b082209c45a1403f823600fc62f800305c6015e22d8f2880a73eb443b405188b60ff40de404d8c82150201fca11124a283c4fc871d00370db40a1401786ae000e00b8003045e06dc11a85890151005e00182d1002e0144001801b14a634845884017807e000c052846500a20b4414b8016807f014401f800305a2053c00b403f80060b4400b8051142a013439689d30622282c01f805b021226f201fc00300a22854026872d13a624940848011007e284a026c00305a22854492805314160ce460c801700a2409c6c9804d04aa07d2029c00305a2005c18880518006014428a81f680a3000c168805700f2018412a817100a2018c0298a1080f3000c032c0ef0291018600182d100ae13fc7708b2516fa34ac33c9027014d015e001891a80a3000c028405395ee2da40d38ee11a5601e469380aa800701840014015886634f2007c6730265000e0018053049602a402b81d9002a003c7b8840900ca12ec42940659002294c19087af08ee2e12029c015001e000c029810910021ccc3578a53071a2b7412380650fae43ec6458093240235949568e7105e5015e093801480a7200439987b102720e1c85f8969046237c410840158006015c12581f702c21ee405680a9002a014c0ec864f03f22094420840908ba12942518d0105bd014e00a800300ae092c0fb81610f7202b400781f91082117400180a904ce139c0b48ecd0c7a2094204840305f2128a00ac00300ae092c0fb81610f72003c05681b7046a02a4813884108ba11cc02981d9002a01f2029c00303ee05841d98609000606dc0fb82350152099c2738ead013618f441284090852109c098832f05f21f8420187710976014c37782d319dd015e001805703b2000c05481b70c9e2094213905503ee058411a8f21025e01f667f90271666098202bc491001d01062378d868033343402b40038082000c06e809f1002018400c86af01460ce4188873114a613f403e809d01021ec46988713011a02f476380e7108207cc1ae40dd8006018406e40c5966a24a2020c06101fe000c00c86af018a2004056873114a613f43d88713108220fc184845d0ce607e419080411aca06ac08740ff800603761de8018818b01840018019018a27cc0848b31204e33fc4dc835513e62474188807d13d21fc41a1834510a614443c68562818b000c00c833900f902ae7708d2b014f2cc41308eeb025d01f63578add14a608c43d8838f107e03fc29a4069a0ea010c365404d9dc20054790819f0099016e2d68140802b3b847909055025d000e00a80030176028c04b809f004a) (ReplayFast.packedGroup 6 0x4e013800f0025009e0078007002b003400f8801026601c42d580570d720324001400b82f635dc55680d922223ffc34e82c5133204a407e88dd0016077c0c540139aee3452007c00d01423f3c003c007002a33246bb803f008e00cc41088230d9e19243258423005204a40158027147d001e0068015199235dc003801f014200fc00782430025003e6648d77146a28dc884800f14e500ce0198a0e807f0054003848121fe00ce5758cc91aee00341ee882110464a544cc817b01d50056003801f009600542408aeb0066021a00ac01f01f6001c00a80db0c022bac02682a9007d0136003801501b62bac006803d009218f4412801f10420b2424080fb0c02333c090802118a6409c03b80a7146a08b41ec4015800e007c00a804b85522bac019803f81da007c07d81cb20ce0ccc5b281af16de349c5204033803e180c07d4015801a028404e803d00660144024877108a601cc00a82a7039e01746ce402f803e00fa015cb51102100662d68645001a0f7401888250b8a1094211802b03ae20842af805f0342239444d8cad09620062003c02f15d6001c06d8853003e03ec06d8601182e2df4232806d20ae19e433b8841039601543ed8696806319140188820805f00bc6bb800710420034327826c805f0034003826d005e40bc019c00d007a00cc024403d88ea0ab408d40318b5a191400683dd104a1714164802b0abe018a017c00d000e09b42408255003e0f7407d80890c022bac036802f199e2cc4412878b204e07c406e886900961d1a017c60100da333c0108824800f001c0179193147228d40008a36805f001c664802f001a0284081807b03fe00c402b4007805e0034410863d1046102402680070d5a28e2003c00d005e208431e88230812013457585b90c82208c204863d001a09540508049007a36a415686990d821dbc072842b000d013605080930186040c03d80410246022c096812f0ba614ec2f284c8808f332451b910900d500f6411817b0d9e4a544cc80fd034216dc0f087f280631b3c018402f805e1e1451a8d770ee2003467e8af708ca283c645803c808303fc093402f805e290451c893d003e272412a8f6900b2180c026402f9aee1dc412a801f001a290451c803d005e24f402c8a14807b028404e80930186040c07f81270246116c09282131a660e4426e8d96803f0034050801f004a011c07080410e5a00f40464047803e011c00680a100ea353c04b4075803e020407780f2808f007c0408025014a011c046807518e6020400f80a5004a0c7404280a501de2e1c346848880eb007c023808d0102021404780250f0e1e240778081003e0294012831d017600341ee90bd1ed6033a023c075003e011a03ac081003e009403380ef15ee025c1cd8840808301040864055947229043c885e2808304ac00dc01b0081007e02a83bd003e1904410801f00aa1dc406686b70212322c3d887690602121a00fc055001a02846a7801e807b024408e401f807a208400f911101a618f400680551002097408f921a807b003402a803d02161b4a036c06d2221007e00f800d00aa02d44008e97023e110201ec771007a0332038c0a10ff5015605880550c8200341ee81111a2a050441285ad0592171c2e286db163605dc2af846501d5015605b80b10102015403a83ef03d2210442984652329015604080b7016201c402a88790bfa193c66b8b5300fd01d60068075016e093c078808101622df43398111000e18f44128821059205040408825001a0f740628cff0cee01fc22b89d3142228540d1822d10aa03aa0a0c081027f288c50f837315ed0446040880708ca21042fe8d38816f04ac03a40b1803e01d603a808101b6305c32785fd19ae112403fc1110746119442080b1050d01d6040800d014202d403f8e97121601d42b88771019a03240718c63016e305c64c805d8d7e101200bc01700b9000e104800281ef03dc001413b8436000a09bc151000504d613b80028247048c0014133827e000a092c125000504c6151800281cb0394001412f826e000a058c017016104b640b8002825704b40014127863e000a090c0170651047e5c58002823b143c00140c38186000a08dc7430005046654f800280f701ec001411586ea000a045c08b0005044e75d8002821f1534001410786d6000a081c28b000503fe19e800281fb005c10740f1a3a2000a075c0170a5103a62e7800281cf452c00140e398d2000a06ec017092d033e00b846c819310ec00140c79e9e000a05fcbbf000502f662d80028173320c00140b581e2000a055ca6f0005028e1bf800281430d2c001409d8862000a04dc2230005024e1df800281230f1400140798782000a03ac00301e200cc74b407188ca21e202ac9d50e4a287a022d05716a240bc24e82c90b5a191436d800d07ba119c8f18f250089014e03a8260808f02040778b1a8073015449e4021802e193c224800d07ba01e452040138006208c60f86ce801b004c00682b1002600340108098805f03b41dd80fa80430424009800d049a0e8c572401b8e424272006c00d002602046d0400d800600bc3978003005e1204009800d00fa006c023805300e2008200dc0030e72181400d83db1dde3584145402f80260e5401780890006088c39f803907323f6c35890cb09ca0fbc01685690aea322c2844089875203ea043c675009a))) (q (q (ReplayFast.packedGroup 5 0x12008c001000a1c6400680a1013a030c049807b02060104087808b015a13dc22a90d10a6609e4254400f802200160008005012e1c840124005800a000400d809b001e0c3400f800d01420a34327882510a610243b880a302d600b2007c005000f00ec0004005821a00060038009003e000404f80bb000e003404b807d020a001407980ef08e602fc0468239045a26441fa81730e0100060008007001e007c04c400f801a007c05f8da08003001c0008009801a02846a74001800e0024383800108ba003a000d1e3245e00047d2400f801a007c04e80bf023602ac17c80ad22f500263a280070d86004c0048b7d0cfa19ec00b80210086003c01b8d2700322bdc0228372801f2df433e801f1416115c4de8925201e409c00780688043007c49e8a1514460dc482b8645093a40bc09e8ed08033478c65a88768013004c003800d07ba120405f8017003219142d6849d205e1b6c16480091e4241d406e806302ee05b401785cb208e2bdc813847300a5002600f8371001100665118a1f125234e483a8af7204e11cc01581f0802f001c0278013800e007c00680130b7200845be8673002e00a448a8031004e11745728af7006a2d4c69389c500320982018c6b104ae1e6c109884d05e6261407c40298b72007c93a80b3005d005e00f8a41139224f450a8371002d008600985b9000e1ac4006801f07ba120405f803d049e01241fe802901e218f406a8915104220943b882c900423c8406e805b02ce132c1af807301f2095c179402199ae0082009c031002604fa018c00d000e007c05f803d009218f401489150026288c69c90271662335c0f88a1f0057275400f89bf1c86264468b87010d4a0b3408086f68053001c00f80610519009e06480a1017a0ffc0ab92568033007c00680a112ca070420480cb0261005e5b78b330396419c0fd4009803e245400683dd0c8a16b424e800910423b441ec855f01b9004e0308006801f16b430080d6800f001c012800f002602bc0778ca280270044007800700c9003e0038013001e00340508c8b022e3f3c0574013800e003c0828c8a801f001c007800d004a02847e78066801f025c006809d003e02b4079845d023602ac68084a7094a024c17c4007803e004c00791450812001c006813b001a003c0098017143a288407b8a22802f003c0c74011801a002e400811e800f09540098027000e030400580f50c8a0b62005c0130015001e00f8027013209540038013051a00e437987450022006450e801714450046003801f0021009e12a801f00260a34006848104da00c4013800ba28a002c0604027801a004c00f8007051a120413680310021) (ReplayFast.packedGroup 3 0x4401e811907fa00c2008c001003a0032007c00101a2139c0b0849100ae1814133823d026a35c411c8f5f04fd003600081f68007200408f8071026616ac35c80028013032405e81571c9e03a403940078002008c002c0a90003003400f80010e320014004802501c21cb4357808d018e026c05c80070ae600440714009801e0024002400f801e0abc000400f801e001c006809b000a041c05c857301c6007c008c0c909b6004406f81368023003404d8005020e02e42b980e3014204740008719042e0452007c001001e00440c7836e8023003c0088013000a007c00680a1177616ac6498237037202545ac4013802a)) (q (ReplayFast.packedGroup 2 0x2400580010422317c004806f0012002c007800d000a00040ec893702a5003e00084e1001213bc0898fce801300340008515001a00040b087b91916003c0048005000212ec0034009801a0004068800f02c21ee40088013007a0ff4024803101060614004849f05e5004e000857880230004068816100f2) (ReplayFast.packedGroup 1 0x2002c09c8547000a001c0048001001a084404e80e700050036006857d0016000410a40058016001400084ba8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472829 : (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) p2472829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  intro h27 h48 h58 h59 h61 h63 h64 h91 h100 h105 h107 h112 h120 h122 h125 h127 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 (R u107 Z3039 107) 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z4084,Z847,Z847⟩,(R Z1477 u125 125),Z2239⟩,⟨⟨(R u7 Z296 7),Z3388,(R u7 Z296 7),(R u7 Z296 7)⟩,Z993,Z1587,(R u107 Z2421 107)⟩,⟨⟨(R u27 Z477 27),Z3854,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1148 71),(R u107 Z1786 107),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2761⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z4118,Z884,Z884⟩,Z1494,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1034,Z1634,(R u57 Z2497 57)⟩,⟨⟨Z554,Z3911,Z554,Z554⟩,Z1186,(R u100 Z1847 100),Z2652⟩,⟨⟨(R u7 Z701 7),Z4002,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1381 27),Z2011,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,(R Z4154 u120 120),Z921,Z921⟩,Z1517,(R u48 Z2332 48)⟩,⟨⟨(R u65 Z402 65),Z3599,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1071 6),(R u65 Z1676 65),Z2537⟩,⟨⟨Z577,Z3933,Z577,Z577⟩,(R u57 (R u27 Z1229 27) 57),Z1890,(R u100 Z2693 100)⟩,⟨⟨Z745,Z4023,Z745,Z745⟩,Z1413,Z2130,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z975 u148 148),(R u63 Z1538 63),Z2363⟩,⟨⟨Z448,Z3665,Z448,Z448⟩,Z1110,Z1727,Z2579⟩,⟨⟨(R Z627 u69 69),Z3954,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1925 6),Z2739⟩,⟨⟨(R u1 Z800 1),Z4045,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1439,(R u107 Z2201 107),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3085,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z4088,Z858,Z858⟩,Z1481,(R u107 Z2253 107)⟩,⟨⟨(R u71 Z303 71),Z3415,(R u71 Z303 71),(R u71 Z303 71)⟩,Z998,(R (R Z1612 u64 64) u160 160),(R u48 Z2439 48)⟩,⟨⟨(R u107 Z504 107),Z3896,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u71 Z1155 71),(R u100 Z1829 100),Z2637⟩,⟨⟨(R u70 Z673 70),Z3982,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1339 27),(R u7 Z1978 7),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3198,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z4133,Z894,Z894⟩,Z1500,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1041,Z1638,(R u57 Z2505 57)⟩,⟨⟨Z560,Z3917,Z560,Z560⟩,Z1191,(R u100 Z1851 100),Z2660⟩,⟨⟨(R u71 Z714 71),Z4006,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1385 27),(R u100 Z2038 100),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3303,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z937,Z4159,Z937,Z937⟩,Z1522,Z2337⟩,⟨⟨(R Z417 u105 105),Z3613,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u6 Z1077 6),(R Z1687 u105 105),Z2551⟩,⟨⟨(R Z601 u5 5),Z3940,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1235 57),(R Z1901 u69 69),Z2712⟩,⟨⟨(R u48 Z755 48),(R Z4028 u120 120),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1417,(R (R Z2141 u58 58) u170 170),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,Z979,(R u63 Z1544 63),(R Z2376 u112 112)⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,(R u7 Z1120 7),Z1736,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3962,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z811 1),Z4052,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2213 107),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3097,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z4096,Z868,Z868⟩,Z1485,(R u100 Z2263 100)⟩,⟨⟨(R u71 Z311 71),Z3425,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1002,Z1623,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z527,Z3901,Z527,Z527⟩,Z1168,(R u100 Z1835 100),Z2643⟩,⟨⟨(R u70 Z679 70),Z3988,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u71 Z1994 71),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z4137,Z898,Z898⟩,Z1508,Z2317⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1051 u69 69),(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨Z565,Z3925,Z565,Z565⟩,(R Z1213 u120 120),(R Z1875 u5 5),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1389,(R u57 Z2074 57),Z2806⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3315 u112 112) u120 120) u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u91 91),Z4165,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1528,(R u48 Z2342 48)⟩,⟨⟨Z428,Z3639,Z428,Z428⟩,(R u70 Z1093 70),Z1710,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z610,Z3944,Z610,Z610⟩,(R u121 Z1260 121),(R u6 Z1912 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,Z1421,Z2156,Z2845⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,Z984,(R u63 (R u27 Z1552 27) 63),(R Z2381 u112 112)⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,(R u7 Z1127 7),(R Z1769 u36 36),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3968,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1303,(R u70 Z1949 70),Z2753⟩,⟨⟨(R u65 Z828 65),Z4058,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1459,(R u107 (R Z2217 u105 105) 107),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3102 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z4100,Z876,Z876⟩,Z1490,Z2276⟩,⟨⟨Z315,Z3445,Z315,Z315⟩,Z1022,Z1629,Z2488⟩,⟨⟨(R Z550 u140 140),Z3905,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1176,(R u100 Z1841 100),Z2647⟩,⟨⟨(R u7 Z694 7),Z3994,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1377 27),(R u71 Z2002 71),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),(R Z4149 u120 120),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1512,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3546,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1063 6),(R u1 Z1655 1),(R u121 Z2528 121)⟩,⟨⟨Z569,Z3929,Z569,Z569⟩,(R u57 (R u27 Z1220 27) 57),Z1883,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z730 71),Z4016,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1393,Z2117,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,Z957,Z1532,Z2348⟩,⟨⟨Z437,Z3645,Z437,Z437⟩,(R u70 Z1100 70),(R u100 Z1721 100),Z2570⟩,⟨⟨Z618,Z3948,Z618,Z618⟩,Z1274,(R u6 Z1920 6),Z2730⟩,⟨⟨(R Z790 u112 112),Z4041,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1425 u91 91),(R (R Z2166 u105 105) u122 122),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,Z989,(R (R Z1582 u91 91) u127 127),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,(R u71 Z1139 71),(R u107 (R u100 Z1777 100) 107),Z2613⟩,⟨⟨(R u6 Z651 6),(R Z3972 u120 120),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1317 u122 122),Z1958,Z2757⟩,⟨⟨(R u65 Z835 65),Z4077,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1466,(R u107 (R Z2222 u105 105) 107),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3052,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z4085,Z849,Z849⟩,(R Z1478 u125 125),(R u48 Z2242 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z994,Z1595,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u27 Z480 27),Z3866,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1150 71),(R u107 Z1789 107),Z2623⟩,⟨⟨(R u70 Z667 70),Z3979,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1327 27),(R u7 Z1973 7),Z2762⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z35,Z35⟩,⟨Z886,(R Z4119 u120 120),Z886,Z886⟩,Z1496,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3488,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1035,Z1635,(R u57 Z2499 57)⟩,⟨⟨Z555,Z3912,Z555,Z555⟩,Z1187,(R u100 Z1848 100),Z2654⟩,⟨⟨(R u7 Z703 7),Z4003,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1382 27),(R u48 Z2019 48),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z4155,Z925,Z925⟩,Z1518,Z2334⟩,⟨⟨(R u65 Z405 65),Z3601,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1073 6),(R u65 Z1679 65),Z2541⟩,⟨⟨Z578,Z3934,Z578,Z578⟩,(R u57 (R u27 Z1231 27) 57),Z1892,(R Z2695 u120 120)⟩,⟨⟨(R u48 Z746 48),Z4025,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1414,Z2135,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z976 u148 148),(R u27 Z1540 27),Z2365⟩,⟨⟨Z450,Z3668,Z450,Z450⟩,(R u7 Z1113 7),(R u100 Z1730 100),Z2580⟩,⟨⟨(R Z628 u69 69),Z3957,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1935 70),Z2742⟩,⟨⟨(R u1 Z802 1),Z4046,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1440,(R u107 Z2202 107),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3087,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z4091,Z860,Z860⟩,Z1482,(R u107 (R u100 Z2257 100) 107)⟩,⟨⟨(R u71 Z308 71),Z3417,(R u71 Z308 71),(R u71 Z308 71)⟩,Z999,(R (R Z1613 u64 64) u160 160),(R u48 Z2440 48)⟩,⟨⟨(R u107 Z507 107),Z3897,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u71 Z1156 71),(R u100 Z1831 100),Z2640⟩,⟨⟨(R u70 Z674 70),Z3983,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z1988 71),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3199,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z4134,Z895,Z895⟩,Z1502,Z2304⟩,⟨⟨Z368,Z3500,Z368,Z368⟩,Z1043,Z1639,(R u57 Z2506 57)⟩,⟨⟨Z561,Z3918,Z561,Z561⟩,Z1194,Z1852,Z2662⟩,⟨⟨(R u71 Z717 71),(R Z4007 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1386,(R (R Z2061 u112 112) u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z3311 u112 112) u120 120) u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z945 u91 91),Z4160,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1523,Z2339⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,(R u70 Z1086 70),Z1693,Z2560⟩,⟨⟨(R Z602 u5 5),Z3941,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1249 121),(R Z1902 u69 69),Z2713⟩,⟨⟨(R u48 Z758 48),Z4029,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1418,(R (R Z2142 u58 58) u170 170),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3359,(R u70 Z276 70),(R u70 Z276 70)⟩,Z981,(R u63 (R u27 Z1547 27) 63),(R Z2377 u112 112)⟩,⟨⟨Z457,Z3697,Z457,Z457⟩,(R u7 Z1122 7),Z1744,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3965,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1296,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2214 107),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3099 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z4097,Z872,Z872⟩,Z1486,(R u100 Z2264 100)⟩,⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1003,Z1626,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z528,Z3902,Z528,Z528⟩,Z1170,(R u100 Z1837 100),Z2644⟩,⟨⟨Z682,Z3989,Z682,Z682⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u71 Z1997 71),Z2776⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z900 27),Z4138,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1509,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3521,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1053 u69 69),(R u1 Z1649 1),(R u121 Z2522 121)⟩,⟨⟨Z566,Z3926,Z566,Z566⟩,(R Z1214 u120 120),Z1879,Z2677⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1390,(R u57 Z2081 57),Z2807⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3317,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z950 u91 91),Z1529,(R u48 Z2343 48)⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,(R u70 Z1095 70),(R Z1715 u36 36),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z612,Z3945,Z612,Z612⟩,(R u121 Z1261 121),(R u6 Z1914 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,(R Z1422 u91 91),Z2158,(R (R Z2853 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z985,(R u63 (R u27 Z1553 27) 63),Z2382⟩,⟨⟨Z466,Z3767,Z466,Z466⟩,(R u7 Z1129 7),(R u100 Z1773 100),Z2594⟩,⟨⟨(R u6 Z647 6),Z3969,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1307,(R u70 Z1950 70),Z2754⟩,⟨⟨(R u65 Z830 65),(R Z4059 u120 120),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1460,(R u107 (R Z2218 u105 105) 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3104 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z4114,Z878,Z878⟩,Z1491,Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1025 u5 5),Z1631,(R u57 Z2490 57)⟩,⟨⟨(R Z551 u140 140),Z3906,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1178,(R u100 Z1842 100),Z2648⟩,⟨⟨(R u7 Z695 7),Z3997,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1378 27),(R u71 Z2003 71),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z4150,Z911,Z911⟩,Z1513,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z391 u137 137),Z3547,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1065 6),(R u1 Z1656 1),(R u121 Z2529 121)⟩,⟨⟨Z574,Z3930,Z574,Z574⟩,(R u57 Z1223 57),Z1884,(R u100 Z2687 100)⟩,⟨⟨(R u71 Z732 71),Z4018,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1394,Z2122,Z2812⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3321,(R u6 Z262 6),(R u6 Z262 6)⟩,Z963,Z1533,Z2360⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,(R u70 Z1102 70),(R u100 Z1722 100),Z2571⟩,⟨⟨Z619,Z3951,Z619,Z619⟩,Z1275,(R u6 Z1921 6),Z2733⟩,⟨⟨Z792,Z4042,Z792,Z792⟩,(R Z1426 u91 91),(R (R Z2167 u105 105) u122 122),Z2862⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3384,(R u7 Z292 7),(R u7 Z292 7)⟩,Z990,(R (R Z1583 u91 91) u127 127),(R u63 Z2396 63)⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,(R u71 Z1142 71),(R u100 Z1778 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3973,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1318 u122 122),(R u7 Z1962 7),Z2758⟩,⟨⟨(R u65 Z837 65),Z4079,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1468,Z2223,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3083,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,(R Z4086 u120 120),Z854,Z854⟩,(R Z1479 u125 125),(R u107 (R u100 Z2251 100) 107)⟩,⟨⟨(R u71 Z301 71),Z3412,(R u71 Z301 71),(R u71 Z301 71)⟩,Z995,(R (R Z1609 u64 64) u160 160),(R u48 Z2436 48)⟩,⟨⟨(R Z496 u43 43),Z3868,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1152 71),(R u100 Z1827 100),Z2625⟩,⟨⟨(R u70 Z668 70),Z3980,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1333 27),(R u7 Z1974 7),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z4120,Z889,Z889⟩,Z1497,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3489,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1037,Z1636,(R u57 Z2502 57)⟩,⟨⟨Z556,Z3913,Z556,Z556⟩,Z1189,(R u100 Z1849 100),Z2656⟩,⟨⟨(R u7 Z704 7),Z4004,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1383 27),(R u48 Z2025 48),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z4156,Z928,Z928⟩,Z1519,Z2335⟩,⟨⟨(R u65 Z408 65),Z3602,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u6 Z1074 6),(R u65 Z1682 65),Z2547⟩,⟨⟨Z579,Z3935,Z579,Z579⟩,(R u57 (R u27 Z1232 27) 57),Z1895,Z2700⟩,⟨⟨(R u48 Z749 48),Z4026,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1415,(R (R Z2138 u58 58) u170 170),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z977 u148 148),(R u63 (R u27 Z1541 27) 63),Z2372⟩,⟨⟨Z451,Z3670,Z451,Z451⟩,(R u7 Z1116 7),(R u100 Z1731 100),Z2583⟩,⟨⟨(R Z631 u69 69),Z3958,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1938 70),Z2745⟩,⟨⟨(R u1 Z804 1),Z4049,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2204 107),(R Z2882 u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z4093,Z863,Z863⟩,Z1483,(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨(R u71 Z309 71),Z3422,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1000,Z1620,(R u48 Z2444 48)⟩,⟨⟨(R u107 Z513 107),Z3898,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1158,(R u100 Z1833 100),Z2641⟩,⟨⟨(R u70 Z676 70),Z3984,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u71 Z1991 71),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z4135,Z896,Z896⟩,Z1505,Z2306⟩,⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1045,Z1640,Z2511⟩,⟨⟨Z563,Z3921,Z563,Z563⟩,Z1200,Z1860,Z2665⟩,⟨⟨(R u71 Z720 71),(R Z4008 u120 120),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1387,(R u57 Z2070 57),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3313 u112 112) u127 127),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,(R Z4162 u120 120),Z947,Z947⟩,Z1525,(R u48 Z2340 48)⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,(R u70 Z1089 70),Z1698,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z606 u5 5),Z3942,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u121 Z1251 121),(R Z1903 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z760,Z4030,Z760,Z760⟩,Z1419,(R (R Z2143 u58 58) u170 170),Z2829⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,Z982,(R u63 Z1549 63),(R Z2378 u112 112)⟩,⟨⟨Z459,Z3699,Z459,Z459⟩,(R u7 Z1124 7),Z1746,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3966,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1297,(R u70 Z1946 70),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z824 65),Z4056,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1456,(R u107 Z2215 107),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3100 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z4098 u120 120),Z873,Z873⟩,Z1487,Z2265⟩,⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1004,Z1627,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z532,Z3903,Z532,Z532⟩,Z1172,(R u100 Z1838 100),Z2645⟩,⟨⟨Z686,Z3990,Z686,Z686⟩,Z1375,(R u71 Z1999 71),Z2777⟩⟩,⟨⟨⟨Z88,(R (R Z3207 u122 122) u125 125),Z88,Z88⟩,⟨Z902,Z4147,Z902,Z902⟩,Z1510,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1057,(R u1 Z1650 1),(R u121 Z2523 121)⟩,⟨⟨Z567,Z3927,Z567,Z567⟩,(R Z1215 u120 120),Z1880,(R u100 Z2681 100)⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1391,(R u57 Z2083 57),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3318,(R u6 Z257 6),(R u6 Z257 6)⟩,Z951,Z1530,(R u48 Z2345 48)⟩,⟨⟨Z433,Z3642,Z433,Z433⟩,(R u70 Z1097 70),(R Z1716 u36 36),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z613,Z3946,Z613,Z613⟩,(R Z1263 u91 91),(R u6 Z1915 6),Z2727⟩,⟨⟨(R Z787 u112 112),Z4037,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1423 u91 91),Z2161,(R (R Z2854 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,Z986,Z1562,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z468,Z3773,Z468,Z468⟩,(R u7 Z1130 7),(R u107 (R u100 Z1774 100) 107),Z2607⟩,⟨⟨(R u6 Z648 6),Z3970,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1309,(R u70 Z1951 70),Z2755⟩,⟨⟨(R u65 Z832 65),Z4060,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1462,(R u107 (R Z2219 u105 105) 107),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z4116,Z880,Z880⟩,Z1492,Z2283⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1027 u5 5),Z1632,(R u57 Z2493 57)⟩,⟨⟨(R Z552 u140 140),Z3907,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1181,(R u100 Z1845 100),Z2649⟩,⟨⟨(R u7 Z697 7),Z3998,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1379 27),(R u71 Z2004 71),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z3231 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z913 27),Z4151,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1514,Z2329⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1067 6),(R u65 Z1670 65),(R u121 Z2531 121)⟩,⟨⟨Z575,(R Z3931 u120 120),Z575,Z575⟩,(R u57 Z1225 57),Z1886,Z2688⟩,⟨⟨Z735,Z4019,Z735,Z735⟩,Z1395,Z2124,Z2813⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3323,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z972 u148 148),Z1534,Z2361⟩,⟨⟨Z442,Z3661,Z442,Z442⟩,(R u70 Z1103 70),Z1724,Z2574⟩,⟨⟨Z622,Z3952,Z622,Z622⟩,Z1277,(R u6 Z1923 6),Z2736⟩,⟨⟨(R u1 Z795 1),Z4043,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1428,(R (R Z2168 u105 105) u122 122),Z2863⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3385,(R u7 Z293 7),(R u7 Z293 7)⟩,Z991,(R (R Z1585 u91 91) u127 127),(R u63 Z2398 63)⟩,⟨⟨Z473,Z3823,Z473,Z473⟩,(R u71 Z1144 71),(R u107 (R u100 Z1780 100) 107),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z656 u142 142),Z3974,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1319 u122 122),(R u7 Z1965 7),Z2759⟩,⟨⟨Z840,Z4081,Z840,Z840⟩,Z1471,(R u48 Z2235 48),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3084,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z4087,Z856,Z856⟩,(R Z1480 u125 125),(R u107 Z2252 107)⟩,⟨⟨(R u71 Z302 71),Z3413,(R u71 Z302 71),(R u71 Z302 71)⟩,Z996,(R (R Z1610 u64 64) u160 160),(R u48 Z2437 48)⟩,⟨⟨Z501,Z3895,Z501,Z501⟩,(R u71 Z1153 71),(R u100 Z1828 100),Z2629⟩,⟨⟨(R u70 Z670 70),Z3981,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1336 27),(R u7 Z1976 7),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z4121,Z892,Z892⟩,Z1499,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1039,Z1637,(R u57 Z2503 57)⟩,⟨⟨Z558,Z3914,Z558,Z558⟩,Z1190,(R u100 Z1850 100),Z2658⟩,⟨⟨(R u7 Z706 7),Z4005,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1384 27),(R Z2034 u36 36),(R Z2800 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z141,Z141⟩,⟨Z931,(R Z4158 u120 120),Z931,Z931⟩,Z1520,Z2336⟩,⟨⟨(R u65 Z411 65),Z3603,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1076 6),(R u65 Z1685 65),Z2548⟩,⟨⟨Z580,Z3936,Z580,Z580⟩,(R u57 Z1234 57),(R Z1900 u69 69),Z2707⟩,⟨⟨(R u48 Z752 48),Z4027,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1416,(R (R Z2140 u58 58) u170 170),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,Z978,(R u63 Z1543 63),Z2374⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,(R u7 Z1118 7),(R u100 Z1733 100),Z2586⟩,⟨⟨Z633,Z3961,Z633,Z633⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1940 70),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z806 1),Z4050,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2206 107),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z4095,Z866,Z866⟩,Z1484,(R u107 Z2259 107)⟩,⟨⟨(R u71 Z310 71),Z3424,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1001,Z1622,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨(R Z521 u91 91),Z3900,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1163,(R u100 Z1834 100),Z2642⟩,⟨⟨(R u70 Z677 70),Z3987,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u71 Z1993 71),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3204,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,(R Z4136 u120 120),Z897,Z897⟩,Z1506,Z2311⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1048,(R u1 Z1644 1),(R u121 Z2516 121)⟩,⟨⟨Z564,Z3922,Z564,Z564⟩,(R Z1212 u120 120),(R Z1874 u5 5),Z2675⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1388,(R u57 Z2072 57),(R Z2805 u120 120)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3314 u112 112) u120 120) u127 127),Z188,Z188⟩,⟨(R Z948 u91 91),(R Z4163 u120 120),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1526,(R u48 Z2341 48)⟩,⟨⟨Z425,Z3635,Z425,Z425⟩,(R u70 Z1091 70),Z1701,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z609,Z3943,Z609,Z609⟩,(R u121 Z1252 121),Z1905,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z768,Z4032,Z768,Z768⟩,Z1420,Z2154,Z2844⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,Z983,(R u63 Z1550 63),(R Z2379 u112 112)⟩,⟨⟨Z460,Z3703,Z460,Z460⟩,(R u7 Z1126 7),(R (R Z1768 u36 36) u43 43),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3967,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1298,(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z826 65),Z4057,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1457,(R u107 Z2216 107),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3101 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z4099,Z875,Z875⟩,Z1488,(R u100 Z2269 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3443,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1009,Z1628,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨(R Z548 u140 140),Z3904,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1174,(R u100 Z1839 100),Z2646⟩,⟨⟨(R u7 Z691 7),Z3993,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1376 27),(R u71 Z2000 71),Z2779⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z4148,Z905,Z905⟩,Z1511,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3545,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1060 6),(R u1 Z1653 1),(R u121 Z2525 121)⟩,⟨⟨Z568,Z3928,Z568,Z568⟩,Z1216,Z1881,Z2682⟩,⟨⟨(R u71 Z729 71),Z4015,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1392,(R Z2086 u43 43),Z2809⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3319,(R u6 Z259 6),(R u6 Z259 6)⟩,Z952,Z1531,Z2346⟩,⟨⟨Z434,Z3644,Z434,Z434⟩,(R u70 Z1099 70),(R u100 Z1720 100),Z2568⟩,⟨⟨Z616,Z3947,Z616,Z616⟩,Z1269,(R u6 Z1918 6),Z2729⟩,⟨⟨(R Z789 u112 112),Z4039,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1424 u91 91),(R (R Z2164 u105 105) u122 122),(R (R Z2856 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,Z988,Z1563,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z469,Z3810,Z469,Z469⟩,(R Z1132 u151 151),(R u100 Z1775 100),Z2610⟩,⟨⟨(R u6 Z650 6),(R Z3971 u120 120),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,Z1952,Z2756⟩,⟨⟨(R u65 Z834 65),Z4061,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1465,(R u107 (R Z2220 u105 105) 107),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3178,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z4117,Z882,Z882⟩,Z1493,Z2287⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1032,Z1633,(R u57 Z2496 57)⟩,⟨⟨(R Z553 u140 140),Z3908,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1184,(R u100 Z1846 100),Z2651⟩,⟨⟨(R u7 Z700 7),Z4001,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1380 27),Z2005,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z916 27),Z4153,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1516,(R u48 Z2330 48)⟩,⟨⟨(R u65 Z399 65),Z3598,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1069 6),(R u65 Z1673 65),(R u121 Z2532 121)⟩,⟨⟨Z576,(R Z3932 u120 120),Z576,Z576⟩,(R u57 Z1226 57),Z1889,(R u100 Z2689 100)⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,Z1412,Z2126,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3326,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z973 u148 148),(R u27 Z1535 27),Z2362⟩,⟨⟨Z443,Z3663,Z443,Z443⟩,Z1105,Z1725,Z2577⟩,⟨⟨Z625,Z3953,Z625,Z625⟩,Z1286,(R u6 Z1924 6),Z2738⟩,⟨⟨(R u1 Z798 1),(R Z4044 u120 120),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1430,(R Z2169 u122 122),Z2869⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3386,(R u7 Z295 7),(R u7 Z295 7)⟩,Z992,(R (R Z1586 u91 91) u127 127),(R u107 Z2419 107)⟩,⟨⟨Z474,Z3824,Z474,Z474⟩,(R u71 Z1146 71),(R u107 Z1783 107),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3975,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1320 u122 122),(R u7 Z1967 7),Z2760⟩,⟨⟨Z845,Z4083,Z845,Z845⟩,(R Z1476 u125 125),(R u48 Z2236 48),(R u121 (R u107 Z3028 107) 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472829 ok2472829)
