import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2460454 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14227767313) (lf 286725) (lf 286725)) (lf 125906229502117) (lf 113812943986883) (lf 13429734148748914294828)) (node (node (lf 647185) (lf 116561655005256) (lf 647185) (lf 647185)) (lf 7315267629) (lf 7449731147) (lf 8389492796)) (node (lf 1237015) (lf 270246767524986900) (lf 14564368537) (lf 3309867)) (node (lf 14832345237) (lf 11732696719070832476190) (lf 6376103969) (lf 12080021509))) (node (node (node (lf 1597603) (lf 1032209) (lf 1597603) (lf 1597603)) (lf 92370185240710) (lf 128107132035269) (lf 139104396091565)) (node (node (lf 927837191354318982) (lf 14228111444) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 5436465225) (lf 17249042672)) (node (lf 252219172996677640) (lf 34088618868758) (lf 122060556427466) (lf 3293509)) (node (lf 10671579287) (lf 1153025970560958624) (lf 59930162520101) (lf 16107044869))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 128105521160357) (lf 129207314784459) (lf 13503584176538181550126)) (node (node (lf 5570224147) (lf 983142) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 5704933395) (lf 3260685)) (node (lf 50031738740763) (lf 12416524441) (lf 8389369941) (lf 3342675)) (node (lf 2617548835) (lf 55530236715075) (lf 61029808365607) (lf 12482723847))) (node (node (node (lf 368645) (lf 12080431156) (lf 368645) (lf 368645)) (lf 129204227498147) (lf 14027432139) (lf 141303419363537)) (node (lf 83417800140907063963435012) (lf 3959857203) (lf 119311307415701) (lf 3162395)) (node (lf 1286173) (lf 33539064504349) (lf 1135028616763703452) (lf 3342703)) (node (lf 29140078370853) (lf 125908377182403) (lf 130307900137643) (lf 983047)))) (node (node (node (node (lf 286739) (lf 15301640209) (lf 286739) (lf 286739)) (lf 8412526040113556504708) (lf 927851487757353094) (lf 139104396091627)) (node (node (lf 385055) (lf 15705112648) (lf 385055) (lf 385055)) (lf 11879686315) (lf 14027448523) (lf 140754468831452)) (node (lf 10268893331) (lf 12349513892) (lf 1794139) (lf 3309873)) (node (lf 2214846487) (lf 12819308721) (lf 6308986912) (lf 13422362629))) (node (node (node (lf 172037) (lf 102264782405656) (lf 172037) (lf 172037)) (lf 26940786663461) (lf 7969930299079227113608) (lf 9298240007368015970476)) (node (node (lf 401425) (lf 131956025983066) (lf 401425) (lf 401425)) (lf 4058562945784431853606) (lf 7583965261) (lf 3219847)) (node (lf 88520954929289) (lf 3825639449) (lf 122060489179290) (lf 3227975)) (node (lf 14966579351) (lf 5033730115) (lf 59380406698020) (lf 16912449541))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 129207314768067) (lf 131957436268718)) (node (node (lf 10403094675) (lf 1917048) (lf 10403094675) (lf 10403094675)) (lf 11216124826914660876304) (lf 1744981) (lf 3211535)) (node (lf 102815008792731) (lf 34638576115739) (lf 68725718556749) (lf 3318163)) (node (lf 2886000675) (lf 46734412161093) (lf 60480052543526) (lf 14227767303))) (node (node (node (lf 9887797121271134814212) (lf 138550545711156) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167055019) (lf 14027432133) (lf 141303419314353)) (node (lf 99516071190675) (lf 417827) (lf 118761551593620) (lf 3211553)) (node (lf 6241361947) (lf 68723570810925) (lf 6376087631) (lf 57349)) (node (lf 88253503491431971867082756) (lf 125908377247941) (lf 1071986469458493610) (lf 1032199)))) (node (node (node (node (lf 1204357) (lf 1916945) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 44535120453641) (lf 130307900350669)) (node (node (lf 1433745) (lf 13422805064) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 13893198023) (lf 16980476124)) (node (lf 18143619768341) (lf 101167217803412) (lf 423388948615282714) (lf 3277117)) (node (lf 4228112411) (lf 17248542881) (lf 6913040483) (lf 14630469637))) (node (node (node (lf 1220741) (lf 125354526933016) (lf 1220741) (lf 1220741)) (lf 252227970163589156) (lf 8560262142083443753096) (lf 62129856897103)) (node (node (lf 1450129) (lf 15301656676) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 132505178595533) (lf 3350935)) (node (lf 119307817394325) (lf 8120639513) (lf 8389369947) (lf 3260747)) (node (lf 2214846493) (lf 5570617411) (lf 130307766132901) (lf 1187847))) (node (node (node (lf 79791760605864921497911300) (lf 11275272232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 1679437) (lf 62129856946257)) (node (node (lf 29138736029715) (lf 138554572243056) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 51132995510293) (lf 3326223)) (node (lf 120409073885339) (lf 279255615845777434) (lf 139103053766869) (lf 3195245)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 132506789388457) (lf 15301640199))) (node (node (node (lf 1286277) (lf 119859250413626) (lf 1286277) (lf 1286277)) (lf 1053944578930204834) (lf 15906480325) (lf 9445818463007429755056)) (node (lf 117110136283283) (lf 1482805) (lf 1777863) (lf 3195173)) (node (lf 4093878293) (lf 1564735) (lf 8523603999) (lf 139269)) (node (lf 99517145063587) (lf 8412670172895966150788) (lf 1941613) (lf 11274616849)))) (node (node (node (node (lf 1335431) (lf 983057) (lf 1335431) (lf 1335431)) (lf 6912598055) (lf 43985364631560) (lf 139104396091621)) (node (node (lf 1695879) (lf 15705210964) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 16040714439) (lf 8523726910)) (node (lf 18143619751945) (lf 4228177943) (lf 122610379350219) (lf 3350935)) (node (lf 6375858207) (lf 104465954111648) (lf 6913024035) (lf 835589))) (node (node (node (lf 73735) (lf 10201530392) (lf 73735) (lf 73735)) (lf 128104447402149) (lf 120410416455883) (lf 69826438291535)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 1080978823360118928) (lf 3326217)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 51133398294557) (lf 3162451)) (node (lf 10805829785) (lf 13624729795) (lf 129757943210148) (lf 11274616839))) (node (node (node (lf 237585) (lf 109963242962996) (lf 237585) (lf 237585)) (lf 1342104577880981547) (lf 7315529805) (lf 62129789599792)) (node (node (lf 29139004497941) (lf 16912466044) (lf 29139004497941) (lf 29139004497941)) (lf 16174686381) (lf 414377900465750036) (lf 3277077)) (node (lf 120409073868947) (lf 104466155389082) (lf 139103053717709) (lf 3162479)) (node (lf 24741763391523) (lf 117111478853827) (lf 131957033566376) (lf 1916935))) (node (node (node (lf 1679533) (lf 131953878499386) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 5436465227) (lf 6577340466)) (node (lf 117110136348821) (lf 33538930286629) (lf 1826967) (lf 3227943)) (node (lf 10537361557) (lf 69823216705583) (lf 14967070927) (lf 10200743941)) (node (lf 125906229436579) (lf 56630151028807) (lf 68727060930637) (lf 12482723857))))) (node (node (node (node (node (lf 155655) (lf 14228267092) (lf 155655) (lf 155655)) (lf 6641602578041397330052) (lf 13490512067) (lf 13429788193594314162220)) (node (node (lf 253959) (lf 119860189937736) (lf 253959) (lf 253959)) (lf 4094009381) (lf 6375989319) (lf 8389361724)) (node (lf 1677910035) (lf 252230719546621972) (lf 14564270233) (lf 3178801)) (node (lf 990879889489084564) (lf 12819325103) (lf 6376005665) (lf 12080685108))) (node (node (node (lf 873787397950718084) (lf 1187966) (lf 873787397950718084) (lf 873787397950718084)) (lf 95668787273862) (lf 128107668906181) (lf 139104127590605)) (node (node (lf 1187857) (lf 125358956118106) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 7583965263) (lf 3162371)) (node (lf 88520954929301) (lf 34088216215574) (lf 122060556427418) (lf 3342661)) (node (lf 12819095707) (lf 140749837828256) (lf 55531981545509) (lf 16107217008))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 128104447385737) (lf 120410416439491) (lf 132507192090831)) (node (node (lf 5570256915) (lf 16912449638) (lf 5570256915) (lf 5570256915)) (lf 62125695672361) (lf 6107586627) (lf 3293453)) (node (lf 50031738707987) (lf 101716906541208) (lf 6241820701) (lf 3178845)) (node (lf 2885984291) (lf 46734412128323) (lf 56631493189671) (lf 12483354682))) (node (node (node (lf 368669) (lf 15704948788) (lf 368669) (lf 368669)) (lf 129205167038635) (lf 13758980293) (lf 141303419347177)) (node (lf 83418980732527781374738436) (lf 3557187619) (lf 121510330671253) (lf 3195163)) (node (lf 2214830107) (lf 68723570860085) (lf 1135028616763637916) (lf 3252619)) (node (lf 55528357437477) (lf 117111747322053) (lf 131407411765419) (lf 1106040)))) (node (node (node (node (lf 548883) (lf 15302008932) (lf 548883) (lf 548883)) (lf 1368103) (lf 1646665) (lf 132507057873101)) (node (node (lf 647199) (lf 131954818023496) (lf 647199) (lf 647199)) (lf 11611234469) (lf 14027448519) (lf 17181941996)) (node (lf 10671562903) (lf 12349513876) (lf 52233044189267) (lf 3178813)) (node (lf 4228128799) (lf 17248542905) (lf 51683221176352) (lf 13422862408))) (node (node (node (lf 303109) (lf 109961363914776) (lf 303109) (lf 303109)) (lf 22542605918217) (lf 8560226109437932765320) (lf 9298240007367613317292)) (node (node (lf 663569) (lf 14630715482) (lf 663569) (lf 663569)) (lf 11879702699) (lf 7583965257) (lf 3227907)) (node (lf 119307817394327) (lf 8120639541) (lf 1810525) (lf 3342663)) (node (lf 14966841503) (lf 5570601027) (lf 55531914428452) (lf 16912523388))) (node (node (node (lf 40134926082057) (lf 11275124776) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 981897982156300482) (lf 131957436039342)) (node (node (lf 10403111059) (lf 16913350780) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 51132995625029) (lf 3244303)) (node (lf 120407194837147) (lf 279256166205636650) (lf 68725718556701) (lf 3195235)) (node (lf 6644129827) (lf 55530505183301) (lf 56631426072614) (lf 14228185172))) (node (node (node (lf 1286289) (lf 12080627764) (lf 1286289) (lf 1286289)) (lf 129205167022243) (lf 14832771277) (lf 9445818464107210014896)) (node (lf 117108257235091) (lf 417811) (lf 120960574849172) (lf 3244321)) (node (lf 2214830101) (lf 68723570810909) (lf 8523604059) (lf 1105925)) (node (lf 88255274378863047984037892) (lf 7822338331541218279556) (lf 1071986469458493610) (lf 1106046)))) (node (node (node (node (lf 1335429) (lf 1917073) (lf 1335429) (lf 1335429)) (lf 6912548903) (lf 44535120437257) (lf 130307900350637)) (node (node (lf 1695889) (lf 119860995244116) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 14966972619) (lf 140754468831452)) (node (lf 13745439023113) (lf 4228325415) (lf 423388948615217178) (lf 3309885)) (node (lf 6375596059) (lf 17248493745) (lf 6778806339) (lf 14630821978))) (node (node (node (lf 1351813) (lf 10201382936) (lf 1351813) (lf 1351813)) (lf 252224121671548936) (lf 1663051) (lf 62129856897071)) (node (node (lf 1712273) (lf 15705342052) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 132505178595529) (lf 3178761)) (node (lf 6789122479188201341064) (lf 31339638497305) (lf 6241869853) (lf 3342667)) (node (lf 2214846489) (lf 6644359235) (lf 128108474179749) (lf 1105937))) (node (node (node (lf 110512261243017) (lf 138549740404776) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 5167996997) (lf 62129856946225)) (node (node (lf 46730922074131) (lf 16107159664) (lf 46730922074131) (lf 46730922074131)) (lf 16174686383) (lf 50583239802948) (lf 3178773)) (node (lf 102815008776339) (lf 105015911211163) (lf 121510733455517) (lf 3244397)) (node (lf 11476983971) (lf 97926681079912863791333380) (lf 128108474212521) (lf 15301927012))) (node (node (node (lf 1417349) (lf 125356808634426) (lf 1417349) (lf 1417349)) (lf 1053944579064422562) (lf 15906611405) (lf 811091)) (node (lf 99516339658901) (lf 33538661834789) (lf 1777815) (lf 3227941)) (node (lf 6241361941) (lf 4228341807) (lf 69825364451407) (lf 1187845)) (node (lf 125905424130211) (lf 8412670172896167501956) (lf 68727060930661) (lf 11275477032)))) (node (node (node (node (lf 1597575) (lf 1187960) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 43985364615176) (lf 132507057823949)) (node (node (lf 1433759) (lf 131955623329876) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 16040845519) (lf 8523595838)) (node (lf 31338296188949) (lf 34088618967078) (lf 122610379350171) (lf 3178821)) (node (lf 10805829787) (lf 140750240546992) (lf 13060754226330580041762) (lf 1089638))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 128105521160359) (lf 129206509478091) (lf 69826438291503)) (node (node (lf 3422724115) (lf 15301853284) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 1080978823225868432) (lf 3178765)) (node (lf 7969822190145161576584) (lf 12416622761) (lf 68725718605901) (lf 3195219)) (node (lf 10805813401) (lf 111063963566275) (lf 127558718357668) (lf 11275395112))) (node (node (node (lf 368657) (lf 116560312827956) (lf 368657) (lf 368657)) (lf 102816082665643) (lf 6241755205) (lf 62129655382064)) (node (lf 46731190542357) (lf 16174686377) (lf 50583239688212) (lf 3211543)) (node (lf 837756402579759250) (lf 12550750362) (lf 139103053717661) (lf 3211631)) (node (lf 29139809902627) (lf 125907571876035) (lf 128108407095464) (lf 1917063))) (node (node (node (lf 918828892453732484) (lf 12483231802) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234859) (lf 5436465223) (lf 2072701)) (node (lf 6641530511650192507012) (lf 31339638464533) (lf 1630359) (lf 3162411)) (node (lf 14832345243) (lf 69823216705567) (lf 14967070879) (lf 10201636888)) (node (lf 99517413531813) (lf 12027628456416746422278) (lf 68727060930605) (lf 12483436602))))) (node (node (node (node (node (lf 286727) (lf 14630469649) (lf 286727) (lf 286727)) (lf 8412490009117514285188) (lf 13893181639) (lf 13429788191944442740780)) (node (node (lf 385031) (lf 125357748158536) (lf 385031) (lf 385031)) (lf 7315234853) (lf 7449731143) (lf 68726725247036)) (node (lf 2080579607) (lf 270245118056103956) (lf 119311307448473) (lf 3211569)) (node (lf 1302559) (lf 12819325087) (lf 6241787937) (lf 12482723845))) (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 95668720124038) (lf 128106595131529) (lf 139104127590573)) (node (node (lf 139273) (lf 14630568026) (lf 139273) (lf 139273)) (lf 7449468967) (lf 5436448841) (lf 3187075)) (node (lf 84122774184073) (lf 1515577) (lf 999920078253801626) (lf 3162439)) (node (lf 14966579355) (lf 1597507) (lf 59930162274341) (lf 983045))) (node (node (node (lf 1368199) (lf 116559507521576) (lf 1368199) (lf 1368199)) (lf 128105521225897) (lf 129206509461699) (lf 132507192090799)) (node (node (lf 3025491222364862709779) (lf 1032294) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11215841098488869093392) (lf 6107586579) (lf 3326221)) (node (lf 10404224882845128286226) (lf 1531963) (lf 8389369933) (lf 3342685)) (node (lf 3422855203) (lf 55530505150531) (lf 61029808136231) (lf 13422362631))) (node (node (node (lf 630813) (lf 131953475846196) (lf 630813) (lf 630813)) (lf 102816082649251) (lf 14832738507) (lf 141303419347153)) (node (lf 83418980840616371454885892) (lf 3557187603) (lf 120960776315076) (lf 3277083)) (node (lf 1946378261) (lf 68723570860077) (lf 1135028616360984732) (lf 3187075)) (node (lf 55528894308389) (lf 125907840344261) (lf 130857723322570) (lf 16912449543)))) (node (node (node (node (lf 548899) (lf 835601) (lf 548899) (lf 548899)) (lf 2751782947) (lf 44535120453701) (lf 132507057873069)) (node (node (lf 9961593105864873607174) (lf 13422755912) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 14966989007) (lf 17181941980)) (node (lf 711652314142883974) (lf 101167217803412) (lf 51133398278171) (lf 3195197)) (node (lf 6375612447) (lf 12819243169) (lf 6308888608) (lf 14227767301))) (node (node (node (lf 565253) (lf 116558433779736) (lf 565253) (lf 565253)) (lf 26940786647049) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 1187977) (lf 138553095848026) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 101553901283135817486237712) (lf 3260675)) (node (lf 88520954912905) (lf 3825541145) (lf 6241869909) (lf 3162443)) (node (lf 8191210140627843104918) (lf 6644342851) (lf 59380406452260) (lf 1032197))) (node (node (node (lf 79790579942186610048679940) (lf 15704850472) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 1053955576194228418) (lf 131407344681134)) (node (node (lf 84672462880915) (lf 1917054) (lf 84672462880915) (lf 84672462880915)) (lf 11879702701) (lf 51132995624981) (lf 3260687)) (node (lf 102814874558611) (lf 279256166205636634) (lf 105181121517887267174711324) (lf 3309923)) (node (lf 3615787041520735256611) (lf 55531042054213) (lf 60480052314150) (lf 14630469639))) (node (node (node (lf 1417361) (lf 109963645616186) (lf 1417361) (lf 1417361)) (lf 837765199746654370) (lf 15906513101) (lf 8892402629997261095088)) (node (lf 99516339626131) (lf 3959840803) (lf 990910679573102740) (lf 3277089)) (node (lf 4093911069) (lf 11658617006051033448476) (lf 6376087583) (lf 1089543)) (node (lf 88255274414894044026257412) (lf 8412634141899923931268) (lf 129758144315562) (lf 10200743953)))) (node (node (node (node (lf 1597573) (lf 16107044881) (lf 1597573) (lf 1597573)) (lf 56628003266595) (lf 43985364631620) (lf 139104127639757)) (node (node (lf 1302663) (lf 125358553464916) (lf 1302663) (lf 1302663)) (lf 1062946280693907620) (lf 16040714443) (lf 69826438225983)) (node (lf 18143619768329) (lf 4228276263) (lf 414381199000682522) (lf 3277119)) (node (lf 4228112407) (lf 17248493729) (lf 6778806307) (lf 15301640197))) (node (node (node (lf 1613957) (lf 15704719384) (lf 1613957) (lf 1613957)) (lf 252227970163589128) (lf 1486230763086635074) (lf 69826572574799)) (node (node (lf 1204243) (lf 131956697071716) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 132505178579145) (lf 3211529)) (node (lf 7969714099905612644488) (lf 66524279119913) (lf 51133398294605) (lf 3178833)) (node (lf 2214830105) (lf 13356277955) (lf 130307497435301) (lf 1187975))) (node (node (node (lf 6198790635083801870468) (lf 11275321384) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 32438613270563) (lf 5436448837) (lf 62129789829200)) (node (node (lf 46731190509587) (lf 16912449656) (lf 46731190509587) (lf 46731190509587)) (lf 11879686313) (lf 50583239802900) (lf 3195157)) (node (lf 120407194820755) (lf 12752216234) (lf 139103053766861) (lf 3309933)) (node (lf 93469629776035) (lf 97926681115943859833552900) (lf 132506789159081) (lf 835591))) (node (node (node (lf 1417373) (lf 12483084346) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 8707854109071898132676) (lf 811059)) (node (lf 117108525703317) (lf 33538661834773) (lf 1827015) (lf 3309861)) (node (lf 6241624093) (lf 4228341791) (lf 69825364451359) (lf 1089553)) (node (lf 99517413499043) (lf 1630279) (lf 62129722662989) (lf 12080021521)))) (node (node (node (node (lf 1335443) (lf 16912449553) (lf 1335443) (lf 1335443)) (lf 96218610196643) (lf 128106595147973) (lf 132507057823917)) (node (node (lf 1695903) (lf 14228062292) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 8781650092566125297862) (lf 69826371108926)) (node (lf 252215324504653832) (lf 34088618967062) (lf 121510733373595) (lf 3195205)) (node (lf 10805829783) (lf 140750240546976) (lf 1876069) (lf 1916933))) (node (node (node (lf 319495) (lf 10201579544) (lf 319495) (lf 319495)) (lf 101716705222821) (lf 120410282221763) (lf 13503521126143398363182)) (node (node (lf 5570207763) (lf 1917030) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 6107603027) (lf 3195149)) (node (lf 7969822190145161560200) (lf 12416622745) (lf 68725718605853) (lf 3227987)) (node (lf 725166411895472272) (lf 1613893) (lf 129757741613220) (lf 12080021511))) (node (node (node (lf 630801) (lf 119858847760436) (lf 630801) (lf 630801)) (lf 129204361732267) (lf 7315497029) (lf 141303419363561)) (node (lf 46732801155093) (lf 8855234388183685070992) (lf 121510599237829) (lf 3227927)) (node (lf 981871590655615122) (lf 104466155389082) (lf 1135028616763703500) (lf 3285391)) (node (lf 55528088969251) (lf 117111747289283) (lf 131957033337000) (lf 16107044871))) (node (node (node (lf 253969) (lf 138550948364346) (lf 253969) (lf 253969)) (lf 3288703013) (lf 6376005711) (lf 68726792364093)) (node (lf 7822122132367603810436) (lf 33538661720085) (lf 122060287819926) (lf 3195179)) (node (lf 10805813397) (lf 8523341871) (lf 122610177917086) (lf 11274616837)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 68726792429645) (lf 13422362641))))) (node (node (node (node (node (lf 548871) (lf 14630920282) (lf 548871) (lf 548871)) (lf 8412526037914533249156) (lf 13893165251) (lf 132507057873125)) (node (node (lf 647175) (lf 13422608456) (lf 647175) (lf 647175)) (lf 7315365933) (lf 7449862223) (lf 141304224653533)) (node (lf 10256524826167014998022) (lf 270246767524872212) (lf 119311240331416) (lf 3244337)) (node (lf 2214846491) (lf 105015844126878) (lf 6308986960) (lf 12483338298))) (node (node (node (lf 73733) (lf 98966247473176) (lf 73733) (lf 73733)) (lf 1384489) (lf 8560262142083443769540) (lf 8855504637150434525356)) (node (node (lf 270353) (lf 15705260122) (lf 270353) (lf 270353)) (lf 7449600047) (lf 62127843418185) (lf 3195139)) (node (lf 119307280507029) (lf 3825639465) (lf 120960977551514) (lf 3211591)) (node (lf 12819095703) (lf 4765294659) (lf 59380406698052) (lf 1089656))) (node (node (node (lf 1630343) (lf 119858042454056) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 129207314800843) (lf 131957436268750)) (node (node (lf 10134659219) (lf 16108044400) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795126800) (lf 12470404363979179180050) (lf 3162383)) (node (lf 10404368998033204142098) (lf 34638710399003) (lf 8389369885) (lf 3162463)) (node (lf 6644080675) (lf 55531042021443) (lf 60480052543558) (lf 13422878792))) (node (node (node (lf 630829) (lf 12080578612) (lf 630829) (lf 630829)) (lf 129204361715875) (lf 15906480331) (lf 141303419314385)) (node (lf 86321931657363) (lf 483379) (lf 120960776315028) (lf 3178785)) (node (lf 4093878299) (lf 68723570860061) (lf 1826911) (lf 3219847)) (node (lf 55528894341157) (lf 125908377215173) (lf 130857723322538) (lf 16912539772)))) (node (node (node (node (lf 9518817198302440767492) (lf 1187942) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 40136939708425) (lf 139104127639781)) (node (node (lf 1302673) (lf 138551887888456) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 16040730831) (lf 140754468831452)) (node (lf 1253401) (lf 12148048020) (lf 423388948615282762) (lf 3244349)) (node (lf 2080595991) (lf 17248542897) (lf 6174670880) (lf 14228168788))) (node (node (node (lf 1122437) (lf 119856968712216) (lf 1122437) (lf 1122437)) (lf 2066251531580122365960) (lf 8560262142083443769480) (lf 69826572574823)) (node (node (lf 1319057) (lf 14630764634) (lf 1319057) (lf 1319057)) (lf 16040468655) (lf 114912858317001) (lf 3326211)) (node (lf 101715631349909) (lf 8120639529) (lf 6241869901) (lf 3195211)) (node (lf 1318945) (lf 5033746499) (lf 130307766132933) (lf 1089662))) (node (node (node (lf 79791760533807327459983364) (lf 131952670539816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123400) (lf 1053962173398221003) (lf 1974385)) (node (node (lf 1220629) (lf 16107110512) (lf 1220629) (lf 1220629)) (lf 11879702697) (lf 46734814781461) (lf 3293455)) (node (lf 120407060603027) (lf 270248416591036442) (lf 121510733455565) (lf 3178861)) (node (lf 11208532131) (lf 55531042086981) (lf 132506789388489) (lf 14630838362))) (node (node (node (lf 1679505) (lf 116560715481146) (lf 1679505) (lf 1679505)) (lf 1053937981860438178) (lf 14832738501) (lf 9445818464107209818288)) (node (lf 117108525670547) (lf 3959840787) (lf 1827033) (lf 3178789)) (node (lf 6241394717) (lf 11658900734477227884572) (lf 8523604047) (lf 1106053)) (node (lf 95119098552483) (lf 8412670170696942895236) (lf 130857655943338) (lf 10201735192)))) (node (node (node (node (lf 1204359) (lf 16107315312) (lf 1204359) (lf 1204359)) (lf 6912532515) (lf 40136872591368) (lf 139104127639725)) (node (node (lf 1433735) (lf 14227914836) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 14966972615) (lf 8523726942)) (node (lf 31338296188951) (lf 3422871575) (lf 423388398255423514) (lf 3309887)) (node (lf 6375596055) (lf 17248428193) (lf 6913024067) (lf 15301910628))) (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 252227970163572744) (lf 113813212455107) (lf 69826572574767)) (node (node (lf 1543675923) (lf 15301804132) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 941365585509941392) (lf 3227913)) (node (lf 7969822190145161576596) (lf 66524279119897) (lf 68725718605909) (lf 3342673)) (node (lf 10625473221738958618640) (lf 13624713411) (lf 129757943210180) (lf 10201653272))) (node (node (node (lf 7379382255801213173892) (lf 102266661453876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1342097980676988962) (lf 6241787981) (lf 62129789829168)) (node (node (lf 46732801122323) (lf 1032312) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 46734747664404) (lf 3227925)) (node (lf 120409073901723) (lf 12752216218) (lf 139103053766813) (lf 3342701)) (node (lf 1351717) (lf 112713432342723) (lf 131957033566408) (lf 1106022))) (node (node (node (lf 1679517) (lf 15704997946) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 1695823) (lf 679987)) (node (lf 117110136316053) (lf 29140480991253) (lf 14966907031) (lf 3211559)) (node (lf 10805813403) (lf 8523341883) (lf 12913288357382577569822) (lf 1187973)) (node (lf 125905692565667) (lf 56629748359235) (lf 62129722662957) (lf 12080783412)))) (node (node (node (node (lf 1597587) (lf 16912621692) (lf 1597587) (lf 1597587)) (lf 783718705347707014) (lf 128106595147913) (lf 139104396091597)) (node (node (lf 1695919) (lf 138552693194836) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 1712209) (lf 17249050865)) (node (lf 252219172996694024) (lf 30789681332246) (lf 122610245001371) (lf 3227973)) (node (lf 14966595743) (lf 140750240481440) (lf 59930162520133) (lf 1917061))) (node (node (node (lf 581639) (lf 98967321215016) (lf 581639) (lf 581639)) (lf 128104984289445) (lf 129206375243971) (lf 13503584177088541343790)) (node (node (lf 1812127763) (lf 16107044966) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 5704933443) (lf 3244301)) (node (lf 1269787) (lf 101716973658265) (lf 6241820749) (lf 3277139)) (node (lf 1335331) (lf 46734143692867) (lf 1062977070777794724) (lf 12080701492))) (node (node (node (lf 237573) (lf 125356405981236) (lf 237573) (lf 237573)) (lf 102815948431523) (lf 7315628109) (lf 132507192074417)) (node (lf 46732801187861) (lf 434227) (lf 121510599237781) (lf 3277079)) (node (lf 981886983952629915) (lf 33539064504365) (lf 995415378645057692) (lf 3309935)) (node (lf 55528894275619) (lf 125907840311491) (lf 1080992018976014504) (lf 16107233392))) (node (node (node (lf 385041) (lf 12483280954) (lf 385041) (lf 385041)) (lf 4094042157) (lf 7449747535) (lf 8389492828)) (node (lf 7822230220957683957892) (lf 270246767524986916) (lf 14564368585) (lf 3244331)) (node (lf 14832378013) (lf 8523341855) (lf 6376104017) (lf 11275378728)) (node (lf 125906229469349) (lf 12027736546106338197510) (lf 68726792429613) (lf 13422960712))))))
set_option maxRecDepth 524288 in
private def p2460454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c509806b0eee1ed4037852b0aca27cc33f869906420c742f8862d04260b7c17388130fe61fdc3fd85e50bce0cec48980f1061527364e588170d3e289c41189cd0d3128be08089aa9397203c50989cb0aa2193c05880af10461a8431789a193421a624e5c64f0122024c4e5880f0c96208c31788130d32284c1b883770ff6289c3438a2e947307fc1234a3781ba136a51ac62d0bcd28ce1e684da94630d041cc4a2f8bca28b628e835694570dc434c4a1d81960d5a509c8071426205c411856b143928a616f8a2383ca0c0a509ca130d3e288a509ca23100e208c2b58a12939b02cc05889cc944f02c405789a0944b164433c4a2380d601bc2b14a218a5627fa50fc62d0d3128764ed880e943715ac4e94a198c5e285250bc5cf12e528562b586968d971b2c0464a13816602c434b89cd8c5a27343374a1186ee1a6a4ddc01f02b226ea507c5f1141b14ac33f4a0b82020c72504c5f30b4d281e2f885b8940b0d8c3414a0382020332500c213063d27de2e7880f0b22202a4e8c9f71046159c4e849ff8be619fa4fec591135d27ee33a85c893a302c405789d093ef024c047857d0a36208c2b389f707161a6c1bb89f986ae1fea4fbc8230ace02c4057869b13eb0dc41cc49f3815e02b4192832b06621fdc3f789f18a0203dc09e49ef8a360d5a4f6c2df05fd27ae1fa89c093cf033c4f349e981e20c3a4f3c3bd09d127960f2891e93c71a7c33849e18c5a1a5a4efc5f10b4d27761fd892b0119276e317869693b3037418149d78b22275610985c893a712ac2c349d1938e0e7a4e7c5e5102527363048812939701bc03585649393172c10987f2938f0dc434d49c587ea10a24e1c62d0cd9270631685c6937f154429049bd836616324ddc44d0a5126e62a084d4927b0f3449e49b78956196a4dac3cb0b4d26ce1de84ea936317c434849af8426172a480c4bf098223c2353c7670d4d1aa635483c7120123ee47d808c935b12ac32a49ab85be0c724d4c0d90601269e3d887730146040c08288e6934b159c29149a38d7601a2471c8e30d791a9617286a38d4a1a8a4d0c371073d267e06e84d4933b0374180499b879a169a4ccc08d0c7a1b3c3a4875e8e5b1d943964997876e118c1f849958d3e1a34345855b0c3d264e23783ea932311bc1f8498d8d1618944c6498f8d1618844c6c8fd0d19262e0258120931306740d3839e91fb155c47e4987842608ca4bdc3e1004525860bf847312c1258e16d839a92b30874126494f86aa094412781d10562089238ac6cd0eba1c524a3c1ff0ba216e2386c7670e191dc62a88690800300043d283371275017e23e896280031e943c08001066200a401387990f5a04840d787a50662017c3be87710d3218bc3d089458676251a3b8c02b004e0dc418c839f073a0afc19d89588e8f1d943a34001820200b401480010f521a7c3d687a10f3218bc4a083190b92173434b87710ce60fd42b3878909ae13f427f878c800300043d64771805a009c49e4117805a00a44a7405f84262512000c02700521e941988121020a1e0408b879900020c644a2877d06760c240ff897a8003018402f80010d321a6c3b8863b0d8e1b2435286a90e161bf412b85810d060db41738350930b0cec368c2db07311ac604686b10da1260e1b1834c930312ac2c6497f82b214a24bec79912f724fc3ca49798cee135a4bbc61b00f525d631c869692e70f9c2db461f8c3e25824b8c62f12df16442e3496d8b22172a4b5c5910c5e17224b4c2b70141259e1fa85c692cb15bc2c6896388fe1a5a4b0c62100f5045e08b896106621e92370c7650dc1258601480270241257e34d84870d31257604681470d921b8e3b386e292b717cc48f4959845e1df24abc579088e14a24aac3dd09c9254e312807a929f150426d4117929e045a4a8c5670d2d253e1b8813f0f5a0ddc1ab8784924b00b40148924929b159c34d493b805600a4493c2df0605045e49381171275252e2b5869a927724ec3be89458056009c11947718ee21da434d8699090e251249dc31b0cea0b7c3c0833b12761e544a4c1ff0611251e16d83a2928b18ec046494385b6093a493c927022e0c5c18c877d041600ac01487990f5a24fc3ca89410f420b6c2e883030f020cec0ff8248928318bc34c493f8b2224ea49ec4ab083524ee016802b0b5524e62988682926f0fe42e349358b2216aa499c6a50df6095a37cc7630df124c6170892f805600a4181492d8c1e1a2a495c6cb0e531d8c3944929811a1b2435486fd04ad249e1098798924b12f426b492385c20d8c17f4921879a16aa48fc5910b5124762fc85fb00d1246e270830e923316ec2dc84710c3a01ea48bc5bb0b7211c41f5491582a205640ab89150046097c132807b0872028248ac15102ae10f4221807b04b60282489c44904d6008a488c467051a01ea487c1d70b792436067830292170d5c0d58522921305642914907879a134a482c2130635240e23985e492031a9c00748ff81ae1352477c00f03ce23ba47ec55500f523ee36488f980d223de35486bc8d471a8c00748f5889217b2479c0df11e3003c477c0690d461d9435d48ed8d8e1d9439a48eb8c2e185403d48e986ee1a62200c40108860eea473c21704322396007808d0d4e1d9c36448e38d522386364808c91bf0edc2f248dd81ee13a246dc031019205e40ad808f00f5) (ReplayFast.packedGroup 6 0x224c2f4835706aa06e448a85210af229c2544c8e312392a1606c836b060129f60b9830094d72284535889f150a18bc44b46c380d21d243614a738ce6169a52cc5f10b79281e29888928727040418f423d8a8a19fa0cec897033a0d041c9823d11360b6c4018a58847b2a24113840b033a0d0419d885b072622844018a73112a174c52c82bf047a281a539c59112e225ac53e82190b4e0e9c5394a8d8762171a545c59111292a260ce833b10b60e4c45082df112e18b420588010f1a18bc44c889b05b6175433585f10c0e182444a889f0b222a2433c46a78d4e003a52cca59073d29ce400878d14fa247c2d381e70cae195416284550e120f44390c7490e4124ae06880c4872724ac44a85d3033a0e4c3e588030f1e2a2c1ab835511422a34539889b0d2e159c50a889302a224544bb85210b6e0f942b24a8d8f96200c3c78a151126245434b85670a421a1c47e828b0b712a2e44b88a10c5e226c31687cb10061e3c44c86070bce098c3368269096a12cc03d80a102920d5a495c19d0676216c16f840b10021f2444b88a10b222a2c2e482190d2e15c42b7808d12562a32545c8a1112e067419d885b07260b7c317889b0baa1a7c545889e91ef0b1403488f70e092a362c885c70cf20ec41fd4a8b8c5a102c3e588010f1a1f24401878f0b2218e431d867911322a242f885fd0bfe19b425a84b306aa09a413180a100f606140b088fa95131a0433f85a706d60da42a283ab150f01a41e886bf0e3f1d8c38f4a85942a224c3e588030f1e22641aa826312a223f429089150a452a0e14d829906352a06067830094ff1d9c38e4a7d8be217cc5374a07940e195a53dc0c902f203fa53cc1d1041129de029813294eb06bc1cc4a678a561a4250ec1d306a91c1e298867e83530a2c1aa419d912e089c400878d0f92200c3c7819d035216744a4885b113a1c1c450839b073a0afc16d82d5113618bc32b86590be2127c50e882d14ce29be345889e94cf0cac3178a6105be1a641bf837d14dd298610b85990b9128762e9850300a606ec53084308e0f200c3c78a1d057e0b6c16a889b114218bc32b85f10e0e1a8250ec5d31292216c16f889d0656299c50e4a738c9e1a82538c0a104d2226238ac6310c66023438a838094cf140c02981390276033c1cb830303ae094252cca6306ad06a60d488a114b2226c16d8a1c91db12b4476808c94b32254401878f0c5e287415f82d50cae17c42f98707113d287640185e8929f098c1ac47078d2223f450a88928d1f09ac1aa45e986ae298c1cc41a9912a06742818053027606e40d4868f113e1b442f488a08353140c029813b0f960e5c0d485d5129d06a6281805302760e5c400878d1136228431785910816089c53385f50bee25ac4b8820b04320fd412381d70b560ef41d383d108521c7c24f87630cb21c1c162419d8f96200c3c781010352252442d82df113a2874195831f041629640ce4a6f8c5e195c32c85fb00be023436487670d7a1bc448e81eb01b20c0a534c1d705fd29662e9810b0a06014c084824f049a0b3c0f980a10046101452c4a1d820229a43e58a1d021a06841ab4a699292216c2e9850300a6227419582df063e082c127824d072e075c486813c83531f2c0d48a69033b0e7450e819d021929a60d488951142042c029868f113e17a4368c96311351a3e02985030f96200c3c7839b073a0b3c16a81bb014201ec20284af08520f5c4c884710d1d17a62f98a6c8353227408087cb10061e3c2f4882d066206a444d82db0baa1b440d7819d037a047c086807502fa012400e830b041209420d4c8a10c9e18bc0d48a69113d06a63e588030f1e287408681a10352067434b83990ad60b5444988fd0a4517a63e5878f0a06014c0848a6f11360b6c2ea8251049e073c011822508060ac415c842d085e265c33285e9113129be08480530216225445088030f1e29ac44f835506ae29b42f88691113205ec13188fd02b929b63178a6694d7193c534c67b0d41299e2c885a90cae17240eb82bf0416091a532c32b10b5298e0cd8177037929861f2807a94bf11141dd4a5d8ba616da52dc4b50cd929661ed842c94af10ec222807b004605341ab4a5587ca16da529c08d147e1aca4bbc61d12ed2946162808d147e1c0a392c7650e49293e2d485ad0b260f42526c2e706ee0d32525c07700ea189a4e4c54713921a0a524c55b0ab201ea48bc917006a16ea523c591133529160f985b892d301144b44a43897a241a520c591117928fe3b286c6947b0edc2264a3b806200d427547598eca1d62509c2e105fd282e1e6841493ef17dc2d449d1877a169a4e7c6071025244e489881a939b19dc26a4913939a208c40f89cb102e14ac48989a1816602c4057867f0be219bc31689a092f70dc450549139046207c4e5881700d601bc295891306e20ddc3fd856512f619fa4e4c16d0b1125ee2f88a13101e02c405780ad012201b43bb87b506ae0d5428e815912f6202c2c888130bca09ac316865d044a172410987f3130a0824125497b81221ddc3da8093139e193432e826b12f616da489ca3b0202207c035806f0aca203c41189cb102e284c4e880b301621ed4049852b0cfe1a642f8862d0cda204c2f285e70a3a112448984df09fa0fd420485d513ee2722489c4490eee1ed4066891300461fec0e88a05061e1fda51dc80f1046)) (q (ReplayFast.packedGroup 6 0x2a8e508887694f306940ad47df8fbe231a3f5c83d10aa2244255804b08311f9e45d885513fa23123f1c65d0cc617923efc5f311651f6e274818109c91f5e16e82910512179a3e9ca050cfe17cc42f47cf80ee056a3e5c5e50f7e18aa3e3c5e70f8716f43ddc1d10f751efe2f2828d0bdd1eee14582028f6f078c48f40238f46008a3dac78f0f751eae3d587b68f671e9c3da47778f5e1eca3b5c79f0ed51d9e3c587668ecb1e0c3b247638ef61d8a3aec79b0eb91d463cb87508e9b1dfc3a6474b8f0e1d2a3a4c7930e9102863bb80a08e831ddc3a0473f8eea1cfa020c02f008100de3b680368e33009438c476f806629e202ac02f00a9015e0178056809f0294027404d814a0132028c0a500a1013e01c804e809b00e4026405180720142050c76f0141006e00d80a0803300640504017802e0282011c7df00451eee3e580228f6f1f9c01147b58fc6008a3d9c7eb00451dae3ed80228ecf1f1c01147658f7e008a3b1c7b700451d763eb80228ea31f4c011474d8f76008a3a5c7c300451d263e780228e831ed4011473f8f66008a04bc0970045025604a8022808f011c0114045808a008a020c041004500de01b80228e331dac01140998132008a021c043004501a638c8068801f1c6400746b98e321ae2046c74901191b063ae86c08d5f1d7435746ad8eba1ab2398c75d0e611b163b186c48d571d8c35546f38ec61bca36ec7630db91b5e3b186d68d6f1d8c35b459b8ece166a39cc7670e711cf63b387508e5f1d9c39746fd8ece1bf2378c7670de11b563b386d48d9f1d9436746fb8eca1bea2cdc74b0b351cee3a6859a898f1cfc26347398e76131a367c739098d1b363a084c68d8b1cf4263408d8d9e0232360c6cd011901a636280688d7f1afc03446af8d8201a2007c6af001d1ab6356800e8d571aac00747158c5e1c52473c03d11cd25860578960931f1a7c4c7493b865624ea083c03b020d0b1e05482c6859302a416441b7814e06da071c02901c5039601480e4858b02a416241ed805607b20f4c02b03d107ae01581ea843700f410d43fb807e0fea1ffc03f07fd0ff601f83fc87a700b41e943d1805a0f42027c027009d0136013804c895b02ac2564051804e0142070c02901c129e61458a7895430cec4a44993806a264a4c8c03513211026023840887df00d41f744bb816612ea25bc0b3096d12e605984b881f700c407d40fd806203f207fc03101fd0b7605882dc80ab010402a40578082015a0dec0af03790436021810c8447011411143eb806a0faa110c045044108960228224843f011410f43f1806a0fc21f6c03507d90fce01a83f2841300cc104420580660812103c033040d080e019820294c702bc5314a7b806229ea51ec4631479265e01a89969513014c09d419d833a22843e5880307060e1405083710d3218b45448898953f111c2904a9d888e17b254dc4af08512a66304868a952b06ec1d14a8986e21a6c2b58a88951f19ac24786709513224c223895706a617ba542c447093929d62b88a5094df0df434c4a6b80a604f2368c5e10a4d1af60bb839c8d771d7c31e45e9834a0d5a0cec5e910061e3c35e889b05b629ac35e889b05b622740ce88810da20d04416833b10b60c9435d88a094d7227c1cf89618d162584346471d8c16183403d46bd833a220436883410676216c19285e9044e1c7435e491d91d61a2a471c26306a91c762f488030f1e226438e889f0d161a341ab817b11d51c7645086d10676216c400878d0f9218d431b891d14ae238c54746d18bd21c743684a3f947e023238ec19d110212ac38e491d94ae2a4c544471d8bd21f2c401878f07360e7415f82cf05aa196432d83570c5a17c40cd81771132028403d86c988761792363c28d04dd1af616f882d10021e3425586550cb217c41408a83058a1c143b386bd14de2a1448e45e9913a06744408a6b11360b6c34f88a1113e17a41928341067620b442d86bb8d762a4c16f8a57044e20043c687c90d8e1a6434b837d0ade023436487670d7a1bc454a8a990d060da4034845908ba163c20d811502320c7c18181c103d51b1e16f8a5711361c74363856f08fe12142c384190cfa046418046c785be29c431685f11526226c400878d0f92023436486cf0ece1d2435e875f152a2a6444a86830ba20da43368069093e11742c384150c7a1a542e2831a8d77295c400878d0f922a3c35d87650d8e29d434c869706fa15bc0464a758f1a200454786bb0eca1b1c16f8a570f9229c40468639112d17a644e8a6b1136228434f889f14ae0b6c400878d0f9229d434c869706fa15bc04686c90ece1af42f4885b05be0cac5498a8f15321a0c1b4806908b20e640d7858e9533151433e8069152f0a1417f45e98f96200c4c285e906ae0d5415a819b0142190c44c4a75913a29ac44d88a10d3e227c0ce888105b618b42f4885b14ea1c7654982df065629c43168a57044e20043c687c912ca023436486c70ece1d9435e871d0d662a3c2f88a95112a1744336849f0b1a163c34a85450cfa0f5418e8301022601321eac41908360e9c1ea4a958bfa17fc0344a938a8e2a461b58682951f1a0433f836b06d215140344a71854e0a9418d4a5786fe24562b8869a8bd30b6c3e588030f1e261448a85f111320d542f4826304d609a40dc80a114ae179248ac7cb10061e3c33f852b0a62) (ReplayFast.packedGroup 6 0x16fa5bac2e106c6200458e8809014a02ac18080cf09d60ef41f38b7388361ff25a0ca050a8a2a4c1bc837b05c20d8c509873116d6076c3618b41069d2d961bc837b16c92dc61f384e496df284c39881db11e12d9639888f911c215bc5b24b6d87c213925b5c2e10e620c0435780b916d31b940a34b67801200342634b658dd2238402f81b70b192d8e354800696831c0412b46a98a82281223cc56f16810d2651f86a911c1001e003834908f12d86432862f10c10a961528ac081ab28fc4708af916a6135426983cf078e268c06a86a696bf2d4c269447988f221a25a1ca3f11c22be45a18b5196a613525a1c0db01a61aa64d183c30d4d0bb659a86790b560bb43544b358b2a164c35344798fee1e0c23c88628693001c1a48b3510a623645a18b5110752d5657c899f16a712fc26086a696a30374199881d0fca0b84284830306ee1ab25a1c853064e142442987a9103a1f940878b4316971cc459881db0d5a2d2c1bd83790d2a2b1259ac349166a001a59ec0df01ae268c35f86a30d6e083c0278232966b2cd441187af167a1a2c47588cc966b2cd45a8833510361e9c59e868b11d623225a8c509166a2d545af8b5116a62d0e1bb822e958b2d0c0db8ac4845f0b8418180dd01ae1cc4598892f0d321a6c2b8856f16b22d2451f88e10d661b9c38189a30dc62be40db81470b1e0d4425284a90392013c163822e96bf0b844978b5d15a600e401e823296bb0294054823684ab09541a74b5b879a134c339892096b30a74152823096af0a8447d4b5585c2142401581e503b607845988b5116a62d2c356869506f60de45628b43036e03745a4805f12ea161c29f8b190d861cee33c84d7075a1cea5a9c76d0f6226343e846ad8d3615bc2b886991662076c01582e10d5a07840ed81e500560b8429f8af916321b0c47086790c760a8439d83ad06960bf426b4b518eea028c4c688088d5b23fc35684bf09a62d3e1d686788d5b1ab435586e50d96051c1508350969b28fc47089a315f20f3c26d4b4b96621a5c34c85710ade0de45a4ca3f0d9623844d18af9078623fc3554ad385c207942678ad291ff130447f43c3897e0f0c2694b4785c20c0406b87e110322b6618e8a7115b2041a5a2c3bd0b792d0e37386e9147e2be45a0c05f0b0d2cfe1e685ac967b155c34649339266268a59dc7970c1e1e7a59cc6570caa0b0455c4b3784c2179a59ac77f0fe611e44264b3185c20d8406f83008693001c1a48b3111b12cce00d801700892cc65088b2f85c223a434a8b2e8e731ce433c4b2f90a6235419a831b165b084c4614b2b809608d2594c6130b792c9e025841a964b17d4591c4a90ca92c360f2859113ca18ec5864b1f836e162a58ec1e514252c1e1de85ac95e707942d64aeb91a22c6c461479391a218bc461474580d21d142a6434986921e4a4aec2a112b91e4e3c78803113211e6346855712390d262a8868c8283124c51e40078f26001c435885b0f021ef43fa886910ba0504579885e828314b425e856b0a221a6c0a08379069211e229ac5970b322392206c535159d001e3c980070f5a1fa4410885511b2228445784bd11ae0cd42068aeb11752b1e30788cc881b079456940078f262b1c58380070ad610344494af98a8614fc47c4af1866a1cc61708af8800f2b1c58e8007081b10344518af11159103619a82e103ca1034267c30308a719cc26785aa800f1a6c1bc837b15be12f42968b171596143c26984d50b12001c043845301be1cc258ecac71126227c34d8b1f163a2252590c52f11f12c7e4968898963b0cd40f28a13068e1a34345852b0be2144433985a8963718bc4744b1983b607844804b178a5a12f44cf4b15897e13043514b138a7e2bf2588c89b13a62202563c2e110a621144238ac7109224b44264ac78ad612f45634b0f8b2a1aaa571c4c50d551e4e5718a110ad61e4a586c5ab11c2117447c4b0b8606033c27389e70a5619cc2884b098c0601a43ab4b07942215ac4554b05901a1f5447d4ae395c623624f3c5ab13ce0c0a581c4c30cf12c060db858e95ff14bc57ec4a50b0d2bee0eb85b895f30d7c0f082fe95ef00cc2de4af5918e12ac4444af3925a218a578c92d114d2bbe296899f15952bb629684d495d724b44664ae986ee0c72573c2c10cb1201e1bd837911f51e4e3c98807115a2b744534ae588be268a571c7af10462b744664ae18956106256fc0ab014e163256ec68d0ab6247223dc8070036005c00c8748881b1e443e68805108e22ac0f2833515a50ff61d9847b09aa134c06b840d08aa0ff256dc2e10cf12b26564814487fb0f4c38d87250d4616641fe4ad98dba1b2a56bc1b715ab1abc3764731836e10d439886ec95a70b8433c83031426164c2ca80df01ae0d7c35189a315a314fc567c3cf09a52b3637381b6959712f429685870b12017c36086ed036e058c2884ac98dc62382563c7b90efa1fc434d837b06f211e6296867909aa144428785930b2a161c05c847911c92b162c489650a7e23ea561c32f065620fa560c2e706352afe29888aa957b123424b842e95771e943f08819119e20e42c48587036a06cc55cc4a9094623ea55bc0f906152ad6198832f10492ace19c804b046d2ac629888ae955f067c0de4aad92ee01ec1f485bc955709ac38e85e695531c742f24aa7813e124c2f787bf04d92a9624b84930775))) (q (q (ReplayFast.packedGroup 6 0x16062b385230a4228ec1a287f3104a140427284e7076e118c07a80eb02b61a4404e88eb089908be1708335045e0cd412a8af10ace14ac291813f0ade15c426482e106ee1a641a882a111c21b5437e82570012076c071830284ab0b845aa416b8ade15c42b582e1000e2d2c0b587cd1762211a0b5c16b10a60cd41bb8b2d158105ae5a585670aa2148c290813f147615bc2b882e102d61fcc3be87b91586209428084e709ca23a45388a4d01ea118c360836106be01ec37686910c422c04427416b85c20cd40b5822f807600f418f416b866a24c4578856f0ae20b841bb8699069a0d441b082a10d821bb4580869f1582084c45f408785c20c041a6834b01ae064c4ae4085800e0954042869b06f60de404387f10f72211c42284bd15dd021e34d837906f61a5c0b58333010e227c3c688010f922274449869f15e2226c31a86ad173e23e455c852f0b0d021e58b8abb1156150c29f808682d71a6c34b822f113e1e3440087c9113a224c19a869f113618d45cf8af102d614cc590416b8f9220043c6869b06f20dec34b86350d821bb41708b4702d60d84180422f8d3608bc29685430a7e1e443e6880511560cd45b2422f8d360de41bd822f11561f8440c8aca845f2b7c56240858ad615c42b787910f9a201442388ad112622ac0428af1175208bc1bc8b9f0d822be4376869f036e22a455c858e84ab001c12a858114211cee3078690810f0374199869b06f20dec1708af112620c0c56f81e503b62eac361808712ea2c6439d4b5586c229f25a3c1b7157216322c0c52b05c2159c2c088450a4604fc3dc877d0fe215bc2b883770d3224a61a8834d04f20a8457c88e08b0315fc2b785710ace14ac17089290666160444f878d10021f2444e8af10a4604fc356869f11362d1c34c83510c5a18dc129889911c21bf447c85e704ae116c30781db039616ac44a4b478d2a2e7c32a845f11f11606199858101ba2d1c0528120968f0ccc2b785710a12021446a87a50fc22e9434c869f119e18dc470873115f124a62b785710ace14ac1708b4710021f2444e833515e2148c09f837711d22b045388351041a24a25a3c509168e206419a83771582084c4064b478ade15c45aa88d50f4a1f841bb832711d22d1c1af8af90d3e238431b88ce84ab001c50882e10ae215bc12a87f10efa1ee4428884515860ddc47488ff15b22b0453880dd133e238418181c116a509562b785710a120b845d7833304aa20043e4889d15e20ddc47486ad063a2b045388103041a238437186fd028e2e8a12ac5091696021446a837704aa23a2042c56f0ae22eac1bc8084975f15bc2b882e1175e20043e4889d17630cd41bb88e915b20c745608a710012002c05b80c104262384181867903ca166a5d7cb4b0ade15c42848b5511aa1e943f08377064e23a45a3836106be1a7c4678637174d2d561708377045e00ec01e8322845f0cd4498822e95770ccc34d837906f62d5446a869f0e62043c55d4bad83b60c0a5aacb4b08f22eaa4d4c60f0b791ab617083611351095634f88cf0c6e159c2848b4b010a1e943d3881b0fc215c42b788e104aa1f8419980dd169623843d282e10606076c5aa408581ba0ccc2b7857105c22eac04286ad06050956170827506be23f44cf852316a604fc12a4bab81ba0ccc1708af112620c0c0ed8b43007600e408e4ac58d360de41bd833515e22ea44988ac50b12161c3f281b70d3e1ba43ee84a911f12d2e05580a70b1d08be19a8b4b045d2ea619a8b3096032ae45804ba7947e2ae43738b00974b1a544744ba384ae0d425d0c3650d0209ec1a54ae78c6e2b9a5cfc37b06f223825cec5ff0f6d2e6e080832515d30b9c5744007800e2e565ca886a97331a6c1bc837b0d0619fc2c3847906ca116447d4b978a0a2dc25cac867107e2b0c1bb8ac1042621825c9c56b14212e2e23084b697031fdc00b801b00321d925b1c479147e2df437384591601001e0038b6317022ac45024b8196c6001c5c583271701281e2a08a0697032d8c0038b8117172e144234b8196c6001c1bb8b85159b1e444028b8082d72b7c23c8589147e05ac5664b41900a1e445a04b858a6228125b5c8970c5e226a5b1cb6310aa0c9c5b188550a12001c5c58b6a831f063c05f814696d70d8c54988210f5a28142a287310d861c0450981db05c20d341a58b8516d5061e502836305c20c04067873111422c7445d8a9310421eb4295854509d61afc1f386d7069a22445b580b9031e061c071804b023d2e2e5b1800710aa14241b18a05152615145c54b91832a062c08f4b8b90421eb41708a130e62076c361870117120d3c0c88b6a96df2814549852b0a8a0d8c4508b1d11760b8441087e90f5a284c398830103b61afc36180cf0dae1c0427583bd07ce22445c580e316de012c20b83b3076219e25c5c0b9069e2e2614f825696c72d8c003837717122e345c54b8f80321d325c6cac310a12e2e34d856f0ae22a4c3dc877d0fe22d5e1b18a050d0215141708a1306961a641428b5697130c9c5ba4b8780321eca5bac509140a14ac5ba8b81127724ec3d24b858112095a5c1c8010f1a142444e833517030b841b18a0515260d3434d85450ae22daa57ec54515f909de0e1827704ad2df647c8b7d11c12dfe06784e696fb15bc23c805f0a8a2b5c2c64b7b8dda06da5bcc029004e000408e4b7787ce) (ReplayFast.packedGroup 6 0x1c5ca41878a4603ec2754007810a001c42a88d7140a0cd4354853116de061a115c6b70d7d001e042885510421fa43d688d7066a08ac450800715a622ea2bbc587031a163a003c08511b2001c34f808511b208ac39c885511ae22845d48af105c2001c5b2852b0d0e215446983350b3a215441087ad119a25742bb867909a60eb41de85bd0f76179c31687470d7e1b0c38f875507a618144d647478952117432a457781ba20843f487ad0ce612f425f890d0aee12ac2548b3d118915de2c7818d036e1b9c3a385770906121c4d9c5c7118924360ed8b19162a12a4373890c92bb0c0c26d81d7168924362c7818d036d1ce604280070d3e1ce246dc4bd09a51ce642a88d711421ce45d48af1066a0b844698b8310421eb449885890b0e12a435786ed036e062c18e473997520cd441087e90f5a0b8406e830315761a7c4698ac51706267a115c08511b2001c34f822b010a235c42a833505c21cc618d821311890ffe1f3822e868f033c275422f89fe1392115c08511ae215419a88d3000e236441087e905c20d1c0cc822f163a0bfc18088bb03ae033c39883bd07ce2244255841b082a0ffc116822b0906196415386c10dbe0c7c399c0b7020d1cc627586870b790ffe1de83e712ba2242117c08511ae234c1a3819910aa2bc446c88210fd21eb41a2836107fe1cc411788af0ad20dcc5d3422f907a159c280822e8e63021446b8855066a234c41087e90f5a0b8439988bb03ca0c0c0678739115e15a446d889109562acc59382c107961cc447048db89fe279c3f5c59111891ce62a889b30e711cce04288d710aa0cd446988230f5e0b84466873b0c1e2924399889109562c9c1de87458bba16da399c3e709fe2ca4274852f83ae24321ffc361010a215419a82e10a560ffc41e8b851176079418180cf0a17140427343ff810a215419a8af1099220843f487ad05c20ffc45d81e50e8a0c0c297850b01a21afc33c8593161d0ffe0428b84868f021442a83350fd21eb41708347163a0c0445d80cf07fe274c44883e70e6620f428284e88e672bc419a86ad0b12161c0d98119165a0a8c375c29b04690ffe0428855066a0d1c58e8b8511750d1e0428855066a2bc446c88210fd21eb41708361068e1fac41e873313a622442828b0b11760f9c46d88af0a22131426184e9019e0c0c0ed837306ea1aac37583fe9617079418180cf17222c2c4574b918aa2139a46dc55116e11cce042836110aa2bc426488d910421eb42958733119a1cec34888bb0be2079459287390caa16a435f84ab0b261c7c1e84733810a1fac1a3836110aa0cd457884c910421eb41708b851176079418187450a5e1afc03486d70e66038c00584c50a2e120421a474591b61d1422d8af2970b14ac5b2cb5711b11fae1b08855066a2bc441087e90f5a1fac2c489d30b0e06cc4488b2d054e0a8c14d8b39046217c40eb81e511760f9c2de47eb86c2215419a8af111b2132441087ad05c214ac5b2852f0d7e1cc438f8b831176079418180cf0fd61a442f886550956293a3f5c4c910aa20843f487ad054e1fac470818b172216340258651149d1fae08784850fd613fc2734b838a562d5a5bac19501892d96295836115e2236426488210f5a1d1422d873911762d5e39d88cc8397072c12b4333866626725aac8010a822d2a5a3c3e709d12d0616185fb0cad2cbe2528414965b02ac55c4b218d86079458fc7550c012c06255862f0ca92b8625586588e630ccc356873111f12b360d988fa8d771aec2904085810a2b34428832715c12bbe30385b695c32b84354889c95c321445708b8511552b365618085159a1ee43be87f106ee1a6c4af857115262d5a566c0850d522b341bb8b851706224a566c085142215ac5708b4115992b86264837716e92b562de87bb0bd92b2e3dd85b8958b2c6426584a90b0d06260c4831c9577136c26b853f163125762558b26926316242c38189036e12a456a48db88be1d1239cc9b115e502160428a108d77069429343ff95722c7a150c1b70d821bb20b5c58d08ae162207dc179019203ea042c007010a23541bb86990d3e233c31788c0810b2cbc0b583370d5a24c42b785710ad6159c04282e1000e0d141ff87f10f72211c2a8822f0a4613fc09f88430d761a641a8834d04f20a84470808d0d2223e438485f10d3e1294162865b109d1aee3dc87f10ade15c41bc8695011a1c2434f884f0b3712ac2c0c6550cb20a0416243ff82d615ac042800715e20ddc34c83ff0d3e22a431788a487ff0cdc35689310ace0b841a28551045e148c09f8351069a0ffc05380a502420bf45ae43ff854215bc2b8856b099213fc1ff859b11c21bf412b8009001a072c39c43ff8b020ffc34f87dc87ff012c19b856f0ae22384365808d11f21ca438484a5058e106420d8235074e084c1ff459b807e00e457087c48b031a7c445444d86ee084c560422f8aa228ec27284e70a4614840bc80c902b60edc231809d011e1134475869082d715bc2b8808505c2001c0b587e5103a214c35083350c9e0ddc4748a710636023410986ba82d705ac295856f0ae215ac170822f0f9a2014423882f0a020cd4273837711d2033c56c831d06360c0c53880090016030410981e511c2166c33c422f8a56159c17083450a4614842c08335045e1fb428084e509ce118c06788db06061a440f286251011)) (q (ReplayFast.packedGroup 6 0x257c56c403589ee10a2019c6f303d500c624185c6805f0ac42f3402584d217ba008c0110f4d00562a0867e802703741948a28802300c40198011061e1e0a008c77b0f5e00540098011005e1d3403987970a221eac3cd832b05be1dd401a801500260094008803304260c6c1be876b0b7a17c4303867f0d02008c1b583690c5e195434b85cd08ae2f42288c015002600443a680730f2e2cec01a8af680e70d1403985110e861c2c37381e506560b7c18182ff02e20dbc033827f050e08dc5fc8af30b261e7c38d8ab3079a104c0db858f0b1a15ac2a6471b8e361acc02780dd07a114460088013002a1eac0f2832b05be1dd43b6802506060bfc3cf878f17f219cc2ca85930d4602e406b80b70f6a2f0c2888a3f0e9215ac34b84810a2d1e3e0b88011002600543d58775004a17c4143836f0e261b0c2fa87a30f0f1a7c345407383ca0cac16f83450eea00945ea830305fe0dac3c788f913461afc38286e10e3e1e7c03980dd01a205143c3867317f216ac2f983ab07a22acc54182c68f3f0dfc18e81970d351e3e2fe8af30b3f116c33f407383ca01cc2cf478b817205122cfc32b17aa009416f82ff06d61dd433f85fd0d7e1b5c181876d0b3e038c05b8bc316c5167e229859e80e70cac0f282df05fe0dac1818bd50eea1db4012867d17f22bcc2ca859308b61a8c05b8bc316f900be017878f00e51e1e16f876d004a19e45e985930d46040c495477f86d22b4a095c37f020a0c72039c02f0f5e04ac19582df0eea1db401286830cfe2a4c52b847906d217c403987970bfa3032095c035002a004c0088033004627fc3cb8a590cfd01ce01a80330ba216fa017c2270ef61ebc00a801300221eac017876300e61e8c34f879e80e7004400980150f560d14039812b0f69144601a803118090e362b5869b0a220dc409f8356825700d401880150026004451d84e90a5615443a4856b13a63052039c32b05be1dd401280dd133a0c0c14180730256150c29f80708257295c141847902561acc38582a9036a0dba154c58f024212ac028412b8eea1db40128b15147e07040e1837d150629c4154407381ba1dd4012899f09ae05d422d807186de1abc388402f80260d04095877b06560b7c0398031005e00cc038813302721dfc1c682cf072e0d54137892d0f0e093428185d68f0f004c112477f80261dec0178033048e082c18d837106aa0ac4112412b8ef600bc009803305b6028412383830449028634f896280e30d043bd832b05be01cc0388035005e005400980110066040418e831f06e2082c1ab8355048e068415582db02ba09bc05080230af2111c290852b0efe06bc095858f093e12ac3b3840508511dfe018802f09e604f23bdc787183e1dfc3bd87af002a004c00887b318321d94195878b06ee1dd43b68025122a1a644af89288f17004c008801518321d9419587af06ee0b9c018802f0f6a02141a0831d0202140409c477f802a004c00887ab0efe30843da477f8f5e004400980150f561ecc1988c190eca0ddc17380350066037418d878b0efe1e5c30c85bf0eba17445f7478b802a004c00887af06ee008c4a0879a8eff0c0c10587750eda00bc00a8013004a004401981c103ce07943bf82db049617543c5875d079a164426b84db0b4e2cc458a8ae498431ebc01a8031002a004c0088a110ad63082611c5490cfd307e3c380150026004460c8c1f0ec930866028748983f005400980110d5228143da852b14753076173831e98371abc388836c983300c4019830e855f0abc16e491586f6245260bc3371339305627f8766982718d42b7869698230d8c3404c0f8bc20d62606c8f918172384604c37d14e21a62603c2690bcd30162a884ea9807167c33f4c018b46135a268c4d10605167e33c859f09a52ffe18185a509b52ff62568bfb836a163a5fcc1e50b512fde0d581a506b11e3e2958a3b0a821e3a377cb150dde07a25fac5930b2a1a8a3cfc68b0c121e7a5f9c21304612fc633984d697df084c3a64bed879e0f1c4784beb8a821a0a5f4c4930a4d2f9e309861100f52f9607b830a97c705442934be18a82134a5efc0dd09ad2f76146835a97b7065438a4bd983fe16e25ebc67505fd23be0ef88ee97ab0da42ff868097a716541718678979f16443178bcf0b8d2f4601f8bd0979f18bc34b848317a600fc34c8bcf033216442f98ba50d621cac2d38483074e0fea5e9c62f0be626b25e8c8f9178d2f3e151896a979b19e418e831b0b2e040c08288e697970cf41844bc9834204325e3c483178b06644704bc3863a0a8c18f4bc181a20b941804bbf87c608ba5dec0190036010a5ddc57312e92c7619a8b1c96e702ac0528b72977318643444bb78c1223225dac4bd0a212dfe0f28b7e97670b1c1184b7f96fe0c0a5d8c1c703d52ebe22f8b1f8d862c7a5d5c53b0a7a201a5d4c41d076a0fb2176c10305d92e9e34b862f11792e9605580a90cb12e8e1bc8b958c6e1a624a9c62312a52d765ae81e510112e1611b823305320b1a5c1c0690e6d2dbe5858b4513462d962a285f90cfd2d162a38b3d86ce1a0a566c4ab13a62bf42c6854715992c3e4e48afd13452c2e1b28ad38bf61a02565c3650d012b1611a823304fa0b1a55dc7610c79279e08a823492530b9c18e8ad9098202dc05f892909a925762cc820f0b91243656585e68e730edc23183ec8c0b) (q (ReplayFast.packedGroup 6 0xc6a4bdc2df016202bc0568303019e0e644bd8132934314040498091011e0bb45c0881b122627cc16f89a106822dfc3f949a1816202bc056813b0e4304044fa831c85db204c176862d19021a643f9837106763102176c7211006023c048809305da207c4d0853108f614ac4fc85f1177a148427784e5191a27425dec2ed103e17c43408a571342151c2a285e1177a0dc463a4bbd8f62028c3b9869912be203c48f863b050623ea4fcc5e50bce30e4645869b14220dc44fc49a185da207c33f85f10be617f42ff8813102e268423c8bbd064a0e2c19d87f3193632543fd4c9b94ae1ec40518773168a23a417389a314e228fa5dec72110060bb440f80b1015e0244047806b01260e641b8869b0616244c2b3856b01e22ef423d8c9782b6148a390c2ed103e15044ff881700de01ac2648565015e1c845de89850fe619fc2f88813192b0d541ab8c390bca320631689d7101d30e609f8091011e024c2198c39190211ea5dec091011e024c1b886990d3618b42b3856b08f6148c1a98bbd0cfd1c86176881f0ff6245405880af0122023c4748a11070e15bc390832507311c861bb82e70a821ec405187730cfe2d145d08a710bfa23ea176c9130d221c8440180af0162326c1cc833b0fe60e7c34f8817192e1fbc3d880a300d61dcc1768c9503c6077418780fd01920d5c3fd88e9122a2e8c31a8b42992b17c464a42ed8be21c8440180af0162326c1cc8325073e1a7c40b833b192e1fbc2ce87b1014601b43b981d7040a16a40e886730cea0d5452b87fb11d20ddc5d18635063a0bb44704c9b922632442f8868d07160c240eb8c949933075c2d44c9792260cf418481d71362325648f880e98bb0cf45f24721991e244c62e8817192a132440785910c5e247c4b885c90cae195459283a7053209f411482c509560f443908708992b323c64685a6992716442d34c9192261a42647c913136132362c8880e94e729cc2694c8b8122023c04985670ad611ec64085229913117c22c858e990311246404c878b221722642c5f71345320e128824f039e0822640c08f00d6320400e826b02b53206048806d0e8205641364c7f8772102263ec6370cb131ee2f8890e98f30d1c1804c778a7a14ec47c4c7586aa0ddc3fd4c7386562e02638c62d145531be2a5868298db15241e484d298d716dc2de82410bb9273e4e7880a9807300c1e94c698c6e29ba633c1f9061d319640789db1045318e07e830e88fb11f4243865498c31124290499d8c6e23824bcc337133a03744bc4c5f8366162262ec69f0d19316e0ac835a98b31b5c0704a39816202b40488225065e0cac3f98a390fed315e2fe867e98ab1dcc05186bf0f62315410786aa98ab1ec405187730d7e268c35586fb05c609640e64c53844a091a5c1cb830959314629b867e989f0564293421f943a087a626c52b09a92eb61718bac98970df431b869c98930ce4025811c988f148c23d4c4581ee139a621c5ab0cea0c0a620c0b1015e0e6261fc61107be179424c83ba987b0b6c3354c3b84d617b261cc5310ad6144a61bc26906aa0aec2f34b9585362e5261ac67f0d0617e41b389a295c7130c571417782ee0572564c56b142a134c1e783cd176a1a6c23c858703220a9c47645178a2e143c0c88169159130ce27585b5061d26d62fe89b498632bf42c38589094205b447d4c2f8d3e0b6c3384c2d805a00ac2d64c2b8eea0ba43554be997d2148a614c7ef0032006c00b8762984f0b7c5124c218846264a5dec5f10bce204a008c0111779254e008895297cf00445f3491d8022247256ec01115b92cce0088b32955b00445564aab80222aaa04bc011012d2aa60088aa8812b004404a40438022010a04cc011013101160088044808f0044023496180222582524c011149125de00889768e3b004438e461f8022187a4cac01113292636008898c931f00444c748fd802223f2488c01112212466008891880f7004403d48eb802223aa60fc17b06b12a1e33c867f15260eac2a28541150d305623883ec96770fb42754ae588c6112a139c27305292b4e008809715ca1d2c59d8ad3181a30543b544df8302157c27184df085130563bb85e70c5a23a2606c28b04d92b4e569830895cb2b4c3bb8c1500460c241858011012a1d0459d869103022b941b88c2095cb00441ab835502ba0a2c47e4ad3802230343bb8c150046025c19e838b15ca1d2c60f83550d222b4c3634c1f80220d5c04a8741183e05ec0ae835511fa3096145830e984325043ae4c1f802202540c080fd0aa21d240ae856b06ae28443a54c1982fa0e7a60ac69f181b2cec3454c0582fe06f25f7c69f125927b619589ec94730cec51c4bc588fa2f1259dc76b15a70044307860900461d0447586170be22b4c3bb4af783020c2a569cad30e962b96474862f0eb92b4e569833b040a0c3c0c081790d1a0e2c1ab4ad38ea20c240eb891f0eb929661a881c98392086a477c3cf078e23ba51dc21116b21722478c1e303ba23c2514c1df05c60c0a3d1c04b0f45258e29e8682925715d434d4929979e008a017c21f057200ba3d7c39d073219a435047a78782164c2d547a387ee105a3cdc677133d1e5e290878f893617923c1c18b031a1a6a3bdc2e50cf11dd6175876d898219e23a1c58f08fa12b238dc3cd17e2266a2a6c5370d05144625e853709a9115e28084e880e7) (ReplayFast.packedGroup 6 0x84c40989130cda2fbc316881f0b92150433984d29227244c4f88816988f244c02f87ff000e0ffc40549f986ee2b024f8cc8f18c9261e0fc83088e83033c26d406f8e7a238202fcbbd10461d0440b8787103e204c4118741102e327c3f989130e82203c037805f0d2e18b44fc47f78d06162414382a98f0630c202fc05f12f6116400387b10146024404780930ace15c42b5857f08f61a0c2908287191618042f3874f0c5a29bc51f406f85521fdc4c383bd081602bc0568091011e024c0378415164e0fe43f7833d187211ec62385670a420edc4f883ea988f1ec405186970b1a272431d8783054130e62b585310b0d1d0625589131902207c4bd85f90bf6326c40942a98e822ef4154499d86560c023fdc0d106051d064bd87b101461dcc4118a930e82205c25585f90bf6304c4ce89a30ae228fc5ca8c7c8e83208c1788c9f010a1fec65082f11036208c04287fb0fe60cd44bd85f10cf6261c05980b1012601bc33689131026179c2f288df187209ac2258741188e148c34d84f9019a0b7c52b8c9d019e328e33e83009943261c048808f012618b434c8697142a244c1b8856708f6148451e8c8b06a9327e411897b0be2261c003880b016602c4048808f01261744336862d0d2e2854489856708f6148429183b70b7207cc3a0815911d21fea64aca3d0a41323e04880931046192c2f38c8b0bc9261e4c38c41800e202c2db8bbd9026289e003880b0be2183c64a4987800e202c64788170ba2206c3f9832f191e205c4e780071016203c2e887f31226289c3fb85bd03ae261c109823310462ef433a831b06e20cf46204bbd9026001c40585c90b9618b420885e70bca322c2c38bbd0e76207a4c3c0071016273c2de81d70fde012c4c34a27991e001c4058817139e244c16f8a27100616f429784ea944f001c4058817101e17443f9821305be0c7c18d8195144e207c2a08c9d903e25ec1b882f10f6202bc051877310460df45498683050e1ebc5b1810f0685289e34f8a26939f001c4e74c9592f6207a647cc8f0be2325440f88130bf617e42558c95103e208c64dc64f122602440478093133a159c2b5847b0a42322c32585e6933b304c3d880a30ee627242c6869711f21e0c4ce4c9592263202648c01f02b5323e489897b103e320640980070e76202a5edc503086125ee4bd80151005268619489d892f7206c4bd880f012602440478c8f17021fbc411868106d2268451cc56f12e925ee6408341000e202c6408bdb03e628e40eb80930122023c647897b17012f6e0498091011e323c5c0880f1902001c40587b1016202b40518c91019e0d0412882470ba2174c10588170ffe12ac16f832b0caa0c0418f831b06c62f6a648cc81068202bc05685010279323e003880b15423202623c091011e024c2b3856b1226311a646c33b061132063f980a30ee6206c4078213065e32342e585cd0d0219fc33a8c750a8a151c18f831b11f206546408822991b0cbc10987b101461dcc411867f14ae1a042a2854718ea23e464086970d320df45e34c818f62028c31d863911c131d6141827f046131560e88204800f001c411496792ce10a2605c921079a075c26d80cf06212ef62958541100603dc2754b7f84d6179a59dc0f7061d29662f989e494a300841f849a785be0c7a374c105023d0bb62ca81c10b510826067830a800f203c0498091011e0bb45c082090fe627942f880070553324440f4007800e024c048808f05da2e0410487f313ca079449a845d0b221ba43f787b101461dcc5498bd5179e2f4c33c89a300d20b943518737074e1e9c2e38639161a12b40d985710b19001e0498091011e0bb45c082090fe627940f2881b126a117437487ef066e164451d80070cee0eac17f8303050e03640688c548413206c10480930122023c1768b8105c229442c8867905521ba43f783370d5a24543d880a306ee2844474831d158215ac53889a711c20eac37186fd0b56063c13b835094a3206c10482a90dd21fbc0498091011e0bb45c083370d5a245417082270f62028c1bb8a1111d20c74560856b14e2238436586e30df2063c52c42a98ade2842104c7fb041215bc4ba880e8413206c0498091011e0bb45c086e90fde082440f8bd51526028c3b989a10bfa23e415449d18c761a641518c8685530cdc3d880a30551268654983370f62028c3b9867f0a8a23e4154c2df0256302a104c2270126024404782ed1702206c37487ef066e167405880af12260b7c095820913420e7c34f88170552033c06e80d11006323c4f989d10cae29440f38ab984fe0bfa4e8c0930122023c1768b8105be206c37487ef066e04ac3d880a30ee629c447084eb166a2742154c0930122023c1768b8105be206c37487ef066e04ac3d880a30ee60c0c18081e7191e27cc52886570cb629c455c86cb02da05d435b82a894a31ec40518a8314a127ce25186350ca92686489838b0d1908260498091011e2e0416f8913016202bc056806d00d601bc1cc83710636082c12381d704121dbc18189d9003a00841ad80cf100605745c884ff16751ba60498091011e0bb45c089a105be200c087881b0f62028c3b9832b14ae27cc1a087f303ca0c0c06f80d708a619e459a86db0dd2041c0db8bc312ca23824f9c81b0126024404782ed17020cac05880af015a0b7c4bd81d703ca1fcc123820b13ea))))) (q (q (q (ReplayFast.packedGroup 6 0x19ba678cce517d20d4c01085210872111c1f685d5077a027c11181d519df075c676ca410b5622ca5decbbd10d533ae2d588ba977b21545de88ba99c333844634a41948222ca674c22303a9339667285b319d22fa41f383e906a6054403d829505aa1772674c57919ca16cc04f80210a42148c21c835307d607542e9822299cb2fa41a98ce50872054403d85d903de339e16a829499cb30ec671ccdf0a4133865d388cc99bf159c1b88bcc99bb0c24187833f01f92f3634d88cc8e1b0b7c4824535979a19e41be853487870604295801700360f0c66e874b05ce28143b2830b06761d34386837719651c3600b801b120a1d721e1ccb300ea05ec1ad826f00ee0d5c1b8852b003619fc34c869b0be218b42b385e5089601d40b0801b002e00dc39f8719068a0544291852b11fa154c1ab818110261ed41b8869b0ade15c466e8699002a1a0c143875d0c76238438688f906da0f0c16f88ff11ce0c6a66ec32506560c2c3b24cdb8bfa0a1c47d4cd984c6335c03d815112ae09a429485670af60d5c4e38cb299af098c134826b00ee110466b8cd50bca184423988eb0a4e055c0ac8cb300360244409892992521d4266bc44104c615e466b8903191d335e220826304d6255c2bc849902b2323c04c846f0775335603d8cd388822aa2668c37306ea2382667c1ff199b0cec1884cb3803232ca665c5f30b5123be49088ff09b623bc2694cc98c421a2a663cbe9147a149a662c3d7085611841dd4c9f993e01ea177c2ef0cf1330e0fd831099831ad40264cbf8a02311265ec0f708ad2ce6549877f167132ee27f8b1899730b3c1234cb78892179265ac01b0ed532ce00b801b0eed32c637986be995f11245c54cad8672012c1194cab851e0b72654c1f90619329e1008308994b101427e4ca182f60d5a64fc0f30615327633486630529326e25e8aec991f148c29081511917110403d4c7783e20c225d5cba318ee2eac640c6350ae61a5a5d5c37b16162eac51f8c3498ef2e8c585869b12be15d451f88e118ee30d2133c267003131fe003869098fb0d6c0d1815c98e717cc3834c6584be0d524a9c6430c8a005a003c00712a52f9e0038be6923b001c48e4add800e2b72556c00715592aae0038aaa9553001c5544019800e006200bc007002d006e003801a9493001c5244977800e25da38ec0070e39187e003861e932b001c4ca498d800e26324c7c007131d23f600388fc9223001c4884919800e246202ac00700a9015e003805680f7001c03d48eb800e23aa623c2871835310625f84c111cd30fe0f3891f050e0bfa615c0070aa6153c03d4b87800e006c5c34c0d800e29243144bef8cea0c7a5e4c0f3178f0cf41854bc5800e23ac2f34b8f800e006c5c745e9835617a2250c3f9094210625dec1e50b552e2e2f685e5056a09b25b8c0070032005c00d874a96670acc1364b19800e0f9c5b885b70b761f6c239829300f5124624883b908952c16010844504dd2b260a58522954f285429684bd0c5e2b22478c1a111e129de0d589e2944f05c447c49f182a20d6a401c5d51005278e0d185228f17084c10b81e88327145428781930f15273e1058c869397069c066499989122e2a191c37705ce0c8a4bdcbcf10c925a62f88a4692631a6c34b850f054e12044cc491385ce215a486c87303ca2102479c0750ac923c6065815a8023001c00b801081ff042407f813c91df12fc0ef88f2904709941aa481f903614a4290817b08d6159240dc48908c212e240bc9970a5214840bd846f0ac9204e00380190036005c3d5480f885a10bc23483f09017014c128480380a6093a3ffc2b900bf001c02f47f3940e19fa1fec67307f919261138604810b0bc40424647800e05e403d45618c8e027c324455d8aba01dc2b047ef95be24c23d8c67518551e6e01588f08e4300ac4774437886e30fa150c0a7054116fe3cc8b048917126c553439381562f120e5c03f178d02ce13d81ca8163124463f40af83a23032051c0cb1791024e216848b086102460038019002e006c3ae408f81d60332035c00712d1017e00c8b32800f206c02f87ff000e202c03587f30ba6023c4018bbd1025023e0498091011e205c5c0832b00d61fcc059881f014614ac64040ad8ace2842051c0071016017c3ff85d3012602440478817170202c405680a303ae09442dd8341077a28dc3f740a381260244047881717020b7c02f87ff016202bc05183030fde033c1a0872114ed02ce003880b00be1ffc2e980930122023c40b8b81016202bc056897b0a8217c405982df0b7e1fbc1a08251049e075c1058303019e0e4c53b45bf8126024404788171702001c40580dd13b2136c0eb83bd0b7d02ce0498091011e205c639406b901e1ec4035881e8147024c048808f102e2e04036c79b13b101ae4bd85f11026200c0498091011e205c5c08335044e017c3ff8007101602cc05780ad00da01ac2dc85b704060ef400e80ff014603743f78503085e13ec09a481380be1ffc003897310151ec640787b1016602c44e789e28f63203c1138817000e202c04880930c96204c513890c8ee70f9c27540a381260244047881717021ec4051877309ae136c33b853f0a862c6418148179226203e003880b00be1ffc2e788171396203c411862f0d2e204c5138c8e9227001c40580b30162311c4018c41077a203c5de8bd90fe6) (ReplayFast.packedGroup 6 0x6942bc8cb50d12197409a4b91998e2e446b3c1a51a290fbe6ab899507dd355e6ab8d658ace2a8c4664d63865e21326aec37710f9355e68585d51a16205c46488cd083a108c27e81011aae2f961928ab517ca2b0a6abcae910ed35561bb88769a8b148424589969a171ce41f6846f0a4133a62a88990996b005c0ad49e394c60e7a245c5211a8e027451e41358cd20af2047c48b13c614ac1b8808f076e04d42d983db196a23f44c68ce9071e0a541a985290ace3572674c98f196b023c09a83e1091632d41db89e308de33a267ac2b3055a0a52674c3710aca05446748528953b14a40bd8564826b122c0478cb513c614ac09a8a9d0aa2325265ac3b70bda341c46f83530a5206ac6ab4a9d9a1e04d404783b5076e122c6a285610706006c2bc849c826b023c1db848b13c604d46158cdf011e04d41ec89e318560edc010801f09160ef46a285db05ae30ac1c18cb50a520d4c54e4cef8656217a66fc2630bd904d64c78134953b33bc14a4135826a205a517c49d003504d604781ab19be341c46f86430035023e24589e308de14ac1b88c21026a138c2a88c2b153a34bc3508d550b660f9c53b830f1a160e1416a829506a6097c67a8225145e0e8c1238c050252023c0204a2f864a35742b38863145e13f2685c48b13c611bc04f8d0b012e056406684f9137535564f1813508de2a74697848b0aa230ac2958a771929282645d88d314122362697c5d10baa0fb254ec135153a34bc1f385dc9a8b06ac6a24d2f8bb22a764f181351856138c2458371153a16cc18782d9052a098c4648d1d9586218c386c8bd0e1a2132398c86b05be1cc267ac0b109ea14a254ec9e3026a30ac2718c21091611bc1de8ba907060e1416c8d2f19ea098c54e8d1c9a5f30ac1878c5d05160d6c28d8425814613f209ac9e31842122c4c889930b66109420e85d30b9e04d253bcd0704c6179c2f684470c9504d64c8846f077a29dc09a8d071ac634bc22385ed06a614a2697cd0709fa069c00841358a560dc409a898d07220e0c1c2838b1a5e040409d84fd1132159c2bc84db0b1204446144d2f91922b0c697413586e22324561852b0aca1a8403a818102fe34bc1c1810105ba04d41a183a29a5f22642698677063929de2378d51061215941c5868a8917278c6978d0714ee0084671848b0356006a53bcd2f1a0e355453b4d638a32179424d864a984313746104a779a5e29dc68389e31ac60f9c26e8cff070e069c204c40909f9358e4c98c21083a0e1c0d384fc9ac321ec50288669abf0cbc4824ce3803e11246714d5d8d3622444e988d29a5f337c6974d4d9aa21592697c9e31a9a34ba6a8c181061d34be53b89e31a5e13742a983e719fe10246a84cff813a33fa697ca770b66278c4c98c21083a174c69785571aa134be2378d2f03021592697c371061e340c6974d5b83aa025a6acc86f1142021442d4d578936006a6aac1ab070d2a761308a9d0031354e3a889ff004529de53b89e31aa606ac28c8d41070d354e53b89e308de2ea46a9842309fa069c6a54d5388de0fcc39c855309ba353a53bccdf13c629dc2378ba90aa613746a8cd4f09fa28f40d38cfe9a9f13f447885289a33006c00c8d189a9b007c1db8ce29a8b02740d18a3d0a5134160fd829494ef278c4cb8991003e29dc66f852899c729dc2944c959196342433f4c718cfe232a53bc17b0346056a4f1c37119c632546a68c710b66341c4f183e114ee341469b80991a9134166838909191e026413185e7052a197c32549e3992a31c46838d4d19c60dc44f181ab1a6e34141ed8d3a9a0b278c0d58c951a0e338c1b88d2b0bca126c00d8d4893c732546388d071a9a338c1b88c61121214844f180990eee34ac2e780911282008a638cd0514ee35346388d451a6e325467183711a9e0f6469d4d4f8e72149c1a985ec98e3353464a8ce318c2242464782630bce31c43bb4d059a9a32546718371132e341462785211a9e179424d801b1a75353e15d88df012d353653b8c951a97341c1c34d49802e34ea54fca9f002d350e6958d4307d5351e29085230e72345467d4d459a0e3252688c8b711ae235468888c08f9f265c3e785269a8701e45c54d418576179269fccc71a7b05643b54d3b929a1dda69cc69b0eed34de00b8493189d34d645e862f118d34ce46586831a63150444c4d2f90fe0b9c3984d2d89761272695c463076e0faa694c8750c5e21e2693c87b11ae02144334b7996f21de2681cd0310c53496302887e992b338c1b88c95198e05646928ce90a4132d62bc8cb49a4b28f41db8098992b29dc1c38cdf1929348e48688569a430cac4354c95813e325268fc33f0615347610382949a37005c01147cf8036005c3e783f09a33005c3b54d1783ae091a68ac0c91a01344e06580a31a0204f2688cbcf119d343e210846907e53396234866e99c7339453b80191a0e338a685c5b31a1534360fa829499c7339451e8ce29a170adc13281d49a131f7c4654d0785760acc2f3473190aa235c43583350e622152682c1ab03461492681c08510ed34060bc815a99cb02746728cff813e0e1a67ec60510f933ee21184e693070b844c14cf98c0a21da67bc67f19e3150444a4ce98ace2f32672c09f19ca2fa41a98cf10b6617446744cf5916629042d5886319e707944264cf186e233c42b3849318762f321c4c38b0712)) (q (ReplayFast.packedGroup 6 0x8e414a4da99b5600842ed820707ae36a26d5c5b307be36a62bc807b0036096c64e42b590460edc6d3852702a21aec04783551b520aac15a4da9804209bc00d8ce505120d52672c48d093619ba15ac25b056a339403d4da78d7613e43e9801a989f275442448239046031c047868f189d369616f873f0e3200dc4ba89d10f3e368651f8a93134534fe66a89e11965313e69f8823018e023c6274d9b9b36363269fc0c71046323c131808f06a9208e063808f1a7e36840a088229b4715e400c4da198ca367e290852308c6054403d4d3f9a7e031a627c567189e366e28f8356989f313c6cd85e49b3b097c0ea4cf39192218c4598cf313d908e611c82bc833f067c44d435d84d60d720d4c1a9061d366e31686970eed366627785209b2f15044ff48238d7615e441180189b2b274447d4c639796318a6c9cd351b2325442904d8f987602646c6c5e50fa6192a6c5c2e710ed362604b8099012a0fba6c3c62f13ad35f669a88e89adb2bac43e4d4d810a34266be8864984318bc2e64b63813a3452204c9d31111067e2a088d0826b150446140c7826a16cc0cf8c21081215444c9841d0ba6173c06347ff94022302063c5510a560ef40638d251a863564302884110ea18bc26986c58ce62752063c5570aa214ac1de830f0612033c19e80fd018e13f42bc857b0a32005c3e987ff10ed10260cf81350b660ef420485cf0ba2264c27186c510f60c3c30246c58a5630ac13a84c90a120b6418786051a4a1e143e087f910da210443e887510ae0cd433f8a9308f20a540d28cf904c2295c482874b06fa02d43628b628813102446088d7119e2806317898991d221ea204c19f184204d40478a01132617742a98c2b0d420b543eb839b068206f4557809d131210225c8c62d1ad92806610846f0a5616cc20e83e70ba6353467e8a010ace2e42500c4fd020206945618d091b0a210450088749b0b28144358d7d963621823ffc4db1142225c58d889a833f1a4409a819f0ffe174446488cd1af722f443b8d2910991ffe0cf87fe9ab70cac4314d4390f2021443240cb8196010a49ac87d0a8221ba3ffc8cd0a4b34d4612426794121a5a0cfc1350b66067c2e8826707d213e43ff8d430bce35a4292852309f2350c2f384ef12691b163d185350d8a1b2a6a1c64512a600640488b71196b32cc5c78d290f651ffe09a826707d2067c2e885b30ffe35146ad47ff8136088c35d85e31ab605540ea80948a4b09b4556825d1969099e09a819f0b9e34ac6a185e50bda190c35d8266833f04d4047819f0bba14941f48d850d421f5c3ff852309de139c0be807b155e0b541a0839a8fff34542858a628faf1ebc122839e8f2f03d4273419f833e13e62238796833f023c09a85b30ba61a841f2819f0fae13e43ff80170fa6147c0668d6b00f635ec073817d06861eba6b5c25d1a8f0b3414a47ff8ffe1d743bb874b0f661d34694c2e7065e35aa3ebcd7d0269067e04e809b1a8e192c3eb839f033e148a5c8cd250c0a34a45c84d7d87ca361420e84230b66148c27e80cb00861ffe13387fe8f1f111c3c74cc7834a21fc46988d910d6331c6be80b90601149669583eb1a8617942f687d300ee0074292809d0c95361604e8d471ab715ec29147ff8bce1ffc6ad864a9b070d2c6c0c191028d35fe32c82810ca92e261a78b89069935f658586810d060d3c1a5845f06ea1abc5b4492f925e1e026bdc0ed061d09b603a814f012e09b26bcc39b073e0d045314d778b56169c2fb8d75996207a2674c4d702e6134a09ac13519d21a426b9c0c7008533862b38ce09a5f34d434b452582b6099c24d85248fa7179415a85ec84e323a44394135826a0ef413885670fa6122c504c9290c5e284443c4929942221d23e9c69709150fbe00b83ee891722ec3f58a0887df204c0488019125232ca138c135091609c42eb881707c6108c1f7852b09c630ac69787d31ae3234446188d91aba25026b7c1ef03a935b643e88e911b1351e04d864b1a890fbe290844709ce351c1f78d558136192a697c1fb061d1f4e68487d313fe21ca684c879140a2192638c25d0bcd122e09a8d0909161a262958c7089171a246b2848a984b355434c4a7983f60c224c8c2cf07351f3e1858241061d1a2668483bd1482325446585a719e109c62ec8135826a023c1de827108de30844c88c2b175234bc16c86890f9e29e432e839f1312067c27e4a798d122cdc04a89e90516179a3e7c99118560b6409a808f0f9e19741cf839b067a30123e7c9911856138c61285e684e304d41de87cf0d7611044cb87391a5e108c138865f0bc61a2427380f901e201ec686809484e304d43e786bb0e72108c2208d2f132e0ef4273868901f203c413847cf826a1f3c69785d500ee01e42318d0b0a4e29e400e8b8a998f21fc46c886b188b0d8c1a747cf826a311431686450c8632cc3e789511a8d311609a85db0846331c1f185e7126b139c48984471ad224d412e8017196602445b8874d0f6618146228ab5089935ae1bb89049ad3099c2f34d5784c217b26a2c14b02aa09c6138807a998f265c2f24b918c0a1a5c43f46898c0a1a2249ac07b04da03bc04b49138a42359c293468990e6348c49a887487df148c6a38647019209c659b8094834b0b7c48941359aae33a46a283ef08462e441f88079132e149c03b8a79003a09c42ea808f0442) (q (ReplayFast.packedGroup 6 0x30dc2f483571a6e0dc469c4d3f9a7a069c69f8c8f1b1e026404a8097185611041e185648f5f056c03787af0f1e36342248d4f06e2341c0d580191a91353e3c78d9a9a7f34f40d38d8f0f561104223826b1a7e07523d7c08f00de056c2de8d3d034e363c3d78441088e09ac69fc1f70bce323c03d864b1a0e307a0d3c15918c624242948a771a0e1104223807b034e005a3d7c08f1a7a026404b8d8f0eba008c32584410c5e179c34c82630f760dc4647807b048205fc3d74d3d8892301e1dd85e5093236325c3cc3b04d6075422385e70572192a0adc8cd00de301c5c3808f0b7a01bc69a8a2b02b534ee61584ea82b707fc0fc8c63040234ec291852102a2056a69dcc63047214742ee835504de025c68ec40307752e1e0378d3514562e1a64ac5230a42054421e807a970f2e1c0378c950f8607cc1aa835704de0aac6d44c95970e023c0fe85bc98c705641ab4c078ace34ba5c3c06f170e2ea669a8a2a970f199c3e14a9d84420af400d4401880202623e1c08f0b7901be04785d100de146c51687c3196615ec28d8a2d1966055c54e85bd040207e429185290882112403d8357034e1dda54ec51b145a32cc0ab8a9d06e21cc254ec5bd0fef1eec1ac47c38fee01bc2e8808f0f8616f410081f90af6159c516851b0036005c69d83711a7a34fa517c33d193d1f0e3e185e70c5a25423fbc06f145a146c2e8808f0fee23cc0ab8a9d0b7a08040fc85230a5230ac220844906ae15943d981a7834e28ba54ec51b145a23cc2de81570f760d6a479c017170d1fde03785cf0ba2023c3fb85bd03ae08040fc8a2d0a36323c47988c310a6223c4098157042614a46568441089220ec03d8095021628be0c080cc8fef1fdc0374a2d8c8a301a479cc8f0a56146c2ce867f0d060a1c61b88f31377055c1c2835691e730ac295864f0036005c1e1873f006e11e452b856519aa114431686010d321d3c1be8a3e8fef174404785bd0f76179c316869906e2199e3dd83548a37111c32185e480df01bc46642738a5630ac341858904ea36c2037c06f0b9e023c139856715be1f643ce88cb11120aa427784e484e7173c037856704e5110e1b4868285531a6c34b82a70a5630ac341858904ea0aa2139c69b0d2e0a9c56f87d90f3a232c44488990a821fdc00a421f8c7628fa037c06f011e09cc479851b0cce148c29084eb0886087a479c01d02b203c411c8201061d199e28d85230a4213ac2de820103f2191c21e875c8a3730ac26ec2010b79110e2e7806f011e09cc65e85d11112213441a8213121e32b2163ca3f0e060b1a10fc5bd040207e4323843d0f6501be2e785d10c9e09cc46688c9117a01bc48485210a46054410f8c6280df232c2ce852b0d0619fc23c828700de0dc434c88990d3618ec2b888110fb2222442688e1065e084c18d873d0cee31b4300406f856a16741ab835502b20544631856503f21144137829710221f643008a5700dd0fce0ed81cd85c6083c0e642739192174404782728597110c00d42b580f223ca139c5bd0f760d541b88d1c84730d5c1ad82b304dd087e10081f902b701ec21e876a818f006c0ab8528811f13740638997056a11bc28d815b0aae0fcc2118ba91a9e13740638997056a11bc1f8851b02b614a447e8d0f1752023c66f8157043e17642b0849d00360b2c11c421f89ba031c4cb82b508de0fc428d815b0a52055c47e8d0f1752023c345865d0ccd056e26e80c70a36205a063c2b50b66087c0638021076e0f6c4dd88fd003e155c28d852902b6027404d898f0bba363416a82729377087c06383b709ba146c15a846f1539199e5178354884334d4466421f8cce16cc26e851b056a11bc0478c9511fa155c4118db3083a10846d58561145a26ec2e983db084616cc6da821f1b3936ce69583eb0976337c1da85610a5212740ab801a992b0ad4237808f192a01ec69ec15106ad28b6516849c992b0ad426e846f11e5199e2d984dd0a360ad423785cf1a560fac1da852902f6055c03d8c95131a199c32e8a2f1939325626e82b508de173c695851b15393196109884489bb0ad42a8852b011e137469e85d707b2031c6d98c9489bb0ad4615855309ba146c237808f1b6e2ea463283b707b214a46a785db02ae0b5c6bc83550cce1974517c25b145d319628d82b509ba30ac04780c706ae05646328db49b6f0ad461584dd0a36023c2d983e1018e28b429481591b6a097c6b24db5808e010c27e4db3985636ae1318daa840f098c34782071ac934f615a808f07c2031c69e83549b5728b42f64d6585b20a5269ec3e11856097c1318d3d06ad146e15a8dab0a36023c1ab8d649b63062c6184daf94ae16fa6d5cdab056a14643e98da69b570ad428d808f06ae031a6d3c5790af6006a6a3c35505560e6a411cd3300f50ad641183b70a42208c15a83b71b4e359211dc2cf073208ec15e46bb84420af22efc85b03ca211215ac69110460edc29386bb056a05446a385790036023c6d5807b07ae177c1678da89b57096c1aa4da98d4235e26a3c5b307be01ec6d48d3384b6351a15ac823076e369c35d8527056a05440478d3306aa36ac6d783d707ba176c2b3819d130a06bc46585410b1136be03d825b1b5315e400d4d339b5619a432e808f077a36a42bc801b047201ec1ee819d1a66290445988630b56169c17e88cb1b5b19f426d423984b6) (ReplayFast.packedGroup 6 0x2eb4352830283b7232c01781da839b150454988ff0d861afc38086ab04b20732200c6970b8e257434c8483033203520edc84d10c60cd44598a4117f217fc45e879d0fb22044679870d06d627541bf81a78c722c320cbc403008d00be0ed819707fa1e3c307802f0b7a10040d38d248f1f076c466444d81e213aa0edc19707fa11343c7860f0b7a076c0d3887b080218120edc3fd032e1e3c30785bd034e0ff40cb878f0c1e16f40ed8d3d089a10040eb860f0f762b0c0d285e70bda18b422386910c9614ac47e8551052e09d40fb8d431ab2025c30280b50f0a1f043fc887510ae210453089ed0606084c4828171063e06546098348931b231c57a86548f2723a443c478f83b61134292474d8662209a226c197005e001c2ab815103b6183c4d28d2e868f21344ea88bc83b7065c1fe861903b60d1c2de840184021e3a1a3c8c9032e186401785d11af5076e0cb8619005e17441fe8cf90c3216f4200898c832f0d1c46c819710fe0ff40ed8aa111ae21ac690874c83b7065c1a3887f05ce113446b88d911a623143f487ad1042142442a88cd065e24141ba837303b61e4c31889dd947e2dba499c54b0a92268a3c9c8c504260cbc43f82e7063e2754530859711a621fc3f487ad10422dbc3518103107a0cf43c941db91a621fc46c8855065e2c2c46282e7120a0dcc3d6882110d636141b18c11124609542fc81db1266331a46ec52902f62f9a1a3c34711821134467862f032e26223c9c3fd15d62822314c50511b90d1e1a38197089a0ff4314840b0ba627743c94aeb8b620c22504c5bd141208040fc8447171528262de8d8d0402110464f49dd8a4a2bac4748a09090e1a5431682e7174227742f88be70c2619fc0b08baf173618bc31b884b112e0cbc2a4879f0b7d2e6e4278a359abe22fa4eec2e71a7a16f42f385e5040207e412980af08820d4404b807b027e03b40668b9b06151e4e43a8879108216bc31789d50cea1e4a314c347032e11341fe85dd03fe149459485bd0be22f9c5d789dd1ada07fc59485bd0c2217c433f852b11d228242b38629199d277643e801510dd0d1e0cb844d068e102c2e98d43034a2b0c6a687938f821fe443a88410c5e27541098c690f3e1a5c2cb85cd090627723a6cc1118f6248a1a3c44d0e9a065c1a381a506ee1a645b0879306c630442f88a34868f065c0d2834694070b1432c4347889a065c42b832b10ea21e431786970ace17743a683fd140621bc1a385bd1652184461587af14d3191c275434783ae07f41818c2b068d280e0cb8875089a21e4317869906e221f450185f10029280e22685dd07fa31ac2de823f0d420e6a3a6c197089a149230ec32b10b111360cb83fd0ba21874303844d10fe21543a685bd040207e45c58441089201ec3bb814f01da033408088d7118a0b9c3e3c213065e0c7a3a6c8d910fe174430383fd10d60b841b185bd11ae2154435833514d1113630e86070ba2065c1fe87c70b7a08040fc8b8b0882112403d844d10a221ec3d9814f01da033408088c105ce084c0848839065a0c7a226c3fd0f8e187430385bd0402065c0fc85cf0ba2075c5c58449088201ec5d4844d0e9a0b9c1bb814f01da03340808109156a0c72226c32f1716110403d844903ae2ea4226875d15d2053c0768a02889b2e2c220807b0892075c2268ba8975f03e469d4ba990da21d4420874b0b5e053c0768213019a0424119804b10511f1e0cb861d0c0e1f1c46a886710f60b841b1837714692e1e0b98bae946b0d2c34c890f84a628d23e3c1970c3a181c2e883fd0f8d1fde1b182e106951bae10886ea8f8f1f1c3fb88748f8f1f1c47447f7834a2b0c49787c10ff2210442b8213120a0c7c1be87f70f8f18b43e347f78d2e17244ae85cd0396165c35380b70e63243c181461d919a065c2e8861c8c53191c291461d9af623222d7c32f10810ff62d7808e832f00bc2d8862917ce065c0a88d511539065e017862917ce184c30e859d032e174c0a885f1153a14ac2a986a107fa1cc41b887f7183e0aac16e43fd8cfe1ea43f288c310a621a4468889f0c5e084c4ea865507fa17320cbc1510be2065c46a8a0d191e149c2f0844706b22fdc1c188f2832f05442f88197153b149c2f0835a832f17740b0852b02fe154c0ce86a10fae0dc41c28383153a20843d687e9118a2364448886b1a42234c659868511fe26ac16f831b13a611dc1b481970432085c1a44a9d8cfe230c4478b0111a129de46686899a6a1a62314c02f0c3a23345d4828d0c52119c2398d92851b0a341aa461d805e17c4303861d12ee05443448357047217a41c18da28d13054434485228fef0e6c1cf81bb06851ebe61585228a3f223c037c541110100be047802f00de16f40ad898d0802147c3c7c8fd0e75147e53b8dab0e7510062e8865d0f76179a037c02f011e16f403781a783fa1002037c02f011e16f40d385dd00de07dc200c8fd0d2101be2de815b0f76158462d876b0f76316c200806f070a0e0c00d41a7931e00ba0adc691040223f2037c203051e1eec3fb8157153900be047806f02b61ebc28f802f1a7a1ddc0d3878f1a9e341c0d58cb28a3f147c3c78d4f1a0e06ac47947af987609ac5c38441088e179c0fb807b0c960544683835c8a3f34f40d387b2805f056c037808f0f5e16f40ff820103f200bc69e8d3f0ace1e3c6c685190a3e)))) (q (q (ReplayFast.packedGroup 6 0x30ac0788db504c207d459b81d50c8a088a386c70d0c5a275a108c1a711aa00bc45b88c110a22274515887b042225d45ce85910d4a20643f087a519a61a6a108c1a7118200bc45b885111aa22742c88b9d145621ec35288190fc21e942b7857104222a164708b4511f128ae5158a2706ae0d54220820702ae09a428d801a9457146c23ac383070a23ca140c643096610145424207987605643d941db944e28ac40c87e10f4a18b431d88e111f2058403d8565166e24243d941a7805e176c0ed8281034e081c2f886090c1a1c7445c8c2b0c52217c6088b5d10e5081e01781a70502076c2ed84750c0a21cc4d2802f034e11d40ed82810c0a21cc04785db0ace1c34316869906e2081c69ccc2b191d11d60d3802f03b60a0404785db08ea34e434d8371144e34ee50888729a73159c27f822f09d230ac07882d9198e36d467dc2611a19331e2248d1c834f0a044ca802f0bb6076c14081a70c1a1c7461586290c0a331c5ae8874998f00bc2ed86290c0a30ac2f8859116ba215c5fc884096bb054454e462998562ebc07c8cfa834f069c01785db03b60a0423a86290d360dc451389288c5300bc32785db03b60a0423a81a7011e18a44298b5d0c0a21044d2c69b06e226925aec7f10f721df420589c90b3e27444ba8ba904ea28265d7807a8c5300bc32785db03b60a0423a81a70c51269623a8a268c53102c2c8893f18ae084434d8371144e357456f8b9d0b3e25d44e48ba8854b238c61541a7805e176c0ed828108ea159c27f81a70c1a30ac3d7864709cd069e01785db03b60a0423a81a7109613fc2b8856f11861e643ea880d011e269443a8605168a18a43ed84e5106601ec295833904ea19fc2fe85bf100e0a9434c49a5811e1c3431686430c8a1a64048837102ae0d5a23ac60b088212d41f1854f08e9069e0ed82810ace069c3068c2b0f5e191c2c889df09d5069e047802f0bb6076c14081a710a613fc2b8856f0fe21ee43be859f13a223843658729134a21045a288f90fb609d403d49a58b22102c386862d190e1a642e382590f6f0c5433c41a7811e164401785db03b60a043278cc7134a164462b893f0d321edc3028cfd16ba215c5ce8a930ae2069a3dbc6990c5a08442c88c57127e159c680852b185609d45048b4b0f6d28263148567107613fc19c8a088f6f257c205859f0d0615c44708a3f0f6e23e2663ccc70e1934062918c61089a13ac6a28d008e1b08bc61582631a7217aa140c02f0bb60a0438688b1131e230c44b87990faa2034205864f026a272400a86970d3611e42fe85ff054e2ea2386c98f0e192e3e00b8b8e9a7314741ad4d378b12161c3c18a3f0e6a12b41e784590b4d1c36140802f0bb6102c327870d0f2a20243e88895117233c44e480150d061a5c4ba8587050e18ec22c8ba88e1b0a0401785db0816193c386877d0f721fc442288531392167c00a89d112ea17fc5d4470d85022b7c140802f0bb6102c327870d0f92227c3c6859f13922e741088975175133e64ba88070d35334e5a288068e1b0a0434b862d03b61c3403b8cd28e1b00bc2ed840b05021a5c31c869b03b61c341b88a271ab91c362c88c57127e1c325f9c807167b152c59e470d8b3e1c345754a2786ae0d540a88c6a8503263c513802f0bb6102c3278281101a1f543cc884b112e230c09a80150ade15c434185fd0bfe2fcc5fe832f16b32d6434c829b054608c25fec1dd0b4a136c269817112012fce3ea880d147e1edc2df4281944e00bc2ed840b0c9e0a043be87b90fe22114429856f0ae215042cf801513a217fc4708a3f16aa23e439a8bfc8503289c01785db065e0a025aac56f0ae2150451f8b7d0d061ede39a816d080312b42c742818816193c5aa881d113e10043db81e305022fca5aacb55173a167c108859118ae24fc205856f0ae2238451f88f90e6a151c2568cf38d0605b42c744018422164462b893f0ade15c43c784010d95331e31689d48423084431d8c8698f7117c2d34c6f81520294109823498d7098c03d459f8bfa167c6494c57807e00f42e5470d8b221a945ce893f03ca2c342d588f913461afc1e387270e1a2c543bd86aa96bb1fd419a8b5c944f00bc2ed88b11092263c5134b5f91fa323a513c8b9112a1f44404879516be19cc62a8cf10ade15c400a868309a61354470828708ba289a62ac63b14dd2d7e44a87d110121e54205864f19e215bc2b880150d060a1c4ea863b011a1b2c47087550e521804386845d16bd2c361b58c6e88031ca438641db805e176c32781db116621342008b0d132a232c45e86970c7625d43ce87d91022102c5ce89c917522ece2a28c56975301a447c873711c212b43c1858c93bf0ef44ef808e961b22cc520898f16192e6e1458c54961b2264465879d0fb2204417886a515d700542a089c91732311c3414401917a00bc4598a410bb6263c465884d08020cbc2b3884d134a213427f8a098426172c19083f5020213f24d2c69513a91006197889913a22e743ce87d91022193c200895f0ae21e3c04681dd041e1c245d9478f8ae20352200cb9d08011c36006820f07f6172a352c3cf0bfa169a200c8990f3a1f6440886950801096624183b107f5076e0178a410c9e076c33d88110fb21e744598863109a2fe40f285f10b561dc422e8899078e1a7c12c827511fa1a4a12cc3350c061d3c3aa86c301be) (ReplayFast.packedGroup 6 0x15c454242818ace20443ec879d117a167c4e8828118561ebc4848521192a05440ab876b00f610e400c82d1043a27a44318bd50f9d27a60f884eb01ee015c4f842818a3609d440887d90f3a22f414088628f9f15bc2b88da08a3707ec64640d5808a00bc459802f008a069c2ea851b1196290444c80d51482226435282f1153e15bc2b88b45002a045c40887d9117a17fc6ca451b808a00bc52081a70baa232c44c851b01ab150406a451b91321a941a282f10a82005408b881111121a0c1e689e91b5907060fd8cdc81ab1a0c444889910c624841e682fd09b501162b381a70baa00bc02285f10c1a1c7406a851b19ee22e206ac0450e3a18342f880d50ace00bc0d385d5044e070428dcc2b0f5e14840bc873909d507060b081c1078619fc6088934838330b40e08a9f0d0219fc1b2856f0ae215042a288970f9220046ca404581aa159c017804518e2146c3e78c2b14d21eba3e7c0d5005e146c43988b90f9e217c6788a048f9f146c06a804518e2159c01787cf0a4629a6290844100f6052c0a781550ea11f3e0d3802f06761f3c638875103e20c440c08b5c8a37011404780d50ace069c2ea82270c9e254c28d87a90fca230c447889f10fa164449083c3050a070417886ef85c2077c3148679162a117c3a786028383227c44788c30b2224841e18285079a21f440e87e50f52193c284856f0ae207045688ce91611070633b84c10dde07040e18c870d2a18ec1a8834b0d82059c5b4495398561ebc290844114d1146e06a804518e2159c28d89530a5624d456489cb02aa06142b78b450a82151444b87c910021e3442d89d1147e2cbe5ea89a292a71a0c33f828712a5146e02280d50ace069c5c8851b1593148c290814f1915146e2ea82f1153e31c42b3856f0ae2146c4e581550a46068c0cd89848a3731c45a286830cfe0a1c2fe8b2f16ba2b240aac51b02aa006264bcce90d852a7e436886f126a21d45238a9f0d052e460d380d5008a31c42b38b910f9f1f3c220807b0302325c6a847cf8a5203243e74c9784820c2a638c021195d2e4606a852b0d06069c2ea82f10cfe2a7c1b385fd050e15bc2b88b2f03e235445aec1f119b92cbe3ae80370e7e1c646ca4a9f8bfa21b443787850ff20f3426d89e982e2311a0aac6451ad1011604780d50ace00bc0d385d50c9e09d416b80450f2a202445c8873168a05544f4885f140a30442a28b1e93d332f402b81fb03de35ac19d8c5282ab00bc43988b919e22d74502885e808b01d413a808f01aa069c2ea8155008a230c44785910ade15c44f589e910d22a7c3d580b510fa0b8440e87e50f523574474832b06362b6431d86ad0b8a239c47083c1165e23e254fcb370c5a357434c49e983f62a7c4f487aa93d711241dd89eb15512a7e5c88b36808b159c06a8155011e069c02287538a461d4c06484ea8ea7318416b807503de1d4a022c56701aa055413a81a70a5601144a9c6830cfe17f42b785710f8228141b388610fea1e043de8d948f831e1442b87c10ff2091443a404583f627a416b80450892338c3f18d790a51055606a8567034e0ad46308075192e1d4c291815512a631c454f4c9785ae07ba5aec2b518c2069c16b81fb008a148c0aa8a9f04ba0a52022c1fb03de01123a9c095192d07be0f78261052918a63d487e51186223c44f88690b220f3449084d303be130425f86ab162a29cc3a986b309b6180c06e8628943f11243df4045808201144f8c33b048d03562b3802f034e175406a85f10c1a34e438683c311711c362f8867f0a56323a1e1c8c3111e291c44f40d58ace00bc0d380c701aa0f0c3868d38878700bc06a81a70ace031c3868c8f13e209ac1348751078605642b284410a5127c64f88c5b0aca1d444e7c44118751c361318d6518b607bc3a840d58ace031c0d380d51a72098c3868d6518b607bc3ae470d8ace34e4131870d0ace34e4108826304ea031c62d8765006e1c6439f87ab050315bc2b8859f048b2a4c6ca40d5834e175406a8887112e230c09a83cd0d06134c26d80cf08a6075c17e830f10c103560d385d50ace0a0412280d5191d272e2a087b481ab164462b893f0ace031c4e7826b04d20f0c2b284410a5205643b287b50ece1cfc3d5856f0ae224844e88bd503be03521e1c18102a214a422389cb0f5602541e149cb98c6272c00b49cf93e2273c2b24245834e17542b38281018e091464740c78892146c51680c6848b069c2ea85670502287c32f823f048a2d745dbc07719a92d7603d81810621287e2c881a70baa159c140833b033a287c1358b5d088225fc3b38041008a345c4904b5d95ee01ea50fc9a506aa11041b88a1f0bd528ae4d289cf888217b24d2c9f100f50a0615a82d7042231841408887112e230c09a8861079a134c34184db05fa114a140c2630b220a02386cb371ade18b44e7428185020672314c04d08b2106a140c29518b6075c0f789210ecd084616b82631a09069e0d38211176e069c46481a7042217c4428802f116e23042ed860d0e3a0a0431489e510cd0a0646a85f1002a2272108c98f034e23240d3870d1a4e00bc2ed81a70e1a084414089a4937b1a3c65b87b28503023c2b3860510f6331c140847518c61a3c3d9470d834e00bc04788b7118221442ed82110e1a21ec5158a108e6f01a447c873711c212b44de4a2b8ace13fc663822f09d2)) (q (ReplayFast.packedGroup 6 0x15e465940c7931e00bc01288bb118a164446c80c710fe0bbc31489df05ae21ac6088a050be22334295875312a50b5e0178025117623142c8862913be0bbc06382d70cbf0cec53c8c2a8c53009417780c710fe00bc45d88c50b2218142f189df05af13ac07c88cd0e3a0b5a2f1c02f004a18142ed88d9117623142c8852b0aa630ac16c89df0cfe23342f889eb0bc633ec3bb45e381e2133e27f84e885df0094063887f11b200bc45d88c50b2222842a08a050d060bbc4354353866220f2177c2a90baa0cec2f142a991422d1445d88c50b221a943d6882106ca268c392867f0fd2176c42a840b17fa33ac1e381cd0503083c4ae896d090a0fea0e6cb1505de1a8a063c025055200940e688a1185623343068263018e133a0e6c52b004a0d4c1a288d9005e231446b8d2111761644352886b0fd21eb44108bd5050222442ea8855177a07941e38a3b03990d4e012802f11760d4c15488c50b22154c61589df119a0a9438e8263099f133c1ad4353804a0aa401288a111b20ad41a945e3981622421a9c025005e22ec46688c50b221a9417885e30baa224452385ff06a62faa2f1c02f004a231445d8855173a14ac46685910d4a0bc43418353868a1eb44108c1b02c21c74063816100f611944e7835284bf097c0fa8c9c899f14740ac8d570eed0f0e2a0868486a725fc3bb42d78a4211042918c61011e340432f85e309d611343238d0d0eed0aa6466890918c21ddc0d1c26b0d1e0d6c0d181510e3a0552139c2b306ad081e2678678834f0cec0fd8246804b263c012414b91d221ba022c5ab08ba180a012c025008a069c2ea802f116622f401788cb14821a5c34d89750c7620443ec879d11120b5c06ac5ff0b520a0c3404025804a035443d80451421035601280d5008a1a5c34d862d06e2318c34789bd0f66183438e844918562f8a012c045005e052c69d802f029622e402281a70baa221406a869b06e21a5c31687d110121e54154868f18c600943a8414b8296011410380d5034e09cc494869b06e21a5c316859113be0d4c6ae89750b22315c49f8adf0d36167c168885717aa0dfc3e04353997e13ac07c89130e3a11046808aaf130909ce56f86970d360a9c1a987d50f3209cc46143538d2e1a6c1538591127e315c6ae8adf04e5052e06a80450296230c2c889df054a1a6c1b8868f18c61eaa152c44913d605442a985268297052c10380d5008a00bc0d385d50d360dc415283530d2e18b434d8371054a1a3c63183c30eba00962248c61004a369a1e1c69b06e2318c34b82a50d1e0a9c2c8893f0b3e0f0c272850117aa1a3c275832b01f6149c2248da485af0b5c58743c398ae2b7c3b2827308922f8c4f54353811e1ce45f1871c840f01140d385d5111e081c2ea886d110e1ff43e28789087225d434d8b4519a615145cc4207834e1754447888701aa0114327820710b2167c5ea8a930f121ff43e289750d2e18ec5d44207842230ac103860b0882023c6cc84e4840f30ac51389a500f60d4c5d78a9d011d0356022802f034e1754113864f040e18a406a8d3b0c52164438687a90fca223c44f83c310fa21a449082850ddd1c3638689750e7a1f24400878d10de216c17083630b3e281421c869b173e201c37e817302d20c140ef8b888e7b16444ba83cd124200ac2cf899b16e6315c34d85ff0e7a2fcc42b470d8f121f143fe886d110221642cf8439161a33e2314c80d0f32221c4588897118621845ea8b0d0d2e1a6c153862913461d6431e848508fe282a314c9b50ce631b206ac0d511721a5c34d862d06e21a3c631875108921efc2f285ef04d2369c38640d58baa089c327859101aa1ea43f2881d111e227c1e18869079a24840f381df0c52117c301874f0eaa2c5464b40d58b221754327893f13a2315c4ba8adf01aa06742cf8591079a24844cd82850e7a2baa06ac0d511011cf658681df13462c5433c851f85ee135a16bc37f147d081e022802f034e1754327814b040e1f9440e88c31172223c44f83c310fa16444ba8921050a1a6c5cf873d1626180a103c14b008a00bc0d385d505ae081c40687d50f32221c44b887508721a5c34d82a706f604d4618868285af0bc42ea879510121f44442889516262baa103c14b05e201142c889750b3e24fc62b869b15be081c43782d18872334a103c59f15d5052e0d38211008a1a5c34d862d06e22edc51340d58a3e34da022c0451192011446a8567034e0354168886705ae21ec1038c2b0f5e3184290844100f6052c0a787b302aa17c46084207918209d443d88190fc21e946b08545040d0b5e2b38d390c1a0b5c06381da85a303542b381a70baa00bc1688c2b18c21484685844114110b4602281a70ace0354168887b11aa00bc45b88c104ea2ecc40c87e10f4a081a3b5c219190d0b461088d3881ab011406a887b113a23540d385d5111a00bc45b88c110321f843d285910d4a291c2ff820685030f34477421f89b6134c06f890081ab011444e81a70baa223401788b7118225a40d385d5008a223401788b7113a235446085910d4a291c2ff80d48423183410842078ade15c45a28cd31346087c34c41db84c6316c0f787b281ab159c063856f0ae2076c22082070a51011601780451166011446580d5008a00bc0d38a4113be1754140887705a210e62ff8aca85a320443ec879d117a21dc2cf89d10ade) (q (ReplayFast.packedGroup 6 0x9d406e899f1452136c5a98b15079e1ad44d18051036a0482036c06d0e790ac640a87a10fba219441b889b10f20cdc06e82e10cf2081c18084bf0982077c0f383610d561c8435f853f09b5052e40d84b9091e1792036c24511fa09d42a8852b0b22023c01a848b005e00942eb85d9198e0b54158862f00da1a5c4b5862f174a25c42c88c57127e120c392875503be052c10c878e8eab25c4241862f174a25ac2c88c57127e102c48f85ab0bea0e9c1fd87270e5629fc1e888ff0d4e085434c81990d611c96474885680db0b540f78263033a1b4414a87630eca075c19b806c8563219444d88ff05611b461318c5a856320543ee8865106e226c19b80dd133e19dc10384db03ae1c8414a86ad04c621e201ac6d1006a23220e9c2b103a608920edc8fd05aa34f40ed4035805e00942ec85d7048a0d040298503006a00bc01285d70da223042ec8245011e1a4466388cf0c5e23f416a81db13111b4601780250bb2175c122848b0da2218445e85030682014c39280358c2a23ac2ab81bb027a04ec07a817912ae00d2392c053011e331c34883410a56154447e889705aa07bc3ae8109027204ec06780c9037213544ab86730cee02446b581d70656081a368c02f004a17641a085d700a61c9436885f114d91b46392802f004a17642eb824500a6140c348862f0b22089c295855511fa09d45d28c5712d61b4424f84b90cb2161c23b829914e900d625c85270a46265c01a473d8d220912392c02f004a17642eb82450916231c28187250b220d04029873d0c2a23ac0dd813d02f2277c2e383f50852255c25c473d811e1a442c8855511fa0b5464385c704160fd412384290ede206c25c848f0bd51c96281863b0c7218b443287dd0f4220542c8834100a6102c39286910be223ac0b081bb027a033c07a889b0b52079c5a68c930ae20f3c5d447258fba2054205852b0aa223f444d8617166e023c3928cc70212008a392c1390276033c0d784db0b12163c1e7857111d91c3628284e48da3164431789df12cd12b647586908917091401780250bb212b4245869106760c242f88a411931197e19d848b0d22197c18444ad848a00bc01285d909160cec18481f1095a0c2a32fc5f1193112b6348861511d6185c25680ed1226112456944ad82a21b444d2448b867629e447e42f383f601ea122c245005e009445d88d311b223142c885d90bae12b443585f30f5a2084205848b12b6079c34082f3150d12b646988bb11b223142c8833b1996075c18442f7802a2282122c02f048a00942ec82f710be22e445a88b10c5e1f444048795044e1dfc5498697182615c4634808d165a1c2450142f7805e091445c8025116a22c431786a10bb21a5c34c857106e20bdc138835714c61f5a17bcc1305e218bc3e888090f2a317444a8cf1002a1a0c6348a6111d217e4623817116a2238216bca6306ad0916012802f1a22175c2ec82d7095a091417b8753179e17cc4308697182619fc5498bd50c6e15146d742f788161c942c8862f179e20ec434856f0ae20cdc6438971103a1f94113869905460c6436586b70e5201441fd8259023a0e9c33c82f70b550b5e01780250bb2175c35084ad048a0b5c3a98341179e17cc430865f0af215ec34d809106e2264216bc40b05ae1f9440e88c310d21644317856f0ae20b7c64382190d961ca44b886ef84b219e216bcbcf10c215bc2b889ff0a8a151c5ea8c690b7d091643288bf11a2091445f859111a21f743d088150b3e277c5ea8a931a5e1a6c4ba8807198e0dc416b8878848b1f743d088150ade15c42cf8bd5048912b619d84ad0dde1c3439e875393b6230a39ec4ff13fe14ac27384e501f20f8c39bca7900f51c3637789db02691bbe20588150f421f7446888bf0b221bbc41b859f139203544e889750e6d1bbe45f85910fba1e8440a82f10b3e277c5758cbd113512b620586ef095a1c34392c8c30be615bc2b889ff0afe15142a3865b0caa1a0414e827f0b7d1c3619d82f10816089c2c8862f179e1ea43f2881d107615bc2b889df164a25c44b5870d113e13fc53c8c2b09c91c362c88a6104322d0c36580630e5235dc1e383fa895b20543d087dd11a222fc41b85910ade15c42cf80d513a228fc39a89a3095a151c5fd46ef80a6317409a85910a06159c20586ef13be25c440f89c48ddf22fc4e888bf0b2223443ee87a1102a043c2cf89df197a031c06a8b548cbf230c45f867f18222e9c34d852b10ea31841b882d68bc7087465c444d8ede091a16bc68f18c63622154c32b1355075613581d4826b22fc45888c3112e04d44ff42a582fa0c2a063c89b179e227a012c98f018e159c0178025117623142c888d70f5a208446c82a90baa22444ef844d11420a9443f89c905ae21ac1708bd50cf22c3c37086fb10d614242bc857b19660a5c69082e106c6248c18081df04ee02f45c48d810fed0b5e45d85910cbe233427580f90e3a0b5a152c8bb118a164446c8891089a228445d85910af215ec6598383119a0a94631868f0eed11362a083cd12421a0c26d81d7019e0bf4666886a85df02f407142d789d611342bd80f905dd0aa601288d9005e22ec46285910bb60b5c43f82a90bc618a2154c87f1142150415486828c53277c11742d7818e00bc01288bb118a16444ef88cd0bd20b5c0a881590e3a0bbe4f581550eed0b5e2f483570706) (ReplayFast.packedGroup 6 0x11542c3442b8bb201542154bbd8c1a34e2594c20116512ede2558d7f15c216446438b250b8e0a644d183f9147d2ebe07c830e975b36041a749c3893e270a4a4c33f129128c60dc8a3097532b0443c460d84c618342f347d78fae218a165c09f013a0b2c2904ba785be217a5cfc8fd0aae23ac6d54b6996d220ea5ccc8d90f661a625c8c87310ea21fc43c8bcf10f92dc61318be70bd9119e233807a96d320cc41b8bcf10612d5646985f3117525ee430886b10d225ec42f4b518f3a1f6440888fa90131e543e8880911f52d36112824e84e709cc1ad4b43897e136c034872307a511a6217842d08d212e24fdc9fb06352cde17586aa818f031c44b461b8c3629520eac1f903a92c8e03a820112312c7603d815104712c4e184830b040203cc03d49a58c222692047c5bd011e16e2582c6b31346013c0f0823695d7073c1124ae58bf22c8a565c543159306d42c44ac78d360dc434740c7818e2282494c92911892abe56388ba91db23b446c4767802e006c00c8766953f11b425c4a9d85aa07f44054a8787ca01ea542c0df0a86135253acad114d223e457c8a6d81be1352534c5f703ce247a527cb0b18691086327842094172b7c5cc44758bee11d2043c487010d28266168a4e858f02a41634a038706351a4f9c1a11a250fbe00d83ee93e30bc432442158b3208520d3c2d5034d0fce2cc83f284db054413649eb85c231124f4c4731819277e19a8bac939f1544272419b813e2c120bbc19b02ed27161db8ae4937b23e44d188e1042a1a8a405c341101526ae3a383d29323183c2dc42158c6608542e4497f8c6223824b4c0b91711240630785b7120216e24b3c4670c4d19c610085b8896f19c454784b692a7261c0ff891784a2093416782249213075c188490383f2245a480cd2b11df1f4c05785ec91db1ecc34b40c7818e225246ec30b01fb03240bc80fc900f2ba442a47d781ba20d23e7c8fd05261a2a3e5c60510e91f0604288608f7f0adc11247b391a218bc46c478f916a18bc45d4789813a3552138c27111751dde00c8d1a8edf0f344484317802e0c5a3b6c37710dd0c9e19388668ecb07f414a42b181be0ac23b1c45b18f51d7642f859110c11d5615a85228e7b112463088dd18e11c4e0fe8b288da3111c3e546b982e2135232fc33b061518a622089028c2f0b541cc43a190de3194560436197020d8c5b843178032006c3a842458b960c5c33c41db86820e82036c363163900d603a8bae805f04240214025806a233401a802f117623142c880250fd2208412285d706c221ac0ed85f111d605842ab806d0c522282036c59100d915de3198c870532195a0edc2450ee2076a23ac5f508ea268a0edc361005e00d446b8245004a17640ed869088eb28a41818b150b4a135a0edc8d3118a23f413a82d503de11d443f852b1a42076a245c6330ca215dc47041db90d6228447f88bb0fd21eb44108b3103b617d424581df0b4a087a245c86b05c2228445d8591040d11d613186d111ea1dda1b0c035005e22ec4628591048a009432f85d88563035c390423b8bea087a036c1db05ca1db201ac02f006a01b4459417d86be09f4509406d806a00bc0128245116222d4317806d0c2e1a5c2b38b5f04e101b601780250bb2175c1228035116a22c4317869111fa185c16a81ef011e331c3a886d104e100d603688c900da230401288cf006a122c4338245005e175c0be88eb0aae0ac444e862f04750ac60b085f10b2220643f082b110f62b6c26081db8b22076a158c15112ae149c23a8c0e83b7247c39085a682fb1cf4036808f11820094467862f048a00bc2ec81db131101b615888bd09160ac443080351066009445f802f0bb2175c205824500da0d842f889f30d72225c0be823b8d2e159c29184ff0eb905f612282b1004a01b401785d90bae102c245803506c2218441988bf0be227cc35c889711d618b427f84e701f605f42918be90a4e159c2bd85e10d3602441b8823a8d73185c19b88bf0f321f5440680dd14521d5443a8c8f0ace0b7c625812b182e27641418b42856300bc01285d90bae102c245803500da17c411382b110c6231c3b184c90e26019441a8c9312e20cdc0da80d9074e04841e880510d721c8a3b1c5910e261d8c2a188988ebb03ec27342b1805e00942ec85d708160914245806d0be2089c47581610eba0ac4389c62f127e247c6498ba50caa1d1c4b881e7094601a41d3872b07f50ac6012802f0bae17641138245091600d403685f111d605843ae859108160d844ef8c93045e17c441b85a903ce0cdc3ee87a1102a23ac0b0867b11360ac41e78721068a1b0c5e0871306dd1d762c8886516c21fd43c085a90cae2c944b5827d05da35d21b0c2270a56154447e861714821d8c1b0886080db00d4245802f004a175c047806d14821d9445e840b10c6231c3ae84eb01f6148c2b38ba68ebb25ac62b893f106a226419b875d01ba28a469a8ba5174e1a24609857f0ae20a8c6bf8b428ecb0094036802f148200d424582450bae102c2958551117a1d8e3b188628ebb24fc62b89710eba20d23b1c8c7127e315c4b8883511321d7619b80dd133e28a45a98ba70e4e0962036c0350916091401780250bae102c2ec822700da21841b086908eab0cdc170891517461ab46098c1713b20a0c5a4436190660cdc3cc87d5101a14ac2a888fd112e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204c19d869b153e0dc455b81bd073a261435040418036006400b8011154232cc569833b0082017c2b58749004a250c1f740738022010c3b38017003600645698813154231745588750802323cc5c0832b0036005c00c8cb3170205dc00880730e961d240508d1919661a64659869706e2009400d8019002e159c31483550c96098c16d8d3918061ed2050cd1919660b7c538801b002e00640bb80730e961d24095873f00821c6401b805f01420dc4136877705b6263c0488025102618e41258a93147e075c17f836913461144513426d950e32ca050c62d063a040c18d812b0036006400b873f0e3200dc34d895f0ace02444a085350eee31045de87b480e70b7c095801b0032005c39f803711d22ba41bb86ad158229c44af88e10dc61bf4048818f042e011e1a88a4d04f2095a008c0190036005c00887ab170232cc00c8017003630a41a080730142008c1b081770e92011c1bb8d190e960d545cf826d06ad0d862b8837f150e1a72039ccb314ae0dc4023ccb305be0c6c18e801b0032005c39f80370d32257c56c80c10122170433c4011985232cc5c080190036005c023873f006e004403983710d321a6c4af85670ae213f416f831b15b2140404885c10eea1ed2039ccb31702006c00c80170e7e00dc16f879f13c21d2c1b08a6f11d20ddc18080b900e5278661483410036006400b804100be0d544f0826f05aa0a2c1234a6f8036006400b874b06c229324f0c0190036005c5c081770e9232cc1aa8a2708a21104131801b0032005c5378d390ace278466c4a6f85be1e7c549873f0e3200dc3da89cb002a1a0c2f883690bca2df43168a6e973f2e7c25641779966006c00c801700820044284856b129615f41b88a110e9630cc614834106ae05dc0ae81790265321623c82a10b1130ce16f879f129615ac34b82a70032006c00b80470e7e1c6401b8011162e0bb43da84fd09fe02443b38bbb13b62bfc51f87771346265440984438a62110a601c01b0032005c020805f049e092c192833b0682075c5c08c2905be27625e2c0190036005c2738db509ca02442b383e9196628443a58d190d2e1a6c4ed862d06e21ddc306864706ad2d7603a826317892a6634f8a988c5332cc1b8835504c62d7403d84410c5236425aec37100ee289a575c09106aa006c00b862d0c5e1ddc68c8aeb19ae289a575c35702ba05dc03b8179130a112c1878b9b0c0e1792558c0170032006c3da89cb079a1a0c26984db019e114c0eb82fd199a2e0254fc0170032006c39f8719006e1ed44e5869b14ae0df44e480150d0611e466d4a878c5e024252ac8a10a82236206dc0db09a9256607c8c32838311bc1878d5109c6157a070c0cf01ee135445040bb897a153433f84d3050e05c422e89a30d5e01a436c87230eae256405d80e105ea070433c40bb801602ec6014959897a134c22e83cd0c01254e46c856b1159245e2b588a691cb2ac446c42f785ee23622f1c87910e625c443a44af8ad6229224bc86d13a621e2227c5f519090f5e4628213134d0bce1fb83f911c90bb62998ac8859f247c32b82ed04fa08a46ba41fb940e22b4296889e83832fd43004197953a2a1a093c07b000e2952021c503008504261a0805315d6093a021c0430682014c09c870d01d206e4084812703f613f42018db4824f04240218ca4821304240218053068204e407b80cf024e2af424b848d0ba617540128429077a031c26b84bd115e22b445288a3179e22a2093c0430e1a06e40298341027203a40fd819700a60d04021870d037207ec6618127038107ee0f885e30031070608480530682010c09c80e901ee1ed43d585410382174c2ea8d528383254c4074127804215f40128917198a0bca084c1090086014c1a0813901d203dc6618b5d08062b4a084c0530682010c09c80e901ee330c5ae8ad30212070403d410987ae10b421485d5095e2a7c235869080870d04029812712b2174c0128c5d0212330c5ae804308060c2c184812303f608fc03d839907ae0b3c227842895371a2c239855e859f042c0848959004a049c661815d0682014c54d82cf056e091c0d381f100f6010c1eb843f1a392a6e0088387080a0d6c131826b00f6010c1eb8a9a99870d040798cb9837629aa227cd0f07761184244844e996f03dc32f4b4d82460c2a4acc10b1a3e049c1a0805301ee03cc09189591ae62d34201842c92b300840f8898712b20064202880e969b35cc1eb807b05aa2d32093c341024e0c2a657c43f07752d365a6806b813e026c167824f00d60e6264eccc300f51fee19b82e50ff532661f387da992f12f44574c958e42135a647c5510ad621c263dcc7b1195322e09284fc98f7233445985510d2217c463d822f077a29042d34c7b8aa231c634885f11a6a2632636c0df02da0c020c4c18b0311318e49088888edf22843b788ba981b303444e477780361dda630c1471711308e2fc8c2283b706e40ed4c5b913e226c4ff8894949f0ef426d4933961624cc527476b8c661daa575caeb101531161958864986b051c1a74c31851609ba615c3cd09ad303e1e488fa981b22341e688b6923324640fe807a8f87183c3e18990825f0e7c097839a980b30141cf4c0b8be2324a5fec8b912de230a3a6c32b0e992fce0968428951307f4124470d86822a220c3c70d030d2fa60fc85bc97c706cc5964bc188b6) (ReplayFast.packedGroup 6 0x2845ba4a8f8af615e4008464d8cd62a3c3264b75916617fc5a84b6d909a0cbc4644b698bfe204451588bc83432da40d0801c96d3032c0d0801e9667268c22781e70b592c0e34d80a1147e06445ba403192ea18e40184aeb879a19cc2d5899b03ca079c0ef8b150d66268c22f845909b6106c06e804c95ab077c2d54ad386560b7c3cf49378c7224da558c2df065629f61b58a7d0d052a7e4cc866c953721ec19583310b5e215c021882889a3168c2684a97920a19d44ea45c38cea170c18f4a8783be27845e94a6f895626b432d847d053a28fa526c54b01b528ae2cf8d94944f15c43c1858893df15c462f40bb817614424f4c2e501ae0c0a4f0c6730cee081a23acbe708e926f65b680ea859f12ac468415d98ae26f2043cb31010d03c603382ce812b03c404a414d829a02520a9c1530129039e073809481d703ac04a40e981d202520acc159012903260648094816b02d404a401f803e057200ec01d02b9043600e810c9397214c656888e934b211c29b884492a7101428184fc923716cc214462b8c0e183c01a862a8ecf1d9c457462b92a618aa3b3c8a9114a2c04441473d84d20af2323c56b108d17a62b5882e855b0e8c156839c829f0dc41ce40358be2181c5f385e90c1e26944e580250c26184439e89dd029e0f9c01a414f8cfe14ac48d85670a46191c0a7830f03f2025239ec9a50c1e181c2f4861317ce17c433f852b12b21d9c48d85670e7a255c29149dd87b6331a48dc67f04ce29522dac9a517ce183c2958a55006a03e42da891b09cd272e30786070bd235c24d2c60f0c0e17a42f889a51ae2272c43f88750c5e195434b857f0cfd272e608886b10c21ef43c087f51373276c2b78ba30e3126964688879182221924abc14f01291f3e4c380ed061517a65f381510c261f3c2f0852917ce054413985e912ae00423e7c9a5145500de0c08a490aa203c4145803688e71a3434581810f9e0a4c475847313d2157a265c6730cfe132c2d3469d86fa29c434e42ad855a32aa4d0c32b05be25e61b48a970d01253607a855309cd073e0e7822092870224045863c856f0adc11142c18582303c593490396d220f2479c847097a21123b6c76d114123b604e809b0c99033606680949027325c45047c786ae09cc15347c391de0c323dac30f06b603240bc80368c37173c30d473f88e61cfa17dc2fb09ad070630789a90f8607023d5c58917c6161a3bbca9b0d191d9e01089028383070434840ed81da02523a8c39d07460ab416e40e5823e048405b80e4860f190c322801084db037419b85f7060e135c4bc867704d90c1e06e8337145216943fd830702ea2fb23a5c5e7092a17b2167ca690bee0b3a3a4c88b111e22145e788868e7f0d5c146817b00f503be07780948e6f0b7c4d047198ae22772315c8ed11850a9615281bc8c5309ac1ad46258c760de434c45cb8b2e2c0a23ac5b90b6e08041f4807a87e70a4c10243ef8ad622421b0c8bb0ad6228a190cc2d0f290c5e1c2835485672ccc15982a7870a004211fc07700ea03cc667862a812f08fc1d14095812a025a04cc33b156e1cda04bc099012e0042144c67f11b109e638388ae84db05d423a4253913a14dc455424b93fa20fa122c69711ad08e614482dc83b300ec01e89a681431a5c153869a8123174c4b9407389ca139c2388646806f31f41aa4023957a11a200dc68b0d1a24b4003862502f635440fc823880230044048401986060bfc0b8828700e1005e5e084d28023346400c801b002e00dc3d58cb30022250454c87768023346400c801b002e00dc3d580110e9632cc54c80230c9618bc3148a1508f5004600880170036006465a40378142006400d801700e61ed44798011171e32cc38c803703b21a6c19782131abe0c8402f86750f6209141d38be083b323cc6598011171e092c4ba86970c76006c00c80170e7e00dc1bf88e104260cbc4ed80a10e521b7403987b50e32094c2e5877504da19dc5a984bf063e0fec083804b195a08d40ec82c684db00445c780190036005c3da82130b961c6401b86790f620e9c4e584d284a71ed438c80370ce619d42cc8597063e1aac05b89cb09a9092e05080190036005c03987b511e600445c78cb30e3200dc34a895d065e084c02f89d50cea165c18f86ab016e26e2050c0a1196600445c7801b0032005c39f803704260df41bf81770d950286659801b0032005c39f80370d321a6c4af863b0ae21b2a039c8f300222e3c659801b0032005c39f8719006e0cbc109817700e619d416f82eb05d227545c0863b18ba30a405086ab0d960dfc08283208143006c00b801900e60b9c3a582df170200445c78213196619d42e589d507ee1d9c27f8aeb1b6a0dc44a6407391e600445c78cb3042605dc19780730036006400b873f0e3200dc33c8d5f0f3e16442cc859706fa0c5c36580a10d5505de4ba863909061732050c011171e23cc659801b002e00646af83770e960dc4109832f063e040c6148501178a36d44f7857c80e700445c78673014201cc1d889ae814319dc0088b8f11e603043e3407391e632cc0088b8f0cee006c00c80170e7e1c6401b80730d2e25d434d863b06e20cbc3cf8a110d961d2c355835515d6094c1f98b8080e723cc0088b8f1966017e33b867313aa1a546af40418c1e2b52008c0410036006400b801115421d440398cb315a6)) (q (ReplayFast.packedGroup 6 0xa7415086cb011a1c2416281dd067208a435582eb012f040c18f408f91ae234c2d385a903ae00d441087ad0fd2023c0f281df03ce21545b689a30d7e12ac35b8051012e22843908b150ef5078e19b8120839b140c0128430812f12ac44887ad10421afc38f83bd09920f441d384cf019e025c41e81b30a0a0b5452484e483670d040298247041625b44624097866e1eb43f4812103662cb42bb88c4811f234c46b85a903ae169c2ce803510d6023c04b83a703270c2419d87e6812f132441087ad0fd2025c192833b067a215441e81e30f361afc17581030e3e0c7c1e88229136d025e0eb84c910421eb43f48311019e03dc04b883d0d7e1c7c1e884ab16da1e6c0818c48812f075c13a827d03c6292432b88550676108418880f90959023e43585a903ae023c0f18096811f169c45083c710d616a40eb88210f5a1fa435f808f0cf213043cd8097991a2152047c7ad0fd21ec201ac8d311b200d42f982f711a600d446c85f311ae20843d687e9012e22442558b8f032621ac04781cd19962fe44da8b6c839b17cc4db829d0b2227fc3bf854513461abc47b875917ea1bb40f286410ff6022c23e81b71301064e46c88d3006a17cc46b8097112226dc3f588d311b217cc66585a7136a0ef41e08cbd107a075c41087e906120c3c192833b019e21541168c490242040c0da879a812f234c01a88d90be613fc3f585a7077a2884272408f86d6151c3424035917600d4466808f012e17c44b9802511ca0f9c2de809111b213fc11787db0ac601e4232819303f2046a0c9cbc51876080a08dc4ff197a08bc27487db00aa025403d840317c5025e04788bb11b200d446985fb0bf2235c41087ad0fd2228452a811b012e064c01288c5115e204c60785110ada134c0b886bf11f21c7c49b82c083270bc445085f110421eb43f485b70b722f641de83e507b607e4100885509a6136c197807b0ce619dc40984bf0d06033c0b08957188e268c06688c5039a0404107831e812f236445d85f114aa228420585fb0bf220843d687e910d62f140f98a05161a20f44d186bf012e1b84396871f0b1e064c3288025058216dc26d821f07b6033c0df8159048300bc066411b91a6235c01a88a114aa236404785fb0bf220843d687e90b0e162432881af048221ac159883d15961eac35f871f0582134c26d86770222046c5e142c1881626ac1d683a713650ace01a88cd011e295445d85f10d42010c19e82b3077a0ab42de42b39142134c26d85031026033c09b89dd04f332a401742419142162420588210f5a07cc58687ef15ae062c15441f381ba13545868b428327228446c88af102614442b4819309a60ea421a40978d5e06345bd408f91ae224446984ab0d4200d446c8097077a106c20a88bb0bf617e42f888210f5a1fa4120867d13a6163c2b38483031a05b44d186bf0d5e1cb451f86f30dda06dc025811910aa136c45083e107d2023c45788c5042a0fdc0f58ae30d4610d43fd85150286306a047c1f3011d090601a88d9117617c4607808f04822954341424183ae00d446988d71122303c45d86a1012e0ff425583bd083617c413c81d7009621545ec824084f3235c41e8c5d048327b44354097917623642fd85f90be2025c27c88e4812f235c44884ab1176236441087ad13a6163c0d7818d0d0605b435f86af0e3e1bb40db8241114220843d687e90b6e16f40eb809710aa012c559841909060b02120c8bb0f5a13241ea85b70b7a012c42a80978482025a01ac8d904f222ec01a82b309f300942db4035806a2332159c6a111a60a244728a5507c20fa41f38891171e18b421089b7057e14ac2da808f0bce13e40e8828b056601ec60c89570a46159c4c081af030508ee11d8a7293ef1abc35f86e50d560ea40c9407183ca0cd403889f704fe2fd45824c0f91ca1a0c46c4c0382da05c40904bc5978a21fa3d7c021092907ce0f981fd00f6255c3d749c58ad622a2057c14d06ad027e4c8860f11de16dc4e283e507b6027c057849497c711ac21441f783ee01ea5f0c3bd13512f16502886a8c9730dc32544958bce17b424a844a971f26b44694b83858617ec4db4b818f66230a5bac7e711d2178a485c90b04e6148c29384930021242e0ab890a8d8f1b1c1ac4b6d8caa196c13e829d11ed25a6071800912d12566519869112b2001a519ca49040228cc1874b6987c216f2519ca490402156c00384e30b7925fe29e86be926f18cc4bf47df8a6e02ea3c5c405085d10062a3868287f3232449b83f9090e1f7c41a88bd080222245c788cd116627442b88b750a8e2a4c341886302e23174519889887f324dc3ef8835148222f42008889171e17242e383f9119a22cc4e885710d3217fc5ba88111526072c43186f10f1631744908898926f22f420088891482233449b88bd139223344598a4118ae1e7452b8b688fbf10044448b83119a1f7c4e48b808fbf22f42008889116623345c18a4118ae1e743ef85f10ad615c44538b69004a151c0da86830b1e05c424f8bc50c5a19b416d884d16da262a5e2c5c708220cc40904b83917a290449b88cc880322f45208c571166233445e8a3908161e745c787df0c9e17fc40884010f0628ac2a3816d0d0510064e88a39170615c45158a3f0a8e1cd42004b8393922e0c2c64a918a7a2a425cfc62d18492e065c78a5717012e3e2fe88b29703) (q (ReplayFast.packedGroup 6 0x164013822b00a101b602c8027007223ea02cc0591031017627f8c9880b70b6c0e14059904201b43fc807d00fe016c040805900ba16fc05287fd010620041bb8173102a0b9c0d888e91582170433c84bd169620142a0898f1039020e0b487f106ee05cc40a85d505ce020403f807d00ba016402d84ff015220242c882db132a19e440e808311d21fd431688110132182c52d40a580fa01fc02d808100b201742df882106ee06c44748ac10b8a0292036c06d06e220841c2808100fe01f402e805900b616fc0b9881510220c1c3068adf0156252c2b382031039070e1a0880280db01b40e1420396be20120e1c0ab103a070c34f8815104205cc40641c38d1a1cfc34540ab810201fc03e805d00b2016c56f8567169616fc41085310a821a644a08805100220443168bbd102902a62e98b18814f053403d406d9042029c055858d1696159c2b586950a56201429181510a4201b4146846680db148429181570152020403f807d00ba0164055805b0cb220540368b50836306c419587f4836306c419887ec836305a43f880430ffa020403f807d00ba016402d8aa118ba202440083cd16e505a640c832f02d106462b58d2e82e718bc5d2416980fa01fc02d808100b2017463785be81870f6427240a5814a02ac20c40b3972a0b12044c7430b110216134838306a901b62238a2d002100160a8890a8007000c46b800506c60b840d8830102d22154578806d005602cc1018c11170e1a0a002c085044e05a4015820306c60b8449c8c110d060a1422f86af05621b9433c8083000a00240e18bac810b000c46b836305e21a0c690825481070d8c34181690fee260c0e1850d0009000e059800302d200ac101836318221a0c142845f0a8e0ddc3fb81c3164230441b1868308be05a4142802b04061afc3f082e105620acc002867880070d8c341800306560952001cc1106c61a0c22f8169050a00ac10182e10d5e1b0c3728701010a089c1588679000605cc002800903860d2c1a7837b028d00160b48c11050a0d8c341845f040600ac36187010d5e1b941708b890186051c044819105e9000e0018083000a24e4630417382d2304414283630d06117c0158203056625fa0b4c2e106c60c1401480b304063044341845f02e605a42ce8b1f06c6284c19582e117420ddc46b416985c20d8c182868302e600a45098169099a02f410583630d06304422f820305c21b4c36c86e10d5e2f5413d8ba111760d3c1bd850d028d05a61708363060a1a0c0b98c1108be00a450982030cf205a419b80d10fc222dc5fa8b2e82d30b841b1830514260bc40b481f399de22da0b4c3630d0605cc608845f0052080c1708bd517a61abc36186e50db21c044b48b890a6e08b2059c20306c60b8460886830efe117c05984c902d2142429e81f314260c1401486af0d861b643808969066e2afa0f9c16906c61dfc3418c1108be080c29e802b0d861c0414f850d0dea0b8417886790c9207ca0b4c2f10c9208a41758c110be60d8c341877f02d108a660885f10be60d8c34180b30992117c3bf820305c21e9445588b7004a16e40eb8a13060a05cc35786c30db21c0411440b384060e9c3d2889d12661bec3708b0d11ae094c1b1868318220b844f882f7060a133406b822d0cf202cc1a643a784a630442f9877f06c61a0c17589f102d30bdc0b489eb053e070c01986fe85ef00ac60885f306c61a0c22f877f04060b8435786c305621b9437a87010cf207ac14f80c30386360a116cb0d06c61a0c60882e1099a035c33c8147032208b2175c3630d06304422f877f04060b841788a13060a0cdc01481730d5e1b0c37286d90e0225a426680d70cf208b469080b386f20dec0598c34845b1fdc4c1822d0165094e1b186831822117c3bf820305c214242a6853d04a61e343e486af0d861afc36c870113e20acc5098305066e25a2159c3630d0614f4608845f04060b8415982ea85eb09dc3fb429f86c60b841a689eb053e09da175c2b10cf10b2e1da849c8583132463c80bd077a0f9c07188830d9e00343d181ea8567143457181c313d50ac61428cb103e50a761f484b6845b02240a34229865225a2105c32901c5080e40c836305c2080c354880106c61a0c29584e709d60ef427f8b728407033c4ce41f38b422ec20f1c3ab169d06ce2d685a907962f5c5fa8c0304fe268a05dc8a111b214dc41087ad0fd200d432780ba8363215419a88d683270cbc42a418d8e820c3a0c3c2f51399048615a82ca81c3128c2b48586811f234c01a85a90b4e075c1de808f01c2127c25584a311220634090886b179616740c38309067610aa0c3c3f50325048644883bd03ae235c41087ad0fd207940ef8855024213241e382b109aa23fc35388130d6a01440c3883d00a607320c3c1b503c5048642a82f111220ef441087e91142061c28484ff045e13a45248559019e0b540d8883d036a0bb419b856d02422314028857714a506c60d9805307ea137a0c3c8af0aa2273c0c385050ace2b2441e418d82c216740c640e182c2234c2ce80e1031b14ac2998543115e228433d84ad18f5038632a865b053a018c2d481d710421eb43f4858f0b0e06d40d8847d107a02344708709058a2fe40ee886b067a0c4407b80e116a62282047c8d311ae16a42d388210f5a1fa4047806708b60f1422a8b251782163c32d847d031a) (ReplayFast.packedGroup 6 0x3cc09281d705160a4c100828f034210b41cc835b077a265c1c38d4119d902ae01e85030076010c19e83f5080610140a781bb00f60c2c0558308829f0cf408781cd130e02fc0a7810b00220e0c1ce839905a61a820a7c13701e6094a09dca51040904a609481bb00f6010c19e813b194e176209dc1b9004600ec021833d021e173c16c813b0736053c2be801104060e0c0aac3f5017d053e202820306120a4c672413b85b2173c01d8c5d004606e4021833d021e198c1c8865d0276080c2b3857d09260c2414585eb1482053c1aa8876829f0b9c50888130cf104ee32e85cf07ea101405f801104be096c35d4129807a140c19e81290806101420f81cd027604f408580f3002201ec16681f507320e8c67a86630d4104a6011803d18ba140c01d8043067a04a427e810106160c2451780f305160a4c100828f034217641cc83a306b60dc432e831d0bce362a094c33d021e159c05dc03f02420dc434d80bb115d04861ce8669073100fe01a86a1029e1a6a011c025067a008c0948503007a073c13c8155039a0484008815b18ba08b42b3803f05a60e641b882bb193e287c5e6422d84f20cf41858a2f1a2a1d52090cc5d0af2048451741558a0600f40118129039e09e462e803b067a043c01081bf130e0fc4213822d04aa09940aa4279821615ec27e42658966123c3684155897200440aa82d30cca0e8a12ac877008e2332116c9bb02b62a3c00884b3103d073e281803b00860cf408783f5080607344c380bf1376073a094c023007a010c19e807902521a843a841cd81d200bc09b412980f2140c19e8025096a04a44dd815b039e2a3c213846f1b3d04a625a80250a0600ec021833d021e04a409b81cd084e0fd42018279017d073603b88f108c611bc2934129896a0094281810f0c3602fc1fa842708c611bc48940bf80b200e43f380bf05ce23a45088377008e1e7c243800915b102fe43a887313fa2102023c05900720b9c4748a1106ee2ba4604879f090e2b6404680bf0e02011a011c03d00860cf40dd81b900460094094822d07ea100c202801105a62f1c09680e9130e1f9c12984b5039a11c40aa8b9f0cd9094e03d81f5061108b601281290a060cf411684b5085e08e6096830a845b06ec62e833d0aca01ec1858503025a10b459189971225080e2818b4d09f904a60dc81cf04062a3c00884b30251080e19e838304e60d5412d826904ca2c741858159025a33120e7c403080a00441c1827306aa09940ac41298a0613f40128129085d008e19e803d00460c2a01fca8f0ace00f4350833d1406099c01a40238d4200d462e8503067a04b40918025007e159c547802307ea100c07489871422280c2f1403f8a0613f440f8403039a03a44c38816807b140c021833d0406263c01e81bb03720c2c0968123004a08b44a984fd061200441fa8473007e073c1c88397173608e2116c50309ea008a01ec33d0616263c19e80f3045a0c2401f803d0d22082c290829312cd00f619e8309008603cc01f8b9b131e00f447e8687051e07d41cc80e906e223d453b422d931e0cf46708a8f041623ac47e8519059a35041cc420398ba080c116850300860cf41858309025a048c129840512a62af424684290b661762129c22d067a0c2c0918309037206ec0218c5d0a0615f400884fd0eee0fd42018391072e073c07481f903a208e61aa82bd0c5a2dd2116c22d00860cf401e8687041617c4185830901e60a4c0038a2f12ce11c423681d7148208e41fa85a90fce0d84697422d8086317419e869106160c24079855f08d611bc232822d0086363411c83f5080603a40fc87e7122e34ba11cc503084e17640fc83bb01d108b62818405084e10a409289530bb207e455280e8807b00f4345422b81d20c2a114c2ab0471082e5e484ac84071a7c5e48776838700e405089c9190906c626a838d1125068e0108b8a82d3095c0b3c34b06a2059c0c7415b87060d54155839880770cbc01d40ab83ea03a201fc00702b500f61d182910ea100ee0218c5d067a00fc01d885306160c245e480cf03ea00f447e84ad109900f6021803c807700fc01d8c5d00862124422810f1096164405588550062150401c8059109221545e7884f0efa1a0c33f82870be20fe40aa81a3030a21041b38a2a8157016401c88450efa211c4d289ff0fbd00fe19e830b01d2033c021803b18ba0cf41848b9b07e600f447a884c807b211442388f315d900ee0218c5d108a0cf4184830b03f2033c07980e9007600942d8884711e6144426a8a6710a500ee1ed85b717ce213201cc7d50fc21fa401e803f00720cac19787bd0f722a840554039807600e43dc403b807e00f44b687d10076269c55087bc807306c401e8039007e08d40b4896d0b9a0afc3ee87d90fa218b4303866b0cde173c3e2849f083106c60d881690fd106c601e803f01561f740e187bd007a00e455087b90452082c3e281b103ae080410183db07ca01ec3e78325046508a602c859d0fba1a7c3f287e90ed2173c01287c50f9a15ac29889c90cfe1a0c57f8287163d06c60e187bd06120c940d8420b807200fc20b83bd04072bbc3ec41b1807a00ec0d841d989fe2d1a0e1c7e1065607620d8cbef18ad05ce5bb81fd149105a601e803f184102ae4b687d0814b0ba459b408384d6098c0a98149087e01ea040c5d5187901fe2a48ace80fb)))) (q (q (ReplayFast.packedGroup 6 0x12ac5fd40d9932a00940da814303660cdc09b815d02c2036435688eb095a292416a82ab04c613340eb8926855714ac64784968493286444341b590b22d844d641b38a1217a44ed883282bb14241908c81026e089c0ae862f0946276c32a857506c20fbc25381bd14d204a20aec887095626b42b5865b0c6e2bfc1cb844f04fe27b209bc337064204dc44388b1109612ac0f2804b0cb61fec0d941378a12276c1b089e50c8d00960a1899511a621ac41e8025115e04dc0ae85f10c1e023a0aec8c51122265446984ab0f5a1a442958a4913a603842c7827504c615b40da815d0bba215429a8b271176023c1e583c7035704b41bd415d84ea235c46288d30f5a339c0eb81fd0ff622ec04785910f4e17d40ae4025932a009429a808f0be21dc20a1c995007504de4ca80c50a561cec068c9b1011d031606881ab018a265401d874c81a3235c69080c5834a265412488af10fe21ac01d883d026e03440818143098a031209bc8910956163c0da88af13a615a446285cb0ada21ac3d681370242044408a831b06060c0420d841906e6075c14183bd055626a41e5836084932654133803d048318bc25741ab911a286c45541378f5a224445788c513a6172c2b68121063d048e4548a1511a500ee56e8501099e04dc0918a490ab215440d5803b1a4a350c295860510da323c4e941ab84c6337c5ae8495088a192a09bcadd0a02133c0d58691149215642a8826104c60904075802f06aa0e441c58136848314041ec840302be115c0a584e9191610a20d5c50109be14f443c887110fe15ac4ed887482472b74267869080771a441a0853d0ab629242ac826105aa00ec27180eb02be06ac008857d1a0e1f4c30b8491024613f20d5c10b146206ac1dc84fc82bf101c52f403b85aa0d0422b803b02be09041f083b70bda23bc2eb81d30491137e29e86050682014c2ae88eb095a1564130814b09be115c09c83d9005d137e075840309bd157607a85188a7b15444a684ac8a6b183c4c885b707d20f843b884950e760a2c52442618ab229242a882610f5d14ce19a8a228a330d0465c4517844a074c32285e68a2b18d40e643b98772101c6c6450d865a241227cca7f039910d639481be867f0cfc21a44e997ee15f202ec5d300b905ce2e983ff00bb0174003817289bb025427344cf8d0e1e5c47544cd8d220a5452444b98ace15ac4df88aa867f1cbc0e6430d81ee0cfc0ff830c896703e426e807a894718bc5ca8656893b07841b489ec83e307c4646448f9ab62322246c8bb190e2312245c32b05fd0c9e561832710a111f60fc8bca88e72a2c44b4471846608d413e82c688db073c09442b1837a04a2052c84b179e212201cc0390149016602c82b088cf016458f41b380b200e40d9446380b22b5a11dc059007208ea230c03900b227da038c059007201c222fc03900b22baa22dc03900b21f7a22ac05900722c0a227c05916d910be02c8b32885b00e402c8a6e885700e402c89b8884f016401c8a2a81e30164078426d80720164136442180b2113a20fc0390f55101601c80590e310bce01c805905e50ff601c805917d90fc602c80391929006602c8018878f016401c8bb6878b01646ba43ad80b224ca1d3c05914e9057602c815c872f016447b439380b22c221c3c05916090b4602c803905a10dee01c805909150d8e02c8c1a858f00e4163421f80b200e410f434f80b200e4668434d80722fd21a5c03900b22ce21a4c03900b214d218ec05900722eaa188c059188d0c1602c8c4085ef00e402c893085eb016401c8aa685d700e402c8516859b00e457142c58072016439042bd80720e4a0e5c05903950ace02c8b0e855b01645b742ab80b22f42150c03900b22b3214fc03916a50a4601c8b1484f7016457c427980722cd2043c0590072021a132c03900b22d2212fc03900b22df212dc0390541095601c80590691094e01c8b2c847300e4505422d8072016456c400f8072003a115c0390d4d080e01c86aa839f00e435141cd8072016447041bf8072016436541bd80b200e451f41a180720164358415b80720164360408d80720164046415580b21aba0a7c0590d8501a602c80688277016435f412d80b223e2094c0591345049601c80590e29048602c88e681972e6c1aa40bf87f219fa05dccff0d7902ae173887a811f231445d8591011d00fe03a81bc807b28544748870804712f4512401d867a0c240558079007a140c021833d003a08141f2822b08060eec30d846108520c2c09686a1055900760eb80ab18ba00f40118043067a07e40e8801d178e13d42b38503021e02fc01f85d9017612d45f9403f885a109c09684b5007d02fe1de847108c617b4676403b8372042c09b401d867a0c2c0e881f9037e008405580770046317401d8043067a043c065801d06b6048405f83f504050486281810f04aa02fc1fa84fd024a203c2ec81210c16352a065c503021e042c18b815509f902ae0118503067a04a40a780ab037215f411c8abc8157053c0118503067a02ac09b80f3061201ec147828b03ea0e640e681ab003e056c2be40ab829e02ac0118129007a31742ae850300860cf4085857d157a123409284270622068403d813b0306261c1ed80ca83430cf4188802300ea0a3c14581a10732056e1ad8cfe829f02ac011812918ba140c19e820309fa042c1858309145e) (ReplayFast.packedGroup 6 0x1e4401e88ad026e229401c88a900663174417810d108e084c4578a57147218bc4ed89d50b9a017c0a9c6750b8605260818348821b00e445488a5007a22b45508261191900ce01c88a9114a00f4456889303f600cc4518aa1108e084c45688ab0f2222bc52b8a3918d2276c3418c230482017c35c40398c9e04341a288a5007a22b409b88a705e21e444578a57147231540de81cd037e0ab40658c5d105e05243168643060e2984153835714c6054c4c283a5108e08ac01c8213012d052645380cb021a0524306836d0e3a181c07c81ca86db17942f38489088a020c04a835707120c2a156c8ad112607ec00a868303630a1c38587350e9e0db4032817102da06c4300410d914a21c44578a5714720432019c1370be6256c01983c284c3075c4ad88a283970c3c185833b0409052645382a70d1e0d541ab8269010611ec0a48aa8821b229401e88ad11561e445a28d2907e204320d8c4db079a022201ec8af114e2a6445488ab0f222294317803d108e0cbc1098c8711462a5c39d89d514c217341be852b146619cc1d985c31126276c26a81cb016e08aa01ec03d1542228a01ec65f019e0cec4538a99115222bc452862f11561e442c8803d000a0c2444981d712d616a449085f111061a4400e852b105e06c44f78031060904361dc88a281970fbc1b888a50f2222bc065826b021a22b44a088a90d322b1c4af862d0ae22aac2f381610be2181c34088a3084e0a0c48f410d821a0984451410d914a032c45783ef06e22654454869b12e2159c1c28037000a00ec1fa84ff021a13f2065c8a507de0dc44578871055a228c1f988ad0d361a644ca80ca87e71e4434d85710ade2d141f843ef914a1e441f988a307de22b44578a390d1e21c421c8915168a109a1f7c8af114a26544548b1b07dd100658d88a884c3183c13043f3855a0fba130c2610d210ab645782ad115a18ac130873a855b22ac45287910006217448a8a390c4a06f415688a90c0e251c694884687e310e421343ef8d1e21c2145c4bf0405030e061828a8783173c1f383c087db030c26e43d983422aea1e5cc6b09290f1e574812b020604820cdc2df1811029e0018870810709a41318083002210ec0cd80a687072b4c45542a787060a9a1e0caef114d0e6e16d833b07350ee6550884686f3300c200432192aa137209bc8ab026e0cbc4234137864219ec1dc889303f60de445181ff0cfe17c466781370b790de61dc8893115619ec0fd8321064a0f041e6837911050f0626984db019e242422943b9864222ac1988cb7105d0ede0eb8b0709d50de60218331105d0d862c88031084d0c86455832b10b90bb65e788ae856f05c41b142ab8b2202a445142558b32080a0e3c8a505be25e445588af05be30245698b0d09921e441558217056e07340e388ff04a90ade51c88ae85571e4445588af05be30245698b0d134e05dc26481bd039a056c09481c70dbe19fc47f845d146e041a019c5f309961e44155885d06d60bf40f282df09aa0fc4019877485570a0c45582ab110617cc265879105e200744178a4d00fe04a41b182e70cf2168c1a680d309ad0aae2f984cb09920f3450384d282670d0407381328517139427383e301de01ea0e1ca270385097627380f518fd08e64e485870cfe1a0c11c84590621092622e8466838f071c29d85370f1a04b20e3c7911126152409640338a96152426b8303060213440e38369006604ea013c027005608da120c1bd02520cbc63a422186722caa0dac2df178506ce0468708834f0b7c0f1417d86822a520a1c49d0426050a0b2c221056e1a3a0aec02d005213620a1c2c7046904de1de8740817302e40b281448247054c1ab40df913e07ec52140d981ae037c236403795ba009401b86870c1e23ac30a80f9175e13ac1f6802101320fca01bc025000a26543b8869104c229245198037051609741128b3b00ae069c06c8267019600f206cc89111a620f445d808f10aa031425585a5164d032e12089c4818b235c44888c5107a21541098cac806f00943488559013228cc3b880050bce18b401e88c51176275c42a400595ba001406286911492098c47187b5071600dc18540c595ba183c4758615156e03e404c838b01960c3a012c995004a031400281b3132a2b740a18025018a001406c852b149209d409182630d0e057444188a5105e1e4409b84ab0c5e27bc32c83c7057e228c266853503fa17720aeca1b0491048e3d0888b106e22fc4e288a902462bfc4f78bbb05da18ec15840d9932a0094062815d000a1a44256873b0be205843b3832101b2222c45f89c5116a2bfc4ba8c93123e0ef41e081df03ce13ac094813b019e073c16682e508a900162a88005095905764328b61142a21743b885f1036903164ca802502fa031443c8b93115103160be815d018a1cea0aec025132a05f40d9815d01b217c434880c58a5603120d9c8cf11822864455417d804a050c4ca85510e7612b434881610be205f43ff88ce82fb06cc0be81b510c906ce4368879160221d20bec32105c205f44458837117e22d448a8a39066e18946498c3f037a0f2c094417d82fa0cdc4158b01106505f64f88ba3122a304c0de870302fa195c32d862f0956221a0bec17d0165057644188a510ba21c4255862f13e21a5c4a085710ade0de40de8d7f0cb21c0c05941378d221dc42958883105e)) (q (ReplayFast.packedGroup 6 0x311428981bb0a3a0e2426784ab0d42196c15f83a28a3b144c195874d0be20c9c1e18385091e183c00a88688a272f9c24745098c0e123a274c151089d06ce1b884ab00c6274c4c081af02de062c1cc82bf0cb619642fb85f50c6e0242031c5710ade1a5432c8d7f172a06cc03144df8ad614c40e144dd8e3a123a26cc28106d9134631785c70cf2276c25f84c1090615c416444298522135a09ec503027a29ec0128997103610a2267c60f091d0ae602d85d505b60ae408444cd82a2009219ac2f1066a2e32265c74d10ce0ca441c44af8ba632ea253c057049d032600f80c8865b012c1968234853b159c2274133942e174416d829d0b6d049e1ed8127037604ca251c3570b7216f40ab8159087a174c1da8d2d0021125e1f085b688f7110423d449581fa0742248cb69012912262b5823888f710cc03d41d186b609cc0e8409b8136074418b4417882e100400840db8a86036a236c36d1ace0092230c141147a2d8c22743fd87fa20ea164c3fb01671c9c395822b042a0682031c0b305910186031806081072dfc041445780ea2dc222ac5090ac5114e284855e803f142400f444b8a12112a012c5270049113e291802482b30564012444992ae0092223c54f004911162a980248883155c012443d8a3a00920a8c1510049055e0ab8024887715440124435887a0092219c5550049105e2bd8024880b111c01244018af200921c3c44900490a06220802481e300a4230406180c203c2013c027070d0036006828083370cac0cd42d197660b4206fc50901bd0ff64e588d487e7174448c43ef8672262a06cc02901b1065e2e98196879700b41fe43c580560f121e1c5050ab90f062e98a9c87730cec64e43b38ab22efa1d2c6130ce10e2630e888c870b299444e43838b5e21ea1bdcd2111ad0db62908024869714a401242ed942221ea160c75311a10ab607c827a848300bc12042ab866220ca152c53110d10a6610b8a6112da121431f427b89ce13ac27f8c14828b051428942618bca10cc28740838bce020c2f2424181ce033211ec63f03421d8211dc505163108b62b7840483a30744618413182620a9210fc94f149107ee364807a8187292406141c983ca2fe429982ff02e210820e3cc590275061e4e4816b0251050e644823c8013257c1738047001208b209bc6731801003e00786cc821b1a441aa82631491032e1728202814f15c44a186968123094c231858c80730e741cc869f045100ce0e48166804b2294455803310ba1e4401c88ad004a024444980a706e20a9c457847705be0cac154831b114e085c10c89c70ae20c140df8a850dba099461f88a30e7614ac47f899f020d029e01c88ad0122224c012803310ba029c45788a90c5e1a5c457862f14c20d5c3c885710ade229c47180cb0b92275410c8305108e073454283a704ca228c6bf873b095605ec44185d3024d032e455832b05be1e442c885971812228c0e6873b045602be29588fe814f1a7c3bb8ca10d19024601c88ad114e00dc2058995115222bc317803310ba13fc4a08697033215bc16f837d037e1ca402e8213108e0aac37785c680bb17242e6859707f5009601c88ad00660244205805d004a224a02ec05d114602441e688ab0b2221c4019885d0f2224840f381df014e1acc35a829104f6134a053c591124207941e680a7009a0cdc5ef86ad08bd029e2c8892103be079c4cd83cd0836105c22c83f7043e03642a1845f09ad027e1e685910956248464981e503ce077c11d841b04da09ec6604091813e224c453888300ba228c2c88871007222b4019885d115e181456d8625122a28e404884bf034222a4395869f0c120fec4e080808123276c3128915147202444b8409f90e200e44568995080222ba02ec039115a00cc438860500ba220c2e9809f114d024621a825880bb00cc4388605044e22bc02e8039115a102c45389010ba2189448a8a391152023431784ab0e12160202ec039115a00cc02e8025804a229a02ec871007222b401983ff00ba181201cc03310ba029c019885d0f2222bc5498a390072228c5ea8a57084d00e6457810d0ae200e4454809111260f044418a3900662174549813711561e4462a81870d320dc40a188470ba2229c065860715de0f841f480af0795050e0e68213093a050c2e6812d0822012c2a281ab84b6163a0c3c03310ba0b7c455862d0d2a357c45388470c0e0b6c2e88125953e1792086c091112600e445483c1110622bc51c803310ba2a4c09b879101422bf41c182df039a25e40964091826e00cc0e3885c807b0da42fd83c2807300cc42e8039112619ec0fd803d161a1e443f98c230efe04b409480590122298414840918cf213542cc859701b10166318837a807b061c34140398066217416f803310ba04dc01c8227007a2a4c3c8877f01220c04341868105fe14ac2a285f300b204ec09488a30cf21b5c37982c0812300cc42e877f152618cc3188791012217e433e81aa812300cc42e81370efe089c3c8867f05da14ac2a288a3072e26dc44185d307ce1dcc29785ba807b00e4113803310ba00f4572877f152604dc3c8839705320a6c4fd403d8cae2b842f885f3110602444514039868a211c455803310ba04dc3c882df0426296424e831b063e229c45181950196049453089d50b2e2ac41a585f10bf204ec10180b5016e0f8439840339156) (q (ReplayFast.packedGroup 6 0x230454c88d506f6219c3d2810b035a17440f98a3917662a4c62a8a57039a2f540964329870e1792122c96f14c20fd41fb81cf016a0e1c46f83ba83b723543d28a910ad62ecc51c844314ae028415841ad85b6076c336410b9532235431683070c86000c0dc810b10f60a9c19481ad02ae15ac12243298ace09120edca9911aa0b6c4338999065201dc25881db070b000c43d41db85b60a9c55483070cc2076a194c999096e19842f242b9864e024c07580bb09960ae402d81d30bce232214ac5d5078201ec0dd832881ff06e4290409381d6235c24780eb01fe34441c280ff052a03ac05d84cb064e174c1e088cf00a60c94460862f0d320dc4350856b0a060e740dd819700f6024c1c8c2811b190e1607588cf027b276c46040ff81761a4407584cb0a7a0dec1c2853503e614740758327099602ec14a8053119e219c16f8325027a110403d82d501fe2304226862f0d160e441aa89888a971d2c21e45358a3a03ac19384cb052a0c941e0807b037614d40c0850314d514d639d88c88a3b152c29a444d83a6113207fc50300a603fc28e454b81d60c9c05d829510ce0b7c2ac843308de0e1425e88c1144a297445b4549972621ea29ec03b119110f61318cdf054e10f41ac453581761a4214ac37b052a03ac44688cf0176230429a86908a7710141534535895618bc19382270a56274c297c0630d3114a62a1853f06de055438845279636230228ac53f0e8e136a289ca6105e61732284cc690d2e0af434c44dd85aa098c3b2429586f603ac467886709960a5426e85710ade142463481cc8a1302ec075886711aa0dec265829509ba1424467888d09561e9432a85f90bf62a4c096412382460042284c5710ad6159c467862d11920cac2f284050a12281443d80830f8d14263d2852b0a8e1514227812d010617ec29344dd919e223425588d50f4a2a4c2c5854509ba1dfc09644dd8626233a195c6370a290c4e6348a570a2a1a5a14ac8d51526233c08783130ae215bc14a4313919e043c152cc6914ae1a5c31a825a852b31a412d40f598d208b2075c32b10d621840758c4516c203d40f984dd12d503d6195886b01d62d84265832501ea0a5403d81bb054a1a641b886a107390a9624780f5052a01ec195886b01d62d8439d8a1508810a56247832b10d603ac6228b6110c21e045308b1b18aa1a6442b837106260dfc34785c90b9a05dc0df859707ea080c05a83df195d03d6193832b10d603ac5b080bb05aa07f414a848f04c61c92075c32b10c2123c193832b10d603d4265864f0176043c15281f30ba21e1c43484df1472295c62a84f7070a125c5778a4501d60fa41f984450a1513de0d08757037a150400a8287036218045a284ed84b63222152c32b10d603d4327878101760a941c2878710d2167c2a0801513a228e452b85ff037a04a4216c36703610a96195886b01ea132c3c080bb021e265443484df0b3e274451c8a57037a10b4152862d190e13761898698885b19fc48f85470506097a152c7810bfe04a40b0836710ae1794306828100f503d6195878110d603d4152842d03e621845b08639132a21a4267c6810d06295c2ff8547084d10b61528327065621ac21685d116c110b6152832b10d62d8426580f50176125c1938a4501d60a94316832b05b619ac34f88690d0614ac28542a581ea0cac43580bb054a21a434883c3942a10ea152c32b064e21ac47488570176089c33d86830d321a5c29582a50ace15fc031844f10ca123c1c4c157060e020a17cc2b901010a4e219869081eb03d46228327065621ac63482271826295c0df808d0e521c244308b610d32166c189805c81eb0e1419580bb0f0e2fac43440e78d2e270c2c340bb85260c9c19584cb01ce05f443480bb03e617c4113867f0d022ecc00a852b0a8e0e1417c83bd09ba03d427542f98b4e16b42ca828307890a4e19384cb01ce05f446a85f1052600541c24293864e132c073837b05f20c9405d82db0526123c38e81bb01ea27d434d85670ad611141b6873909d90bee1be837f04bd0be619384cb01ce05f446a85f1002a140444e417d85b6187c34f817c8527014c2ea8c8305260942073c0bb01ce0e240f985f105f219cc17d848f007630342d342fb81760e2468842f981760e2468883890176039c446886703e617c4464803b070a303417d8b3e81cf123c19380bb03e60e2417c8867064a23ac1e18385085a1104073442d85be04f625e8a251181039e1e181bb00a6039c281851d027a27cc27b844e85f3235420588670f4a17c45ea8681002a2ecc549806905f21c8c504438981760cac4bd848f07120c9c19580bb03e623ac0dd83c3070a10b4267844101ce215a267cd0910d510b643582f585ea2182073c1510c52060c073838700490e261928327044e0cac3c080bb021e21ac0f98c450712133c2f88863036612ac52b869b085a00ec3598385009a0f3420d44cf87120cac3c0832710d602ec62281f30be2089c43484ab135a196c31b89ff0a8e15141cb82bf84fe1a0205dc2bf01750ca6029852100d6004205dc50910ce0ca441c80bb0376144a05dc4cf0d42235443380bb064a0e742f882a70a4f304443d452397ce2322290c10b0a3b140c38643a380a6174c5ed40bb857e14242f88325091e2f9c30788d50d4219fc2958531080a133405d8024857f14242f883250e9a) (ReplayFast.packedGroup 6 0x5e434883710366292c15c88890a0a0a3403940878026021c11b80b9010e21241978795068a004c0878ba710be09e40f9889511620aac3178a9714c2084c339859706fa0dfc0bb8a850a1e06f4385855c84f30d1401d801f112902e60098087017208dc04940b9810e004c05c823797922f2c4758b9b06aa06b63a582a68173004c0438345021e06b40f980b88393072441f40b98052304c6348a57017206f40e6855f0e16083616f8a87053e2a1433c855d04f102e601480b8835b00a41a2810f1902007c01d80b9908a216c013cc690cf60b7c56981e50a6606f44f681710e160dbc13f842100ce08dc32d8af30826009a043c3f7068a004c00f819d000a00ea030c41702ad007e2b580b88027021c009801f00c2213c09fc87905ce0ddc51a406180260184095c87306ee027e4a088b080c3007c009809f156a2de413385710ade15ec0308ba3163627e457482e706ee23a400481cd10960834081829f0a3902e62968a570171027e00f8013013e05e41bb82670ace323c2b58691095a0db41c382ac813f2ad40d2860510e61e1442b88411052243409587fb182631a40de809f0399021e00f8086818712f4296838c8027007c00980879a6a29041a34013810e030c009856b028d004e00f80c305d6021c00f8ab516f20d1433d813f00262e9c418885f10920ccc4ec88b10506017c0d64013827e007c55a8013104e20940f289e10ac5004e09f8087003e15bc55a8b7918d20c4c009855e8627021c00f8571156a2de441f82df0ab6212a09fc01f018621145b5889708e62752061c0870ad607ca043c01f010e04fc0a380c305d722d4427889b10ca004c41b41478aa20a74220843300f6098c471835b07162372061c01f010e2ad40a380c2855722c43178c4e83932d844ea8860835b14a44cf4147956a2de44ed8c130abe212c45881e50e6e20ca061cc4b16f2225442d8845105a177c16f87fb0f3e304c0618312827f007c0438345158e1a6c1b88147065604fc44d414786ae238c07e81ca827f2ad464080a10d362de4195889510b6211441685df06260dfc16f87fb018706f404fc2790391021e0f9800505d600da00fc087003e027c06188b5113620dc43c8377066215bc45f85910a41030e043809f003e15ac11385710ade030c2bc806116360aaa061c56f0ae215ec0308ba3037e056c37c86e500672c6c4fc8ae905ce0ddc019406192fa21cc41488750c5e1dac6438061060a036c1e7409f84ce021e043833b003e125418580fd06ae0dc44a583f6810f007c2a9808710c622644638d351166027c45e40af8aa6024c33d883510c60b7c34e8c1713b22b2c1418529083d021e00f80930aa606b40d280c30aee159c2b8856f0af615f41af8ba30abe021c0ad8b31027e1b9422780af028d0d7e0498553116a219445f819b0ab5021e0498553034a15f42b785711746157c046870111d21a54317808706a222c41af8a8704ad15f6439887910ae21d4317809e8af7226c2bcc86f1636225a2bbc267035b007c1a2819d06560fda0abc1ad089e055c008432b8a5a15ac5138017017302e434b86e3065512561848495061515a645988890fae1c6a2a5c87310de266c43644e9870e301a051c0a3069502c61b6844f016210921fbc29d088210cc475807b04c6152a14ec691095a133420285e1054e0d5207dc76d1295007e1fb843b003e15a41d984ff09ce099c07d829c87670ecc04c44938ad62a8a1fbc01f018715ac133401f81860cec002851b191a07c41858a4907ee074404d8095156e007c69a895106d9030e2b48493032210ec27f80c309cd124e24981f3887607cc27484ac892715a4175cadd09fe124c343856b05d515a601b85688adb21e41bb81788ad3231c638852b0876286c4444563906620c461388268abf21843ae8b610b9225044ed8199062910be1e68c2b085e035c1a6455d8cf6035c4f4830105060dba287c22b0369121e2b681890b1106d636d81cd020e06d212ac5cb04aa19e209bc0d9026e0c0a1d4c68d0d16187c6a8817b03a10cfe29680178ad612f451382f7002e134c28780a117760ea419f423d890e08f22adc59114722a1c33c829f0399155e2b38571089e1ccc62640178a7e005a05cc4bd017115566af884c8173135405c8bb4862b0c143db42a58d1a332423d409f813e25ac2c88699062a1342015cb17054a1622014c02d005200ac62187808aa724ec3c045518d1a110448e454f8d1a1a2c22080068a7312f429c8a6c8a9317c430f85a90b4e0584162453d98120f6229ac7c110e9148643c87a117520b9c3cf83050cf10f3e0e681bd025a10841e78c92881b12f4206451d84f219e2265c15118fd0ebe5ae8a490e75032e17180ca82430b7c2e58679098a0b2409042eb8d360dc4086400b80160ebc17543f792ce1a421f1c28107120092061c4e507c6030c07d83f689631ce42f643f787ee2f74348449389ce030e07d84ad0c5201d4061446188c2139a0a0c0250282113a230c46d08c21392090c12112d9123e4ca8d35142a10ec4d843f78c4e0dee52486908647152446b417982f21a6a15cc02512220d620f9c43b095a054426684930f8d05e64a5856708761a44227836d0d1212b439d838702f209ea0d6c40506d9042e63b809481d7020c1ab40bb824206fc19186dd020d024e0758327099602ec04982b9091e))))) (q (q (q (ReplayFast.packedGroup 6 0x4342b8856f1a6a0d1c45e8597042602cc02e410d85be161c2c4869d031231b41294007805e01243028039012600ac00d80130cf61a440038161037605443ce8863109a22640c182df019e0c0418189df03c214a41b788ff09aa0a2c38740bb809200e4681802f009200e400d810f017614ac20485710ade024c431884d11322bd416f8ae70b1e31b412d40bb812600bc2a980490c0a00e4015801b002619ec34885f1000e05840dd815110c6213444c888915ea26340c182df15ce196c31a80cf05860c044ef852904ca15c44e94049807200bc015801b002601241e0847b01762a8c2b38503089e0db453d881b0a32065c1d140bb8056006c0098049078211ec02985d3068200e4049854f0d22001c0dd815100d6060c0678863124e075c128824d071e28743634049844e00e40248aa3055602e43444049812600bc2a9801b068200e401580130a9e067405d852b08f61a1c0fe82d519ce074c123804910c623fc69a888915ea22f416f89d30cb21064530857115060bca05dc02f033a0d140498553044e00e4015801b002619ec34885f1000e05840dd815110c6222457a818305be26b432d80cf060218dc13f83970a520f2426d4039812600ac00d810f0026027401c887906ee28442b880090f2500e6009802b013a0694049802f003600e43028d591082215c3c280bb08161cec29588ff0a6a18bc10989d5120a17342cb837f18260b2205dc09d0bba240204ec60f053a05e423d4039868200e4043c3c1017500e61fb860f12020aac25580390e7611ec0fe82d503de35ac62940398092090c5f0841a805f00ac009801b0876140412e402b805600e4043402b807200ac302856b13b6007c44b402b8322004c307801b00560f042e98053148a16dc09383db005d00ae2b580130c1e00e434b862d0bca34ac4d4871303ae00ac5b040398072064404e80130c1e28544a5862d0d2a0dc42f387bb13520f9c39d810d0a5618144e9886c813b15ac009812b095e006c08786970c6e18d4444898113a61a6c0c5816f04b5006e00d88c7013a006c41b889b0026028c4328aa10e76213c2958017028e04fa051c0dd02e61cda04ec01b0073004c463812b12b2350c0f983af0c5a285200dc0130072027405181910a4a006c24a838b06ae03f40a881a9000e11ec34840a3813a004c39d80a3015f11ec10081c08147004c30780390ad6252c34b83710c5a03ac13c409d807202bc302820b040a15bc2b88567013a004c69a856110ee083429580a308162264431859d106a03744cf84db0a2a12fc1e98c6909f1028e10684330a9e1a1c2ee80a309761eec2db83551a56264c16582a6841702bc01c86050026183c04e873b08f605e4420882910ae14ac6ac85350c5e084c2e48673133d05e621e840508ad05ce39d81d70a56293c4d4409d807202bc302856b0d2e007c5b540398026256401c80131a6a027421d83ff041502760c88039815e004c0bc8371007200fe21d873a8073183c1a18a150c5a179c2f287bb13522da41f4844b06f600e404e803e815f004c55080ae817711ec39d40af8176218c05d8173015e159c04981911a6a004c14681d703fa11ec10681a5113227644748828851b02ec0b980af0ace024c0c885530ac234d41138013051a06943448063095212ac15585d30b7217c4003865702c20a6c1cb827d15710aae4438b1b10d90a362a780a30ba60834343847b0866291416a8d33044a128c11bc38b15110836265844e8147141c0588687086616f41f58d2b076a028a0b9c0bb1a6a004c0b9820b891e2632057caa3142202bc0ce4205815e226205dc013025602ec10281d703fa00aa05dc85b16c223a405d402b81260b7c00982ff060605c439d852b08f628542b5802b16d50816009812b0c1e26a44c885d30a0e34ac6c685e50c5a126c24c8a150147028c27e412b82e600da05dc01f07ee215a014cb9b01d2081403c85ed08a60e1a013c0f9087612b2009c013021e009c01487a1116a21e41bb869b0ae215bc2b6889b117e00ce17385910c4a19e43ba84bf017500a60148027025500a6013802910ee2c6c45e4029804e00a4009801d18ba304c019810f065e295c63481bd0d6601341068b1b0af224f44434033802600a40138c5d003a304c087827914ae31a401981cd041614ac11b828386ee002447442378f0a21bc43681dd96b6241c0ee829e8067304c52b8c69039a06f40df86e30d661be4019804d041b21bc49e886c8053009c0098093034a00a4551856b046e08346814237887614042304029846e004c087802701260694014867b050618146918d591082215c038c9ed13c227a45688a850cf210bc0384283804e024c0d2823704f208361138029182631a43cf81bd039a06fc38586e30df200cc42b820d10dd09e62b5894b1422007c3b642378076004a013c027118e009c45a8013046e007419e80051796222c44d830b03ae0f340678bf1124108de013801307ee00ec043c33f1135009e0438027116502e62558062804f021c009810f0172009c00e833d1796317418581d7019e222444c82371241009e0498029068a21344318c13004d02e60438013068202e400e8bcb18ba0c2c0eb819d019e222463182378ce630aa05cc0870026024c1a28029032202e40ce8029182631a452b81bd039a1c2c106886281730d04113810f0876) (ReplayFast.packedGroup 6 0x235443388b7005621442ea82db006e20e4029805b06820424405844d043a1efc0eb892306aa21ea01bc8b701ba00dc01cc00511aa15043418369161a22dc514803a805716442a08b9d03ca081c33b82e305ca2c341e584d28037001400d885b113e000c43780390036225401588810c9e2284002889f10b62f54549878d176604b43ad87050276000c437819d108a177c5c28b590f4e012c12f80cb014e289c17f867d13c9006e049801a8057024c00d88950816193c002889f10b62a4c5d9878d17aa04b4382813b0d6e04a4001886f033a21142ef8b85009e1fec1a685ab034e00aa00dc0050c9e010400d8795117233c458686830cfe0da423388bb08ba3224513847909b603744588c5504b5006e020807d00332f5400c892f0092006a00cc6750cee006203ec0050f5223644618591150e274416f855b0cf230fc2b88783144e0a440b58543025101c60098006809319cc2ca859300fe04da020c00510d2005400288690a8221ac23c868310be17fc51387810c9e21844e88427037a10b201fc5ff0bfa2a1c06c403b89820f2c26d4019950e19e45ea8b0d003100e60ce8334805701a40948723039e0f4456a402982a21c741c440278b2200c4569842680372a1c5ea8b0d0d4a04a4148867900330b941e5851f0b55004e0018876800f232c002c013003200ac4ca800712b2235c002856b0972009c21d8691070e09ea002c013003200ac4ca800711ae001417640198026006c015873b015e006446b856b00720bb200dc0190056006c43d8a9911ae149c467401b8056004c00d80390aa20a740a3868708f6110419e8bcb03ea00a418540398032235c017c0c3113900ae46480198026001c00c8a99005e124c466401995321a7c1d4401380322a6400940199192001c0158007132a001c0178093000e006c327867b12fa006445d886b10aa228446282df0a7210344f28c3f0725006600d809312fa001c327867b0ad60cfc302885b112a11cc2ef85a90b560b7c5e08018805718643c3401b80361a7c16d8039005618642e8892d185e00ec17c803e80771a7c30c84b708d62ee201cc69f12c22512015c01b132a006c015817d0f0d00ae00d8a99119a006c01c8a99007e188434f803b005500fe16d85d50d3e0204326869311da0aec602403b80362a6444c801b097a290433c8ba70f0e0bd41728548807300e444c801b0d3e1a2c2f8856880732a6400d403781ba267c29f854309ae1cdc0f382c500fa040c08e402f8d3e0a92015c47b0d19008e153839e8037001c464800711ae233c4608a1907ee005e3ff88d68027005c003801311ae233c693809d0ad604f200bc0070026214445b88d7119e361c4604013800e004c44e88d710ce233c460862f002e285404e8a00802f001c46788d711820b7c45b802307ee2802009c00711ae233c09588c1006e18bc1e18007116e08bc34883bd1815001e00380170026006c46680af0e75006e003802b10aa0cbc00d88d31142005c2ce8013097a14b464d84d3077a231410988cd155e26a42db81d70bba08cc118801d058620f406d811301a6046418f8c1d0b1e0ba425480f08057005c55080128037005c009800714662d5a00bc00711a622ec009801710aa0cbc00d88a1118a023c2c882130be2275434886530a5608c40eb85a50319006e00388bb0026006c21d86910be2233401383b7061d006e00388bb002e215419788d300261eb446287e70b22084c4ea88cd0c6200dc002840b003a21fc41e82e7158230742e583fb06ea040c0594017800e004c00b80d1067629e423d401780260cec00380171142082464d4017800e004c46683b3006d004e00388cd0026001c307801b1a4a0274348852b002e228425e84d3077a26a402087bb08ca1d2c22982a7183d005e01d80168037005c08780130c1e001c43580930256228400d80870c1e0274003812b11a6224439d852b08f611044e987130ace34ac4c988df06961e24648401b85be234c3d68539097a326c29684d301ae038424383bd0b6e23142e9889109560efc2c7850f042a096a00bc0130c1e001c435883d0146228401f812b1a4a0d0c39d8a490ab2098c22b874b054e112c10f8b6914c60a3c1cc4013800e233400388d3117621ac16f80930f5a19ec009810f0076228400b88550c0a07940384017800e22ec009803b1142005c469886b05be024c3d683f710fe2cc400d889100a621fc598834105be234c45d87ad0a0623140478c3f0ed617d4210812d005e033c5358139005606bc080852b0552162415e858e805f249c51485a5085100ae0298341021e04e428c810111e20aa422783750ace024200dc45f0cf22b442174017800e234c43582df012600ec45084bd193614b406b848701c2043c3d681b5074e2312009c007107a234c45d886b05be024c3d680131142023c06e826d17fd004e003801308760342009c007107a21ac0498b171142001c16f88d311761eb401b840b118a023c2c885f10d2214ac24380e10241001e009801b000e005c015833d1626188c149402b867a124c23e8bcb16260744185809b00ee032200bc01b000e007419e810f00261cec4ac852b002e329c23d40178ad6289c58880a10b122ed40b1801701c2096a003c039118e0124302803910ee02ec0178049007200ac003852b08f609d404985530816218c426889911fe)) (q (ReplayFast.packedGroup 6 0xb7c52b8c55037a04d45b4813d0ccd04d616f8019027216f41f4813510462ab41118d9d02b20d5c09ec3710aa904e60eb87bb13da0da4094835b08a205640a881f6826f020400c856b0c0e252c34b83710c5a03aa099c5cf197504ae327878510ea21045498a3910ee181c50b886d0426295c62a849d039a04b416384a50a8a0cb40d5401380262184057886b05b600642e8803d1472315452b808d02b61c04372807f0102218a03fc861015e215c0d2837713f22ba45d0807e81df085c12b40138026022c16d80190ba204ac06080ef024e001a095c12b07ce1a64003862d0c0e0492095caef000d004e09580190026049c09988cd07c20fa400982db0ba204dc4bb803d026b054409a413785b6174452284b7007a05641ad827306ae074c11b826e826b11140a041338032174400c85b70b7617c40eb867f0a5613ac0678926824f0b6c2e8860715de049c522849707d2145c1f9814d04820d5c02b838b049d04ae00c80ef8ba232ea009c00310ee004c2e8860715de049c522849707d20fcc00180ef05b621fc01e84450892060c28b850b072a129a009c5d107ce2bbc00941278c0e04ca090c60d03f5006600780190191047600180b28033003c45b80191181001600283fc8233001422a4113800a0b02088c0051721037e00280de806b001401a410d800a2e02084c0051205041e0028b9881e3001416740e3800a0a22070c0050e91036e002823e81b3001452a40d7800a316a063c005018d034e002813481a3001415a40cb800a067a064c0051a21030e0028934818300146ae40bd800a33f205dc0050f5102d600286a08167001446a40af800a21a2053c0051075028e002889e813b0014468408f800a230a045c00511b1021e002888e80db00142b24065800a22e2022c00510a500ae002887c803323244338019010200140ed88d680330014433838511a9003e007885f1162006445a88bb0f1e00144a088b90d2e06643bf879514722a4c5728809004f04ec5ca82a30e5200aa00cc005001e22e445d864f10be1e5454980190e0e110c233845918710066002800f117622e44588a3910be000c4398795116600a43148ba7003231543cf85970b32073411580b5013a019200cc005001e22e4458885f003213245d389a1000a22e433c8a3918aa1e7c0ad8b67039a1bc436a8a931012151433f8459004e07ac49380bd01c6131c1d885871912021c2e3402780be161a007c005001e00d44bd8027118622fc5d9800317aa2a4c4ff8c7318262e4429588bd00c20a5c56985be804f0014007803513a21644018897b004e1ecc468869717fa15c40de81a10e061cac16f89d50cf2166c12c4027800a00d44be8bd51526009a007c019001e0114036808f12fa0b7c04580a194e20864246408b8b2203545498bb3029e1d7c38b813b0252000c46685910cf221fc327808b06e20a9c18d82a908ee085c060863f151a080a045c08b07020c6c10b82cd00520d5a045c7290b22193c0c2808b060e18fc34785c714c20ec41fd82cd039e091405a871d070e1114266408f92fa023a048c4470c160f8a047c59101aa0b7c53e802680db003c022859101aa25f400c84c910d600c44e8808f0cee01b45a2854710ae02fc01b80290c521e7c0e6815b01221bc45b3822703d216ac1d584c7016a08e404ec3870ace0d2a048c677107e092c109831f07620304263408f90d601144be800f00da2d142a38857017e0e34040c02906ae09cc153841700fb10141a5406d90d6164406a8a5706c1011600788c50032132443080450c9e066c5ea879917662a4c096875b014e2f543cc8bb315260554001812d0eb604a4370807d16ce1bdc382806d04361b6c33b86730b7e0c7c0608107098e078c23c89650b4e0444651407d8ad628542628531014218f42408943028901b633981e5170a2fe44f68b59014e01b433e8478808b21843cc864f00062ecc5498bd510ea04b4094875b008a0b7c33c8a41069a00a405380650ade066c2df40658d2e2b1c31680b5070e17bc1a58269082d01162b58531014e0bda007c0050c9e00642648869118623642c8803113a201f433b8081068a01143cf815b000e00a40078c930756131c06082a906e218a41ac80b504d20e1c20b834a801f00142c8803113a219dc3cf81a10eae056c5b387110db230fc3d4860300ca1d8c22c836f060202f4177800f076232242c3896f010f044434a82a8808b27442c8803114ae0112040c005118601f433b8c3f13a21644018887d122a056c04686e50e0235744fc8ae9129601fe10b8168808b130c022407d800a309c461405b8aea0dfc34d404f809e01661b38962809f10e42c88031084e01261bb892a808b00142c887a9034206fc3ab80cb0cf230fc16681df008a247a020c5090cb100fe2228060807b28544a586950e0e14c42f880e68077001438388b8807305b418840378ad6272200dc26900c10066002801b018e001400d8019117233c442f88b5116200f45868c23000a22d445c867f0f2a04b402c87271176289c4a08c1310120a8c5ca802b95c2017200cc01b0056024c00c402b803600aa00cc019000a21a46cb8864805700144be8b8111b2230c643869917fa1a5c2c8819909060c5200dc093000a006c44e802b111a23542a08867116e23045238907097e00fc01c402b8036227400288c10816) (q (ReplayFast.packedGroup 6 0x233c4608019095e2234255822711ae18bc297869680bb1e0c374404d822e1e32020cc13039a2d9409640278bf60afc32b400f8efe308c586812c8007004c0138003017602bc04780a7013a0cdc16f800f008a084c4d381050206022c4ed8a3900be0d22007c003004e029c1138013011e02740578337006a043408380bd13b60dfc1be8a3900c606fc2c186b70e520144007805c8007000c013874d002601043c08861104e2194435883f13b6072410985710ade19cc33a809706910106001802700821d34009803501c618bc4ed89410aa60b7c2b8856f06fa29f40e6877f15ca04b2020c74d002622fc3d0884f106e0b7c24e803504260c7c08181051abe05dc1be8349037a0b1c02f89e7030d000e11380270e9a004c01a800316c2218441388650d2e25041bf837d0ade06f40df86b30e5202e4031805100ba160c007c319023d000e0098035044e000c2a98a93001e1dfc609804118d2295c06e40418c5e2504572837d0081003e00980270e9a2a4c2a9800f117e315451c82df14ae231c0e6807f025a151433f84591872013203fc3690d020a14245404d88a2151433f85f108b213742c3807b0ace054403f4003802600d41138553000621d443c862f18aa2a4c3bf8ae50081009e0268027015e0cd400780450026023c04e80070c560b7c109831f0202357c0ca80bb006a043451c8c690d2e29844ea85cd039a159c2cb83f5045613f405b8503124e177457d4027821e013400980350026009c3c08b6110c2219441f86971282084c2b8856f06fa06fc0e6872916822b9402e812d0956151c6794027864e02a401380e390960b7c6348a7d093a295c60980dd96ca16fa013c62f12821a5c2b8856f15261dfc5728553004e097a054c327002622fc3d0884f05be084c6af849d14fa0dfc1be817704b607340a1812c80a726f4285404d8126003c113810f002600d406e804d01760434057808f013a02f44a0808705be0dfc1be86970ba615bc11d81cd00c629840ce857f11fe13442cb822a809b043c06e8345002600d4049800f044e01343c08b6110c2219434b894115ca018c05c849f0afe21641d1867f0d06140c05483bd062205c426d885a808304b41cb8040809b004c01a810f01ba154c113810f00a603c4071804d033903c6549877f182603c46348a5704b6050c2df40f18c5e250457282fa809b024c00784c900262a4c2a9859d021e22fc4458a3905be295c62a81bf037a096c35b871f009a03c40a1825f07aa0da42bf868281e3043c0e182b30a560da4540850a80a7024c5498553001e043c2e980530a0602a407f819d0a821a0c513836901c6308c12f8463052e163c008849f0f15038e04985410d060da423c8a27002a2a4c2a9800f0b3a004c45f8c5509da119a06ec013006a038c06e80e78182023c4a0809c81c7004c43088651636215a06ec1a5002600d404980030aa621d443c862f128229f4572877f05f502f60478013013a00d4078810700c6044a009c093002500f65a2891506c1006e2e784ff03b20f9c1ff8181086212d408c40138032004c00d8605007a235c44e88c910f6181c059854100e212f42b586970c5a0982038c0e7023a0b4c20b403d8036004c00c859d007a228404587ad01b221ac0718d24807b004c00d8115003201c405e80af011e01140038a390176193c303833f00520b7c1098d5f15a630244d38371037a07340d0815b007a1c0c39586df0c5a2b144ae86970b9a017414f840f17be155a038c0130036045400c859d0c9e150400a811701ba01c411c85670ad6047443140718a821a0c14381170b3a193c54980710b3a049a06ec5410d0600541438479144e045c30288410f96215c549846708ba322426984db0ce6037417e8a3b04b50456327885b01461e3444b8845152628e46328c5515a612744d381bd02520b1c3738545046a19fc6448115036d039e014811d0c52100420b8517054e191439e401b802600642ce801b1142022c3d680d910d61aa443f80e3961a038c3418287119a01c6327846708b211742c384d30ace12f408e401b80e2004c00d819c807b00a41ae85e70bca0ca413484050245006e16d80190ba2167401e80070c9e181c19f801b0ace047200dc69701ce18b4295801b0bcd00f616d864f007a00542a085f101ce159c08e8863024f00542a08683050e11e45138b0d117a045c2a0846708ba322462a84db01ba096a08ec02900ff0d2c20287c680e301fc038886280ff0b6c00c85d10026047442d80af10c2215c2a0803d144e28e4312808d02b61c04372807e823b0064303864f023a0b84001808f01460cfc51c89150c4a056c37280c115d223a44878166823b006430385d10c9e21bc0618aef0b72291419f83bd03fa136c5c580dd1a561014140882906820a52009c0130032219c08e860511ae21ec09b88c8823b047425781271191047608e887a8257111403d401380261814095886b10ae04dc431412b8026006409588551a4a04cc44888cd01162a4c3d6859d0c9e0204383844308ce0f5c22c845d15fa040459384150ace20f41fa850109f904ae0098605025602f409b8006825700640958137026a24ec2f88a93117a1a0433f8a3906d2151452b8c55056104d600c812b026e1674327893b117a28e452b8c55037a1d3c09a8707088630e422c8600826b22f400c8a931472) (ReplayFast.packedGroup 6 0x1de44188a3907e1014e0018aa100a60124001803100a6043c550801d168a02b4508856700020c9463b8003015e0db457b80d10e3a2e2a057c003070e03a432f40ad802625f446288bb01b21dbc450859101aa1dd426d86a5038d025e1a5836d02f62aa2029c003154200c4000803706a6025c02940a18ade0b4204bc0030132111c05684d8811332dc00140318006004c327800110ea1e1443f838315420cc454d88731052164451c8c5509be133c01b8a5710de030c2a581bd0361009e0138925006101de08784df006901d60018b29096604ac275406780261a0c15b84da804f1e3401340558be6032a013c8a1004e21ba024cd31017d00c60318034804f0c7444d401b803a000a004c0a3067e022a000c00100560024001808f15420114694808a8003000401a8003000221fc46280090b3a193c550885500620004004802710fe000c4628aa110aa084c173864f009e015400d8d5f06e60dd40248c1c804f009c0008034804f000c000887f118a00242ce864f15422154013803080932244462885504261eb441e80c50442040c025827d058e144c242847f083100c645082e70f5a03646af86830cfe0dcc1ba836706ca119c22c845d0b0e134c11e86c4804f000c550864f118a21541738d5f06e60dd446288550426013c01e883d11220314110804b04fa12841634001804e00c4033804900ea099c2b982e711d23024574828316d606f40df8001020612f41d6825507b101d600180670062009c004859d0c9e2a8403a8b3d0a6e153462884bd06ca057412484d280eb225c3b683a080cf000c01880270012019c13385670af6025c5bc80af011201dc03a80b7002a17c45508055016202843a240b7800607e46338d5101fa113a058c00300ee052c03a8b8b070e10140768449061e033427984fb123611a2044cbe701120084283806d016102be69a88bd08561e4a044c00317ce02a41f28be9011102a6001807b00da0e94594844f083a108c2124097800602d419e801d1afa025c03a80f30376333c3a84097812e2f9c010408980f22f9c1408b8a80cf009c3278067000600240138aa10111028669581a307d502263128b4501110086001807905021f4c5c5841700422fa44c9836c812f000c653807a80cf24a448a80668113245451c81cd0dc61bf46948088806300c4027806996f2018e0098062806300240278027007a00c45bc8833110e01a445f8b0b1746304c11682a080d3009c01889150c9e24a4033c56f05ce14f44744031801200f402784c9004e16745bc808d006201a42158066811b2a840014067802618945a28915147207340de86e30daa1bc437e8a7f0e0602240258ac501ca083c046806706ca0f542c28682811b004c0f68b848113201c0c782e706ee27e41a88ba101dd01a66948842804f009c009886f0f0a21d406180150d06289c143806910f2308c1b1817102da13544e6858f0ce612ac2684069802621d451c864f00bb06c462a81bc804f0024009878500c6000c43a8a39009e20a401e886d004e250434c869b0c7615c455081bd10821c0c023c04b04262b12013c04f10521e1443a804710f212ac4ed80b9004e2b9c2b8804b06f20102027cc5d0005009e3178026808f000c43a8a390c9e2a84420804b00ba1bac1098470807b000c1f383ff03b201cc50784b28033000c223828108da1f0a004c019001100c6023821713f10096009854d056e144200cc0130032009445888bb10e61e5444a8cf10c4a295c2158a3905ce27e4574868309ee0c140a440258032009446288a1006a1eb443f85910c9e2d145d982e701aa01a409480a10cf21d8414c8290804b00640128875112e10e42a08b4514ae2ecc23c82e7012d009600c8591127e035401e8013022221d443780c310e6193c4e8801514721a0c0d88a2703790066004802512fa00c400c88c5117621543f3859105ce2ecc5a28b9d13aa24140968485069d00664be8019116234a44244019887200644948bb3168a24541738c090ade0ac2018c00312fa044443a887f108221cc3278c55173a2ecc52b8a39084e06f42a387350d0605b40b88c5d10520fbc04440098176023c015808b00ca03042c882e718aa252c34c895f122a27e4574808d02b600241e387010dca078c0b382770b5500960188025009e2e4c45d404f92fa24e41b28367009e231401a859105ce193c5d980a10cf204ec0a782cd0ebe0a62027c04f0ad624a2039c447177d00960018053013201e422382810126136401287d309de01ca029c97d1482014c4594097981216fa01bc00301ee32fc2228447077100c608888750f0a21fc439859101aa00c452b842702c2151c05f871d006e000c19d830901320a044774093888e105c26c4083802622ec031c5310911014e45e88cd01aa00f200cc4390079004e17880038126000a007c5f10e0d000e00780130006018c69388d7119e230431780b506861a641b882d70739003e009800300c6349c46788c111ae18bc00c80b510ce1e940598c690d320dc41bf800f0026000c04185dd1192014c39f86670b71014e280868f00a5020e00188670026233c3d280b303b20f9c5cb852b0d060dac1b4812f04a608a432a83590be2232404185bd051e0aba031c00301661e944338013119e235c4608063001f22740078a5718d228e40e6407f8a62286a031c0030026)))) (q (q (ReplayFast.packedGroup 6 0x445bc8001011a059403b8015018a00860eb8021006d0056303800100c601c2006c0111069002e00a800b001a001a005c01500ca023c2c8808b0016028c05d809d0226043408385c70332120c18a896a801b193c00a808b0016028c19f802680170054005808f0002004405a810706e20d541ab8a63073e0e7400e8228801700540038015009a011404780010426004401580270116193c03280a701760d1462a896d02ee016c0df81bd0e521c0c562804b0ad6252c00683fb059a002a012c60d01d62dfc15380b90072048200ac015116625f452083f900020d1433f868101aa1d8c0ba806e802b00944be8015006600d200ac025002a00b4063897d00020214030852b0d06004433f8b55050e04244f780b700ba27fc63480a5008222c402f8a4c805b00040428029805a024c03085f1088a01ec4718263035900960008029010200943c6805280530054000897d068a020401f867f0d0617c404185fd0086058402884ff007600a2028c011156a00041a2867f010617f4021816d00c6163c3f3883d11221044601403f800214c4040403b823201e4232846f187602ba014c00109ca139c01c871d00522aac1358317060d00a606080bd00f6098c25840258a6e009433f4015802a0fe4014867f000215040ce4015800200a40ce801518a200b60008085141a018200ac0010052067400a8025897a14dc00083450d06134c143802d08ba009200ac001005206741138011068a02045aa8109012e25f402a803b13de304c4ff86830bf231a40df801500861adc0288c02807701544f7805d0d0500a60438a41005200fc0088001003a02c404480ad0132075c065867f007614ac03984350182026c02b85d706da030c0358416810f00fc33f852b0162022404c80950182138421f84f1077500a601f80290e0e290401f84c9044e19fc4be88b30d0205d42d480d50ec6021c0aa8b67038a19e2014c03f00021c1c014403b8b5200ea026c0890c16013201fc03f0be622c432783f90be200045aa878f142a024204cc099017100fe01f80bf16aa1e8403140bf87f217c4026c001009a004400e82db0162022405c80cb145a0f7421f83bb044a057c20182a700ae02fc3f1824e807f0fe42f88001007e024600e80b10112026405c844701960e4461b815707ba2a9201fc00100530134048802900f609cc01f405580aa33c200fc447088a00dc00f807a800712cc00140cb8216000a061c131000503061908002817f0e6c00140bd87da000a05cc1cb0005004e00981b0816f004c11c40b183e2000a057c11b000502b6646800281430e94001409f88ea000a04ac0950005026628d8002810f004c1e2407783aa000a037c01306c501361088002809306a4001404380260c4201cc0f9000500de1878002803f0804001401d8676000a00dc33d00050046001833d0616033c62e801b0146007464d8010803b000c00d8c5d01460cf418580cf19360004026801b803a01dc008c003067a000400d830b08fa03a45898435129201e41ef83bb016a1d4450181b9080e004200ec003067a0c2c0678c5d021e193c00e80a10a221e3200ec003003600044a4833d16260c2c23e80e907be0c2462e810f086a0eec1fa808109ea101c04d836d002214ac14b80030c9e0c2c067859d003a1a0c26a8673003e23144d78854803f004c513847909ed007600080811131006e001801d0002006c01c808b18ba028c04e8345003d00760018001003600dc01c808b18ba028c04e8065008a02ec19e80b5140600740038c13010e295c6348061039a14ac0ee40398006006c01b8c5d003a010c0378049002b004c00083450f2a33c445a801509561a0c61180390b1d01264be8541009101be445888500de27fa021c01300020d143c68845112a220406b889b170617cc5d9854706c61a0201bc09900360194001808b0086021c04e80bb044e0cf408781b3006d0266001801300023174021801b006a0674113809912fa150400a8239144e1a0c02e85f30172027a02ec0130a8211e4000834500ba22fa024c6830cfe0a1c00083450bfa0f34033401b8006317402480650036021c06f8027000d01260018c5d021e193c0248027014224943c640a188b6014e03188a0809b0204003402781020002010c491000500060508027004200041c180ad00a6064c508804d01e902b6197884e8143009c5f2800081330384448402780420004013808d012f0cc40844037820e023a019c56b00c6044a013c003004200d40198525004e036c5f34027800600840218033061a00d4073802704ce159c0ff85bd1a5600dc3c4834b1a2a333a01bc021006a179429240338042043c01a811106ee1a6c4a5856f0ae200dc063897d01a61a64019878e811302640014053865e0112015c0450672029a010c001004200ac018c331014d00ae0018021011600ac047800101820cbc0228aa100ca043c04580bb1472252c34d8571006e00cc05140218002014c55a810f0326137c001805300022ad400e804f006200846b140599626000a010c00300022ad4192860700422c4a018c00300a6000455a801d12fa176c027810f00622d140568a110ace012402c862d012e2f24140807b0e3a0b64092405984e2028434c4053800600c43278001154202bc087801d00a625f402c845b011203ec05640af86a60cc448a8b451066) (ReplayFast.packedGroup 4 0x13c41c400b86ee1432004c00111920074044860b0031001e00087a4800b02cc000c011001a029c04580bb0016023c0188001021a044c083837f011a0114109805f13aa05dc0a985cc8003193c00680050002001c0048080800b00340458005021a2854006800b000e0004315808500c2024c00f84e300e90016006800b000e023c000808d008a084c008862b02ca285c03b802100090036006800b0022023455a400d801a004c466400d80160034009868906e20004008808d06aa0d5c11480b513c5004e0068035002600440344015850218441c88c3b069610dc0ac4013801a004c264800b000200441a2808d010a0594030841700ee14ac0688b790cfe1a0c2f88287002a308c021806702c20ef4274807b02b20a041a54015944e0172009c00100160044046808500c214ac5bc801311362dac6348c13144e06fc44b8845002220b463289d514c217342cb82030206170a009c0290001003600680150a8219fc34188cd117a150423c8a270002193c1a28c55037a004a00ac00d0002193c040801116f200041a28537097a153422d867f11b6293422e8042801b005444c864f001a00445bc806311990036005803d1112003446688bd0016023451c8c5514ae06f43818047109900560088b79002a22840008063010100560058607142e)) (q (ReplayFast.packedGroup 3 0x1c06488d71182006c007808500b2105c00a400f800228040044003800e000406483e700e613fc0ec80030fb6148a004c0070002233a003c007000a000446b8063001100361ab815101fa012403d40098002002404088c880130004464800110f6235c47480010012181c046885111ae18b42f28281000221ec1bb80ab118200342868838801b006c02c40098002002446b800b001a00bc2b586970c5a00940078004801b0004191800980120204005c0011191002600088c111ae21ec004889d000a000445b85910d4a315448a8a39037a00040028007116e2cf421c812880130004055887b11ae230400488510016) (q (ReplayFast.packedGroup 2 0x177405088d70c5e00340078085016a105c03082dd002a01b40bf817b00fa008a007c001002e0022006c09f088a0044042806080170004003808d0191000e00480011182235c3178a150016002400080070192000c46088d70c5e003c0088085082e018400a80a902f6003429d834a802300044c4400f8002) (ReplayFast.packedGroup 1 0x10006223400388d7000a01fc0044007800223240048001000e230400580c90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460454 : (runProg 6 (evenMask 217) (s2460454,get4 s2460454 0) p2460454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h94 h96 h107 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460454 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3993,(R u1 Z6 1),(R u1 Z6 1)⟩,Z889,Z1773,(R Z2776 u53 53)⟩,⟨⟨(R u7 Z287 7),Z4102,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1073 6),(R u7 Z1974 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z474,(R (R Z1292 u58 58) u154 154),(R u107 Z2253 107),Z3524⟩,⟨(R u70 Z677 70),(R Z1558 u32 32),(R u48 Z2439 48),Z3907⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4013 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z948 u91 91) u115 115),Z1837,Z2794⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4122 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1126 7),(R u48 Z2016 48),(R (R (R Z3311 u112 112) u124 124) u127 127)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R Z2323 u105 105) u125 125),Z3639⟩,⟨(R u71 Z723 71),(R u96 Z1638 96),Z2548,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4034,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z992,Z1886,(R Z2832 u53 53)⟩,⟨⟨(R u1 Z383 1),(R (R Z4155 u115 115) u124 124),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1170,(R u57 Z2074 57),Z3376⟩,⟨Z596,(R u96 Z1418 96),(R u48 Z2341 48),Z3706⟩,⟨(R u1 Z795 1),Z1696,Z2607,Z3951⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4057 u115 115),(R u6 Z259 6),(R u6 Z259 6)⟩,Z1037,(R u70 Z1935 70),Z2893⟩,⟨Z442,(R u57 Z1223 57),Z2158,Z3441⟩,⟨Z633,Z1487,(R Z2378 u112 112),Z3825⟩,⟨Z856,Z1727,Z2736,(R Z3973 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,Z896,(R Z1795 u115 115),Z2781⟩,⟨⟨(R u7 Z295 7),(R Z4108 u53 53),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R u71 Z1988 71),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u107 Z504 107),(R (R (R Z1317 u89 89) u94 94) u122 122),Z2276,Z3550⟩,⟨(R u7 Z691 7),(R u96 Z1618 96),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3915⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4018,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z952,Z1847,Z2803⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4136,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1132 u151 151),(R u48 Z2025 48),Z3320⟩,⟨Z558,(R u27 Z1378 27),(R (R Z2328 u105 105) u125 125),Z3645⟩,⟨(R u71 Z730 71),(R u1 Z1647 1),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3935⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,Z999,Z1895,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u65 Z399 65),(R (R Z4159 u53 53) u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1189 u32 32),Z2117,Z3384⟩,⟨Z609,Z1440,Z2346,Z3756⟩,⟨(R u1 Z804 1),Z1704,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3957⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4061,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1045,(R u70 Z1944 70),Z2903⟩,⟨Z450,(R u57 (R u27 Z1231 27) 57),(R (R Z2167 u105 105) u122 122),Z3470⟩,⟨(R u6 Z642 6),Z1499,(R u48 Z2384 48),Z3895⟩,⟨Z866,Z1736,(R Z2749 u113 113),(R Z3977 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4005 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,Z1806,Z2785⟩,⟨⟨(R u71 Z302 71),(R Z4112 u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),(R u71 Z1997 71),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z528,(R (R Z1321 u94 94) u122 122),(R (R Z2299 u61 61) u173 173),Z3602⟩,⟨(R u7 Z700 7),(R u96 Z1623 96),(R u57 Z2490 57),Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4025,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z973 u52 52) u148 148),Z1851,Z2812⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4147 u115 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),Z2040,Z3328⟩,⟨Z566,(R u27 Z1385 27),(R u48 Z2332 48),Z3666⟩,⟨(R u48 Z743 48),(R u1 Z1655 1),Z2580,Z3940⟩⟩,⟨⟨⟨Z164,(R Z4045 u124 124),Z164,Z164⟩,Z1003,Z1905,Z2862⟩,⟨⟨Z424,Z4163,Z424,Z424⟩,Z1196,Z2135,Z3390⟩,⟨Z616,(R (R Z1454 u61 61) u157 157),Z2361,Z3811⟩,⟨(R u65 Z824 65),Z1715,Z2686,Z3965⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4081,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1055 u69 69),(R u70 Z1950 70),Z2911⟩,⟨Z457,Z1269,(R u123 (R u107 Z2204 107) 123),Z3489⟩,⟨(R u6 Z650 6),Z1534,(R u48 Z2392 48),Z3899⟩,⟨Z873,Z1744,Z2753,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4009 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z916 27),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2790⟩,⟨⟨(R u71 Z310 71),(R Z4118 u53 53),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),(R u71 Z2003 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z538,(R u27 Z1339 27),Z2304,Z3613⟩,⟨(R u7 Z706 7),(R u96 (R Z1634 u94 94) 96),(R u57 Z2503 57),(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4029 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z981,Z1880,Z2823⟩,⟨⟨(R u1 Z373 1),Z4151,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1155 71),(R Z2061 u112 112),Z3359⟩,⟨Z577,Z1395,Z2336,Z3697⟩,⟨(R u96 Z771 96),(R u65 Z1679 65),(R (R Z2589 u113 113) u122 122),Z3945⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4051,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1028 u5 5) u53 53),(R u6 Z1921 6),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z433,(R Z4167 u127 127),Z433,Z433⟩,(R u96 Z1204 96),(R (R Z2142 u58 58) u170 170),Z3417⟩,⟨Z625,(R (R Z1478 u94 94) u125 125),Z2372,Z3818⟩,⟨Z846,Z1721,(R (R Z2695 u115 115) u124 124),(R Z3969 u53 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4086,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R u7 Z1962 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z466,Z1280,(R u123 (R u107 Z2215 107) 123),Z3501⟩,⟨(R u70 Z664 70),Z1549,(R u107 Z2419 107),Z3903⟩,⟨Z880,Z1752,Z2767,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3994,(R u1 Z9 1),(R u1 Z9 1)⟩,Z892,(R u107 Z1774 107),(R Z2777 u53 53)⟩,⟨⟨(R u7 Z292 7),Z4104,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1074 6),(R u7 Z1976 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u27 Z477 27),(R (R Z1293 u58 58) u154 154),(R u107 Z2258 107),Z3545⟩,⟨(R Z682 u94 94),(R u96 Z1562 96),(R u48 Z2444 48),Z3908⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4014 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z949 u91 91) u115 115),Z1839,Z2796⟩,⟨⟨Z315,Z4133,Z315,Z315⟩,(R u7 Z1127 7),(R u48 Z2019 48),Z3317⟩,⟨Z554,(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R Z2325 u105 105) u125 125),Z3641⟩,⟨(R u71 Z726 71),(R u96 (R Z1639 u94 94) 96),Z2551,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z993,Z1889,Z2835⟩,⟨⟨(R u1 Z386 1),(R Z4156 u115 115),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1176,(R u57 Z2081 57),Z3378⟩,⟨Z599,(R (R Z1425 u91 91) u124 124),(R u48 Z2342 48),Z3742⟩,⟨(R u1 Z798 1),Z1698,Z2610,Z3952⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4058 u53 53),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1039,(R u70 Z1938 70),Z2896⟩,⟨Z443,(R u57 Z1225 57),Z2161,Z3443⟩,⟨(R u6 Z635 6),Z1488,(R Z2379 u112 112),Z3854⟩,⟨Z858,Z1730,Z2742,(R Z3974 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,Z898,Z1799,Z2782⟩,⟨⟨(R u7 Z296 7),Z4109,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u71 Z1991 71),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u107 Z507 107),(R (R (R Z1318 u89 89) u94 94) u122 122),Z2277,Z3598⟩,⟨(R u7 Z694 7),(R u96 Z1620 96),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3916⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4020,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z954,Z1848,Z2805⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4137 u124 124),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),(R u48 Z2028 48),Z3321⟩,⟨Z560,(R u27 Z1379 27),Z2329,Z3651⟩,⟨(R u71 Z732 71),(R u1 Z1649 1),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3936⟩⟩,⟨⟨⟨Z161,(R Z4042 u115 115),Z161,Z161⟩,Z1000,(R Z1900 u69 69),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u65 Z405 65),(R Z4160 u53 53),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,Z2122,Z3385⟩,⟨Z610,(R (R Z1450 u61 61) u157 157),Z2348,Z3767⟩,⟨(R u1 Z811 1),Z1705,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3958⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4062 u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1048,(R u70 Z1946 70),Z2907⟩,⟨Z451,(R u57 (R u27 Z1232 27) 57),(R (R Z2168 u105 105) u122 122),Z3471⟩,⟨(R u6 Z644 6),Z1500,(R u48 Z2385 48),Z3896⟩,⟨Z868,Z1741,(R Z2750 u125 125),(R Z3978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z907 27),Z1812,Z2786⟩,⟨⟨(R u71 Z303 71),Z4114,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1102 70),(R u71 Z1999 71),(R (R Z3210 u94 94) u122 122)⟩,⟨Z529,(R u27 Z1327 27),(R (R Z2300 u61 61) u173 173),Z3603⟩,⟨(R u7 Z701 7),(R u96 Z1631 96),(R u57 Z2496 57),Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4026 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z975 u52 52) u148 148),Z1852,Z2813⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4148 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),Z2043,Z3351⟩,⟨Z574,Z1389,(R u48 Z2333 48),Z3670⟩,⟨(R u48 Z746 48),(R u1 Z1656 1),Z2583,Z3941⟩⟩,⟨⟨⟨Z187,Z4046,Z187,Z187⟩,Z1004,(R u6 Z1912 6),Z2863⟩,⟨⟨Z425,(R Z4164 u127 127),Z425,Z425⟩,(R u96 Z1198 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3412⟩,⟨Z618,Z1468,Z2362,Z3813⟩,⟨(R u65 Z830 65),Z1716,Z2689,Z3966⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4083,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1056 u69 69),(R u70 Z1951 70),(R u57 Z2926 57)⟩,⟨Z459,Z1274,(R u123 (R u107 Z2206 107) 123),Z3491⟩,⟨(R u6 Z651 6),(R u27 Z1545 27),Z2396,Z3900⟩,⟨Z875,Z1745,Z2764,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4010 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2791⟩,⟨⟨(R u71 Z311 71),Z4119,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u71 Z2004 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z539,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2306,Z3632⟩,⟨(R u71 Z714 71),(R u96 (R Z1635 u94 94) 96),(R Z2511 u53 53),(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z986,Z1881,Z2824⟩,⟨⟨(R u1 Z376 1),(R Z4152 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1156 71),(R Z2063 u112 112),Z3372⟩,⟨Z578,(R u96 Z1412 96),Z2337,Z3699⟩,⟨(R u96 Z777 96),(R (R Z1687 u105 105) u113 113),(R (R Z2591 u113 113) u122 122),Z3946⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4052,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1032,(R u6 Z1923 6),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z434,(R u96 Z1207 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3424⟩,⟨(R Z627 u69 69),(R (R (R Z1479 u89 89) u94 94) u125 125),Z2374,Z3820⟩,⟨Z847,Z1722,(R (R Z2697 u115 115) u124 124),(R Z3970 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4087 u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1067 6),(R u7 Z1965 7),Z3158⟩,⟨Z468,Z1283,(R u123 (R u107 Z2216 107) 123),Z3517⟩,⟨(R u70 Z668 70),Z1550,(R u107 Z2421 107),Z3904⟩,⟨Z882,(R Z1768 u43 43),Z2768,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3997,(R u1 Z10 1),(R u1 Z10 1)⟩,Z894,(R u107 Z1777 107),(R Z2778 u53 53)⟩,⟨⟨(R u7 Z293 7),Z4106,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1076 6),(R u7 Z1977 7),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z480 27),(R (R Z1294 u58 58) u154 154),Z2264,Z3546⟩,⟨Z686,(R u96 Z1563 96),(R u48 Z2450 48),Z3911⟩⟩,⟨⟨⟨Z35,Z4015,Z35,Z35⟩,(R (R Z950 u91 91) u115 115),Z1841,Z2797⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4134 u115 115),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R u48 Z2022 48),Z3318⟩,⟨Z555,Z1375,(R Z2326 u125 125),Z3642⟩,⟨(R u71 Z727 71),Z1640,Z2560,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z995,Z1890,Z2836⟩,⟨⟨(R Z391 u137 137),(R (R Z4157 u115 115) u127 127),(R Z391 u137 137),(R Z391 u137 137)⟩,(R Z1184 u32 32),(R u57 Z2083 57),Z3380⟩,⟨(R Z601 u5 5),Z1428,(R u48 Z2343 48),Z3749⟩,⟨(R u1 Z800 1),Z1699,Z2613,Z3955⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4059,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1041,(R u70 Z1940 70),Z2899⟩,⟨Z446,(R u57 Z1226 57),(R (R Z2164 u105 105) u122 122),Z3446⟩,⟨(R u6 Z638 6),Z1490,(R Z2381 u112 112),Z3866⟩,⟨Z860,Z1731,(R (R Z2747 u113 113) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4003 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z900 27),Z1800,Z2783⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4110 u124 124),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),(R u71 Z1993 71),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R Z521 u91 91),(R (R Z1319 u89 89) u122 122),Z2283,Z3599⟩,⟨(R u7 Z695 7),(R u96 Z1621 96),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3917⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4021,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z963,Z1849,Z2806⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4138,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),Z2034,Z3323⟩,⟨Z564,(R u27 Z1383 27),(R u48 Z2330 48),Z3661⟩,⟨Z735,(R u1 Z1650 1),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z162,(R Z4043 u53 53),Z162,Z162⟩,Z1001,(R Z1901 u69 69),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4161 u53 53) u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u96 Z1191 96),Z2124,Z3386⟩,⟨Z612,(R (R Z1451 u61 61) u157 157),Z2354,Z3773⟩,⟨(R Z814 u145 145),Z1707,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3961⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4078,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1051 u69 69),(R u70 Z1947 70),Z2908⟩,⟨Z453,(R u57 Z1234 57),(R Z2169 u122 122),Z3472⟩,⟨(R u6 Z647 6),(R Z1502 u32 32),(R u48 Z2386 48),Z3897⟩,⟨Z870,Z1742,(R (R Z2751 u113 113) u125 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z911,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2787⟩,⟨⟨(R u71 Z308 71),Z4116,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1105 u94 94),(R u71 Z2000 71),Z3231⟩,⟨Z532,(R u27 Z1333 27),(R (R Z2301 u61 61) u173 173),Z3610⟩,⟨(R u7 Z703 7),(R u96 Z1632 96),(R u57 Z2497 57),Z3925⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4027 u53 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z976 u52 52) u148 148),(R (R Z1875 u5 5) u53 53),Z2814⟩,⟨⟨Z368,Z4149,Z368,Z368⟩,(R u71 Z1152 71),Z2049,Z3352⟩,⟨Z575,Z1390,Z2334,Z3689⟩,⟨(R u48 Z752 48),(R u65 Z1670 65),Z2586,Z3942⟩⟩,⟨⟨⟨Z188,(R Z4047 u127 127),Z188,Z188⟩,Z1009,(R u6 Z1918 6),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z428,(R Z4165 u124 124),Z428,Z428⟩,(R u96 Z1200 96),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3413⟩,⟨Z619,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2363,Z3816⟩,⟨(R (R Z840 u89 89) u113 113),Z1718,Z2692,(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4084 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1952,(R u57 Z2927 57)⟩,⟨Z460,Z1275,(R u123 (R u107 Z2213 107) 123),Z3495⟩,⟨(R u6 Z653 6),(R u27 Z1546 27),Z2398,Z3901⟩,⟨Z876,Z1746,Z2765,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,Z1828,Z2792⟩,⟨⟨(R u71 Z312 71),(R Z4120 u124 124),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),Z2005,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R (R u27 Z1345 27) u59 59) u155 155),Z2311,Z3633⟩,⟨(R u71 Z717 71),(R u96 (R Z1636 u94 94) 96),Z2541,(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4031 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z988,Z1883,(R Z2829 u53 53)⟩,⟨⟨(R u1 Z377 1),(R (R Z4153 u53 53) u115 115),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,(R u57 Z2070 57),Z3373⟩,⟨Z579,(R u96 Z1413 96),Z2339,Z3701⟩,⟨(R Z787 u112 112),Z1693,(R (R Z2592 u113 113) u122 122),Z3947⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4054,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1034,(R u6 Z1924 6),Z2890⟩,⟨Z437,Z1212,Z2154,Z3425⟩,⟨(R Z628 u69 69),(R (R Z1480 u89 89) u125 125),(R Z2376 u112 112),Z3823⟩,⟨Z849,Z1724,(R (R Z2698 u115 115) u124 124),Z3971⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4088,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1069 6),(R u7 Z1967 7),Z3178⟩,⟨Z469,Z1286,(R u107 (R Z2218 u105 105) 107),Z3519⟩,⟨(R u70 Z670 70),(R u27 Z1552 27),(R (R Z2432 u112 112) u127 127),Z3905⟩,⟨Z884,Z1769,Z2770,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3998,(R u1 Z11 1),(R u1 Z11 1)⟩,Z895,(R u107 Z1783 107),Z2780⟩,⟨⟨(R u7 Z294 7),(R Z4107 u115 115),(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1077 6),(R u7 Z1978 7),Z3198⟩,⟨(R Z496 u43 43),(R (R Z1295 u58 58) u154 154),(R (R Z2275 u112 112) u124 124),Z3547⟩,⟨(R u7 Z688 7),(R (R Z1586 u91 91) u127 127),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3912⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4016,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z951,Z1846,Z2802⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4135 u53 53),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),Z2023,Z3319⟩,⟨Z557,(R u27 Z1377 27),(R (R Z2327 u105 105) u125 125),Z3644⟩,⟨(R u71 Z729 71),(R u1 Z1644 1),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4039,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z998,Z1892,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u65 Z396 65),(R Z4158 u53 53),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1187 u32 32),(R Z2086 u43 43),Z3382⟩,⟨(R Z602 u5 5),Z1431,(R u48 Z2345 48),Z3750⟩,⟨(R u1 Z802 1),Z1701,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3956⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4060 u124 124),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1043,(R u70 Z1941 70),Z2902⟩,⟨Z448,(R u57 (R u27 Z1229 27) 57),(R (R Z2166 u105 105) u122 122),Z3469⟩,⟨(R u6 Z641 6),Z1491,Z2382,Z3868⟩,⟨Z863,Z1733,(R (R Z2748 u113 113) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4004 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z902,Z1803,Z2784⟩,⟨⟨(R u71 Z301 71),Z4111,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R u71 Z1994 71),(R (R Z3208 u94 94) u125 125)⟩,⟨Z527,(R (R (R Z1320 u89 89) u94 94) u122 122),(R (R Z2297 u61 61) u173 173),Z3601⟩,⟨(R u7 Z697 7),(R u96 Z1622 96),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4023,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z972 u148 148),Z1850,Z2811⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4139 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1146 71),Z2038,Z3327⟩,⟨Z565,(R u27 Z1384 27),(R u48 Z2331 48),Z3663⟩,⟨Z739,(R u1 Z1653 1),Z2579,(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z163,Z4044,Z163,Z163⟩,Z1002,(R Z1902 u69 69),Z2859⟩,⟨⟨Z421,(R Z4162 u124 124),Z421,Z421⟩,(R u96 Z1194 96),Z2126,Z3388⟩,⟨Z613,(R (R Z1453 u61 61) u157 157),Z2360,Z3810⟩,⟨(R u65 Z821 65),Z1710,Z2685,Z3962⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4079,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1053 u69 69),(R u70 Z1949 70),Z2909⟩,⟨Z454,(R u57 Z1235 57),(R u123 (R u107 Z2202 107) 123),Z3488⟩,⟨(R u6 Z648 6),(R Z1505 u32 32),(R u48 Z2390 48),Z3898⟩,⟨Z872,Z1743,(R (R Z2752 u113 113) u125 125),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z913 27),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2788⟩,⟨⟨(R u71 Z309 71),(R Z4117 u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,(R u71 Z2002 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z533,(R u27 Z1336 27),(R (R Z2302 u61 61) u173 173),Z3611⟩,⟨(R u7 Z704 7),(R u96 Z1633 96),(R u57 Z2502 57),Z3926⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R (R Z977 u52 52) u148 148),Z1879,Z2815⟩,⟨⟨(R u1 Z370 1),(R Z4150 u124 124),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),(R Z2059 u112 112),Z3353⟩,⟨Z576,Z1391,Z2335,Z3696⟩,⟨(R Z760 u32 32),(R u65 Z1673 65),(R (R Z2588 u113 113) u122 122),Z3944⟩⟩,⟨⟨⟨Z189,Z4049,Z189,Z189⟩,(R (R Z1027 u5 5) u53 53),(R u6 Z1920 6),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z431,(R (R Z4166 u124 124) u127 127),Z431,Z431⟩,Z1202,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3415⟩,⟨Z622,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2365,Z3817⟩,⟨Z845,Z1720,(R (R Z2694 u115 115) u124 124),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4085 u53 53),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1958,(R u57 Z2928 57)⟩,⟨Z463,Z1277,(R u107 Z2214 107),Z3500⟩,⟨(R u70 Z661 70),(R u27 Z1547 27),(R Z2408 u43 43),Z3902⟩,⟨Z878,Z1749,Z2766,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z947 u115 115),Z1835,Z2793⟩,⟨⟨(R u71 Z313 71),Z4121,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),Z2011,(R u96 Z3305 96)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R (R u27 Z1346 27) u59 59) u155 155),Z2317,Z3635⟩,⟨(R u71 Z721 71),(R u96 (R Z1637 u94 94) 96),Z2547,(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z990,Z1884,(R Z2830 u53 53)⟩,⟨⟨(R u1 Z379 1),(R Z4154 u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u57 Z2072 57),Z3375⟩,⟨Z580,Z1415,(R u48 Z2340 48),Z3703⟩,⟨Z792,Z1695,(R Z2593 u122 122),Z3948⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4056,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1035,(R u6 Z1925 6),Z2892⟩,⟨Z440,(R u57 (R u27 Z1220 27) 57),Z2156,Z3427⟩,⟨(R Z630 u69 69),Z1486,(R Z2377 u112 112),Z3824⟩,⟨Z854,Z1725,(R Z2699 u124 124),Z3972⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4089 u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1071 6),(R u7 Z1968 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z472,(R (R Z1291 u58 58) u154 154),(R u107 Z2251 107),Z3521⟩,⟨(R u70 Z674 70),(R u27 Z1553 27),(R u48 Z2437 48),Z3906⟩,⟨Z886,(R Z1772 u43 43),Z2771,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460454 ok2460454)
