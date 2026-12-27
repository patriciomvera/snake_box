import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2313934 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104127639725) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1106053) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 14430134419)) (node (node (lf 647185) (lf 141303419347177) (lf 647185) (lf 647185)) (node (lf 1342104577880981547) (lf 17046757502) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 106115288670369) (lf 8191345281055680184474)) (node (node (lf 87421443301523) (lf 1153061708313116862) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 139650460008506) (lf 35737416605737) (lf 35737416605737)) (lf 127007486189767) (lf 17248755921)) (node (node (lf 6241624093) (lf 3309861) (lf 6241624093) (lf 6241624093)) (lf 8120705081) (lf 6241755205) (lf 1071984270166999206))) (node (node (node (lf 1089541) (lf 62129856897103) (lf 1089541) (lf 1089541)) (node (lf 774711505958748292) (lf 14362386518) (lf 774711505958748292) (lf 774711505958748292)) (lf 11732417495893935505438) (lf 52232641372183)) (node (node (lf 1187857) (lf 6577340466) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 14832853149)) (node (node (lf 252219172996694036) (lf 141304224686273) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 132504104607913) (lf 131954818023496) (lf 132504104607913) (lf 132504104607913)) (lf 43985364631620) (lf 15504023779)) (node (node (lf 6375612447) (lf 3277117) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 5436465223) (lf 132506789388489))) (node (node (node (lf 1368199) (lf 140203907735727) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 17046741118) (lf 11745419427) (lf 11745419427)) (lf 140200551866543) (lf 16711885015)) (node (node (lf 3422773267) (lf 2072701) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 109961363914776) (lf 12684992677) (lf 12684992677)) (lf 5167947843) (lf 12913288357382309134366)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824083) (lf 136354072559706) (lf 12550824083) (lf 12550824083)) (lf 128106595131529) (lf 59380406698020)) (node (node (lf 14966579351) (lf 3162443) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 16040714443) (lf 131407546245323))) (node (node (node (lf 368669) (lf 62129856946225) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 14362402902) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 423388948615282762)) (node (node (lf 1946329107) (lf 1153060608667254972) (lf 1946329107) (lf 1946329107)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 3326223) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416606375) (lf 16913350780) (lf 12416606375) (lf 12416606375)) (lf 129207314784459) (lf 61029808365607)) (node (node (lf 12953329817) (lf 3195235) (lf 12953329817) (lf 12953329817)) (lf 4094124061) (lf 132505178579145) (lf 62129722662957)))) (node (node (node (node (lf 548899) (lf 139104396091597) (lf 548899) (lf 548899)) (node (lf 2751766563) (lf 1187973) (lf 2751766563) (lf 2751766563)) (lf 1135012671898730668) (lf 6241804357)) (node (node (lf 647215) (lf 141303419314385) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 11275477032) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 999919527894007962)) (node (node (lf 118208171548823) (lf 17249067261) (lf 118208171548823) (lf 118208171548823)) (node (lf 91880723694654925561987088) (lf 125357211287616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023044291) (lf 999920078052524192)) (node (node (lf 14832345243) (lf 3309863) (lf 14832345243) (lf 14832345243)) (lf 35737953443865) (lf 13758980293) (lf 1071983720075411622))) (node (node (node (lf 565253) (lf 69826438291535) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (lf 12953575611) (lf 51682885550102)) (node (node (lf 663569) (lf 15168323762) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 1917073) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 16980353181)) (node (node (lf 101715094462613) (lf 17249018049) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497287824) (lf 119861129461846) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 114912455614661) (lf 15772475619)) (node (node (lf 4228112407) (lf 3277119) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 6375989323) (lf 128108474212521))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485263) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 1187975) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751483038) (lf 136903762043033)) (node (node (lf 10403094675) (lf 8389361724) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 126454038577176) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 14967070879)) (node (node (lf 32437673615379) (lf 3326217) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094058517) (lf 15705342052) (lf 4094058517) (lf 4094058517)) (lf 8560226109437932765320) (lf 128108474425541)) (node (node (lf 35736342749213) (lf 3211601) (lf 35736342749213) (lf 35736342749213)) (lf 102816351084699) (lf 8781650092566125297862) (lf 131407411962059))) (node (node (node (lf 1286289) (lf 508967238280806448) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 15301927012) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 423388398255423514)) (node (node (lf 204821) (lf 8523726910) (lf 204821) (lf 204821)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 56630151028807) (lf 14967054545)) (node (node (lf 120409073868947) (lf 3277079) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416508055) (lf 139654083887216) (lf 12416508055) (lf 12416508055)) (lf 129207314768067) (lf 60480052543526)) (node (node (lf 2885984291) (lf 3244397) (lf 2885984291) (lf 2885984291)) (lf 4362575917) (lf 1728595) (lf 68726792429613)))) (node (node (node (node (lf 1597573) (lf 9298240007368016167116) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 11275378728) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 6174687300)) (node (node (lf 1695889) (lf 9445818464107210014896) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 12886089792) (lf 129204361715875) (lf 129204361715875)) (lf 9445602263833815416992) (lf 6241869853)) (node (node (lf 14429708439) (lf 141304358969537) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (lf 8486466154191170060422) (lf 1153042465383121056)) (node (node (lf 12684861589) (lf 3244331) (lf 12684861589) (lf 12684861589)) (lf 11511308769138242289688) (lf 14832771277) (lf 128108608659625))) (node (node (node (lf 1613957) (lf 132507192090855) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 1917061) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12953575599) (lf 118211661586583)) (node (node (lf 1712273) (lf 141303956054201) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 16644186232) (lf 7315365933) (lf 7315365933)) (lf 14161600707) (lf 69825364451415)) (node (node (lf 119309428007063) (lf 3187075) (lf 119309428007063) (lf 119309428007063)) (node (lf 417827) (lf 131955757547606) (lf 417827) (lf 417827)) (lf 119311039013063) (lf 15772442787)) (node (node (lf 10805829787) (lf 3195205) (lf 10805829787) (lf 10805829787)) (lf 279256166205636650) (lf 7449862223) (lf 136904835670185))) (node (node (node (lf 6198790635083801870468) (lf 9372026984762366017742) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 11275395112) (lf 26940786647049) (lf 26940786647049)) (lf 35738356228145) (lf 136903761928345)) (node (node (lf 12013723795) (lf 141304224653501) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 17114587343)) (node (node (lf 10404224882845128286226) (lf 3260685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825508373) (lf 139653278580836) (lf 3825508373) (lf 3825508373)) (lf 1663051) (lf 130307497435301)) (node (node (lf 10625612834976808796176) (lf 3277149) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 846779546229620890) (lf 12396576851988690042896) (lf 1071986469458690250))) (node (node (node (lf 1417349) (lf 141303419363565) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 1917063) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 121510733439179)) (node (node (lf 85771907383428) (lf 69826371108926) (lf 85771907383428) (lf 85771907383428)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (lf 98530627489893313900199942) (lf 14966988961)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (lf 104465954128038) (lf 1679437) (lf 128108608643239)) (node (node (lf 6644097059) (lf 3285391) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 679955) (lf 132507057873125)))) (node (node (node (node (lf 1335443) (lf 9298226494919463764140) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 12885991488) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 6174572564)) (node (node (lf 1433759) (lf 9445818463007429755056) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 14362484822) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 8389369885)) (node (node (lf 13745439023113) (lf 141304224751857) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 119860189937736) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 6778806307)) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 15906611405) (lf 136904835915977))) (node (node (node (lf 319495) (lf 140203907735783) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 16644087928) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 972895731106496662)) (node (node (lf 3422724115) (lf 140754200232120) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 8338874188302428700867) (lf 69825364418639)) (node (node (lf 6789122479188201341064) (lf 3260675) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532083) (lf 125358956118106) (lf 1532083) (lf 1532083)) (lf 128106595147913) (lf 59930162520101)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (lf 279255615845777434) (lf 14966989007) (lf 9150634525732254580904))) (node (node (node (lf 368657) (lf 9372026984762097385646) (lf 368657) (lf 368657)) (node (lf 252227970163589128) (lf 12886007872) (lf 252227970163589128) (lf 252227970163589128)) (lf 292768064666533920) (lf 52233044189259)) (node (node (lf 7748434236364146507923) (lf 140754468831420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 109962437656616) (lf 4228243495) (lf 4228243495)) (lf 8412634141899923931268) (lf 122610245099679)) (node (node (lf 102815008792731) (lf 3211535) (lf 102815008792731) (lf 102815008792731)) (node (lf 30789681315860) (lf 138553901154406) (lf 30789681315860) (lf 30789681315860)) (lf 120410416455883) (lf 1062975421309026468)) (node (node (lf 12953329823) (lf 3244383) (lf 12953329823) (lf 12953329823)) (lf 35738222026797) (lf 14027448521) (lf 1071985919098699946))) (node (node (node (lf 1679533) (lf 132507192074449) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 16644104312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 122610245066907)) (node (node (lf 47830836387863) (lf 140203773386943) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688749) (lf 15704997946) (lf 62125695688749) (lf 62125695688749)) (lf 113812943986883) (lf 14832836769)) (node (node (lf 4093911069) (lf 3277089) (lf 4093911069) (lf 4093911069)) (lf 104465551376534) (lf 7315497035) (lf 131407143526599)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 6107586627) (lf 139104127639781))))) (node (node (node (node (node (lf 286727) (lf 139104396091621) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 139269) (lf 15235113123) (lf 15235113123)) (lf 139101174472877) (lf 14698569923)) (node (node (lf 253959) (lf 132507057856721) (lf 253959) (lf 253959)) (node (lf 1342104577746755618) (lf 10200743953) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 141300197695649) (lf 999920078253867162)) (node (node (lf 10268893331) (lf 140203706269886) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 109964048269376) (lf 62125695672361) (lf 62125695672361)) (lf 127008023060679) (lf 14564335777)) (node (node (lf 10805813403) (lf 3162407) (lf 10805813403) (lf 10805813403)) (lf 3825541145) (lf 7315497029) (lf 8781695141208057757862))) (node (node (node (lf 73733) (lf 62129856897071) (lf 73733) (lf 73733)) (node (lf 1026913085091496068) (lf 14630469637) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 11732696719620923932702) (lf 51682885648454)) (node (node (lf 139273) (lf 1859795) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 15435874321) (lf 3020251173) (lf 3020251173)) (lf 5570650179) (lf 139103053766861)) (node (node (lf 252215324504653832) (lf 17249050817) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 7084346957107568115856) (lf 136352864600136) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 40136872591368) (lf 15772459235)) (node (node (lf 2080595991) (lf 3162431) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 6376005711) (lf 132506789388457))) (node (node (node (lf 1630343) (lf 140203773485287) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 139271) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 14564384921)) (node (node (lf 5570256915) (lf 68726792364093) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 117657945423896) (lf 15906218149) (lf 15906218149)) (lf 55530505150531) (lf 14967070935)) (node (node (lf 7969822190145161560200) (lf 3178761) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825623077) (lf 138553095848026) (lf 3825623077) (lf 3825623077)) (lf 128107668971721) (lf 55531914428452)) (node (node (lf 14966841503) (lf 3195211) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 14966972615) (lf 131407546245291))) (node (node (node (lf 630813) (lf 62129856716849) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 14630469639) (lf 128104447402121) (lf 128104447402121)) (lf 106115691421873) (lf 423388948615282714)) (node (node (lf 172051) (lf 2089087) (lf 172051) (lf 172051)) (node (lf 11879702695) (lf 15704850472) (lf 11879702695) (lf 11879702695)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 102815008776339) (lf 3162391) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416606359) (lf 17047568510) (lf 12416606359) (lf 12416606359)) (lf 120410416439491) (lf 56631493189671)) (node (node (lf 7084274890716363292816) (lf 3342691) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8389107771) (lf 16174948557) (lf 68727060930637)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104396091565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 10200743941) (lf 55528088969251) (lf 55528088969251)) (lf 1135012671898730652) (lf 6241804309)) (node (node (lf 9961593105864873607174) (lf 141303419314353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545760) (lf 1810525)) (node (node (lf 14429659287) (lf 141304359002305) (lf 14429659287) (lf 14429659287)) (node (lf 91882494582086001678942224) (lf 126456722931776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127008023109831) (lf 1153043565163249824)) (node (node (lf 10805813397) (lf 3326247) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 14832738507) (lf 132506789404901))) (node (node (node (lf 1122437) (lf 69826438291503) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 15435874309) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 122610110881991)) (node (node (lf 1187977) (lf 2039929) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 16107044881) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 1135028616763637916)) (node (node (lf 101715631349911) (lf 17248952513) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827363070096) (lf 125358687682646) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 119310502125765) (lf 15504007363)) (node (node (lf 6375596055) (lf 3309887) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 7449731147) (lf 136905372803273))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 10200743943) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 16711885001)) (node (node (lf 12013707411) (lf 68726725247036) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 15704719384) (lf 3288719403) (lf 3288719403)) (lf 6778593349) (lf 14967038159)) (node (node (lf 50029859659795) (lf 3178765) (lf 50029859659795) (lf 50029859659795)) (node (lf 3422855189) (lf 131956697071716) (lf 3422855189) (lf 3422855189)) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 35736342749209) (lf 3244369) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844221098) (lf 1712209) (lf 131407411962027))) (node (node (node (lf 1417361) (lf 62129789599792) (lf 1417361) (lf 1417361)) (node (lf 101716168319113) (lf 15435874311) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389089) (lf 122610379350227)) (node (node (lf 237589) (lf 8523595838) (lf 237589) (lf 237589)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 56630687899719) (lf 17248805081)) (node (node (lf 837756402579759250) (lf 3162395) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819259559) (lf 138555109113976) (lf 12819259559) (lf 12819259559)) (lf 981897982156300482) (lf 56631426072614)) (node (node (lf 3422855203) (lf 3309933) (lf 3422855203) (lf 3422855203)) (lf 4362575901) (lf 712787) (lf 13429734148748914294828)))) (node (node (node (node (lf 1204359) (lf 9298240007368016167084) (lf 1204359) (lf 1204359)) (node (lf 6778331173) (lf 12482723845) (lf 6778331173) (lf 6778331173)) (lf 35738356244527) (lf 6174687252)) (node (node (lf 1302663) (lf 8892402629997261095088) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 13422362641) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 68725718605901)) (node (node (lf 7895918115861830975622) (lf 17249067249) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 138551351017536) (lf 132503030849709) (lf 132503030849709)) (lf 8486466157489772093574) (lf 1859683)) (node (node (lf 14832345237) (lf 3260715) (lf 14832345237) (lf 14832345237)) (lf 12953526441) (lf 15906513101) (lf 136905372803303))) (node (node (node (lf 1105927) (lf 140203907735787) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 16107044869) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12953575583) (lf 122609976533143)) (node (node (lf 1204243) (lf 136904835801273) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 16912449553) (lf 11879686315) (lf 11879686315)) (lf 15235342531) (lf 52232909938719)) (node (node (lf 119309428007061) (lf 3195139) (lf 119309428007061) (lf 119309428007061)) (node (lf 417811) (lf 136353804124246) (lf 417811) (lf 417811)) (lf 128107132035271) (lf 8634112179769926238370)) (node (node (lf 10805829783) (lf 3227973) (lf 10805829783) (lf 10805829783)) (lf 279256166205636634) (lf 4058707078566841499718) (lf 9150666052579048063176))) (node (node (node (lf 7379382255801213173892) (lf 9372026984762366017710) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 252227970163589156) (lf 12482723847) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738356162593) (lf 1117012018962432152)) (node (node (lf 14161207443) (lf 141304224522429) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 17114587295)) (node (node (lf 10404368998033204142098) (lf 3293453) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4093943829) (lf 15705358438) (lf 4093943829) (lf 4093943829)) (lf 1486230763086635074) (lf 1062977070778040516)) (node (node (lf 10805829789) (lf 3342685) (lf 10805829789) (lf 10805829789)) (lf 855786745484361882) (lf 12396716465226540220432) (lf 1071986469458690218))) (node (node (node (lf 1679493) (lf 132507192107217) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 16107044871) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 121510733439131)) (node (node (lf 85772108734596) (lf 141304358887647) (lf 85772108734596) (lf 85772108734596)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (lf 98531217785703672605851654) (lf 17248805025)) (node (node (lf 4093878299) (lf 3178785) (lf 4093878299) (lf 4093878299)) (lf 104465954128022) (lf 5436448843) (lf 131407277777095)) (node (node (lf 6644129827) (lf 3309935) (lf 6644129827) (lf 6644129827)) (lf 8389107757) (lf 6107619411) (lf 139104396091627)))) (node (node (node (node (lf 1597587) (lf 9298240007367613317292) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 13422362629) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 1761367)) (node (node (lf 1695903) (lf 811091) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 14630469649) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 12839492372788972978204)) (node (node (lf 31337759301653) (lf 17249050873) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751766697) (lf 125357748158536) (lf 106114751766697) (lf 106114751766697)) (lf 40136939708425) (lf 6913024067)) (node (node (lf 2214846491) (lf 3309873) (lf 2214846491) (lf 2214846491)) (lf 16711622825) (lf 8707854109071898132676) (lf 136904835915945))) (node (node (node (lf 581639) (lf 132507192058063) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 16912449541) (lf 11745435815) (lf 11745435815)) (lf 12819325103) (lf 999917878962077846)) (node (node (lf 1812127763) (lf 136904768684216) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 92369177608216) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466531) (lf 126458467762266) (lf 1466531) (lf 1466531)) (lf 119311039013061) (lf 55531981545509)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (lf 105016045559987) (lf 16040730831) (lf 9150666052579047833768))) (node (node (node (lf 630801) (lf 9372022478413690945710) (lf 630801) (lf 630801)) (node (lf 252227970163572744) (lf 13422362631) (lf 252227970163572744) (lf 252227970163572744)) (lf 292768064666468384) (lf 52233044189211)) (node (node (lf 1220629) (lf 140754468700348) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (lf 1026930679425286276) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3244303) (lf 120407194837147) (lf 120407194837147)) (node (lf 32988704571412) (lf 139653412798566) (lf 32988704571412) (lf 32988704571412)) (lf 129206509478091) (lf 1062977070777794724)) (node (node (lf 106113677893785) (lf 3277151) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 132505178595529) (lf 1941613))) (node (node (node (lf 918828892453732484) (lf 132507192074417) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 16912449543) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 122610245001371)) (node (node (lf 47830836371475) (lf 140754603065566) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416622121) (lf 131953878499386) (lf 35737416622121) (lf 35737416622121)) (lf 118210990497987) (lf 17248788689)) (node (node (lf 6241394717) (lf 3326241) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 5436448837) (lf 127008828350631)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 6107586579) (lf 130307900350669))))) (node (node (node (node (node (lf 286739) (lf 132507057823949) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1187845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472861) (lf 14698569875)) (node (node (lf 385055) (lf 132507057856689) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 10201735192) (lf 102816082665643) (lf 102816082665643)) (lf 141300197630113) (lf 999920078253801626)) (node (node (lf 118207768879251) (lf 141304359002361) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 117660629778496) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 17248755873)) (node (node (lf 10537361557) (lf 3211559) (lf 10537361557) (lf 10537361557)) (lf 8120639529) (lf 7315628109) (lf 1044962122311188646))) (node (node (node (lf 172037) (lf 69826572574799) (lf 172037) (lf 172037)) (node (lf 1026915284114751620) (lf 14630821978) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 11732696719620923834398) (lf 51682885648406)) (node (node (lf 270353) (lf 1859763) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 15436226662) (lf 7315234859) (lf 7315234859)) (lf 3615931174303144902723) (lf 139103053766813)) (node (node (lf 252219172996694024) (lf 17249018097) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 8855234388183685070992) (lf 138551887888456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 43985364631560) (lf 15369789635)) (node (node (lf 4228112411) (lf 3211583) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 7449747535) (lf 136904835899593))) (node (node (node (lf 1122313) (lf 131407411994831) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 1187847) (lf 15503515811) (lf 15503515811)) (lf 17114325167) (lf 136903762043081)) (node (node (lf 3025491222364862709779) (lf 8389492828) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 15906349229) (lf 119856968712216) (lf 15906349229) (lf 15906349229)) (lf 6778560579) (lf 14967070927)) (node (node (lf 1269787) (lf 3211529) (lf 1269787) (lf 1269787)) (node (lf 3825623061) (lf 139652607492186) (lf 3825623061) (lf 3825623061)) (lf 8560262142083443769540) (lf 59380406452260)) (node (node (lf 8191210140627843104918) (lf 3342667) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 16040714439) (lf 130307900334251))) (node (node (node (lf 630829) (lf 62129789829200) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 14630838362) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421857) (lf 423388948615217178)) (node (node (lf 1946361877) (lf 69826438225983) (lf 1946361877) (lf 1946361877)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 56629748359235) (lf 14967087321)) (node (node (lf 120407194820755) (lf 3211543) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819308711) (lf 136355548954736) (lf 12819308711) (lf 12819308711)) (lf 129206509461699) (lf 61029808136231)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 16174948553) (lf 68727060930605)))) (node (node (node (node (lf 1204357) (lf 139104127590605) (lf 1204357) (lf 1204357)) (node (lf 6778298403) (lf 10201636888) (lf 6778298403) (lf 6778298403)) (lf 1135011022429847708) (lf 5570600981)) (node (node (lf 1302673) (lf 132506789224625) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595480224) (lf 6241869901)) (node (node (lf 10671546515) (lf 141304358969585) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645491191824) (lf 15705047104) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7896134315035445444742) (lf 1153043565163184288)) (node (node (lf 12684894365) (lf 3162411) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 15906480331) (lf 136904835916005))) (node (node (node (lf 1220741) (lf 13503521126143398363182) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 122609976631495)) (node (node (lf 1319057) (lf 141303956185305) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 16107315312) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 1826911)) (node (node (lf 119307817394327) (lf 9482770506747171700928) (lf 119307817394327) (lf 119307817394327)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (lf 128106595147973) (lf 15504007331)) (node (node (lf 6375858207) (lf 3350935) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 6375989319) (lf 136905372803241))) (node (node (node (lf 79791760605864921497911300) (lf 140203773452495) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 10201653272) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260913) (lf 14564270233)) (node (node (lf 14161191059) (lf 68726725247036) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 6778626117) (lf 17114587351)) (node (node (lf 50031738740763) (lf 3195149) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094107685) (lf 136354743648356) (lf 4094107685) (lf 4094107685)) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 35736342732825) (lf 3342673) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221082) (lf 62127843434569) (lf 131407411765419))) (node (node (node (lf 1679505) (lf 62129655382064) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 15436144742) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 122610379350219)) (node (node (lf 86321931657363) (lf 69826371108926) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (lf 56630687883331) (lf 14967054497)) (node (node (lf 981871590655615122) (lf 3195163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819259543) (lf 139654620758136) (lf 12819259543) (lf 12819259543)) (lf 1053955576194228418) (lf 60480052314150)) (node (node (lf 6644080675) (lf 3342701) (lf 6644080675) (lf 6644080675)) (lf 8389140541) (lf 745555) (lf 13429788193594314162220)))) (node (node (node (node (lf 1335431) (lf 8855504637150434525356) (lf 1335431) (lf 1335431)) (node (lf 6778363941) (lf 12483338298) (lf 6778363941) (lf 6778363941)) (lf 35738356244511) (lf 5503483924)) (node (node (lf 1433735) (lf 9445818464107209818288) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 13422960712) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 68725718605853)) (node (node (lf 1253401) (lf 141304358904001) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 139650862661696) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489704943750) (lf 6913040483)) (node (node (lf 14832607389) (lf 3309867) (lf 14832607389) (lf 14832607389)) (lf 12953526425) (lf 14832738501) (lf 132506789404873))) (node (node (node (lf 73735) (lf 132507192090831) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 16107217008) (lf 96218610196643) (lf 96218610196643)) (lf 17114341567) (lf 999917878962176198)) (node (node (lf 1543675923) (lf 140754200363224) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 14161633475) (lf 69825364451407)) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840803) (lf 138552827412566) (lf 3959840803) (lf 3959840803)) (lf 114912455614601) (lf 1876069)) (node (node (lf 12819112095) (lf 3260741) (lf 12819112095) (lf 12819112095)) (lf 279256166205571098) (lf 14027448523) (lf 9150666052579048063144))) (node (node (node (lf 7379454313395251101828) (lf 8855513644349823500462) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 216195324652584968) (lf 12483354682) (lf 216195324652584968) (lf 216195324652584968)) (lf 35738221944865) (lf 1794139)) (node (node (lf 12013756563) (lf 139104127525053) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 10404369013426501156891) (lf 3326221) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 32989107339300) (lf 131956831289446) (lf 32989107339300) (lf 32989107339300)) (lf 1486237360290627659) (lf 1062977070778040484)) (node (node (lf 106113677910169) (lf 3162463) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 114912858317001) (lf 1071986469458493610))) (node (node (node (lf 1417373) (lf 132507192107185) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 16107233392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 121510733373595)) (node (node (lf 1237015) (lf 141304358887615) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217821735768226848774) (lf 14832836817)) (node (node (lf 6241361947) (lf 3211553) (lf 6241361947) (lf 6241361947)) (lf 101167016493206) (lf 5167996997) (lf 131407277777063)) (node (node (lf 3615787041520735256611) (lf 3342703) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8389107741) (lf 5839151171) (lf 132507057873101)))) (node (node (node (node (lf 1597603) (lf 1957999) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 13422862408) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 52232641470535)) (node (node (lf 1695919) (lf 811059) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 14630920282) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 14832853197)) (node (node (lf 18143619768329) (lf 141304224751809) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 126457259802696) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453641) (lf 6913024035)) (node (node (lf 2214846487) (lf 3227961) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 1695823) (lf 128108608430249))) (node (node (node (lf 1122439) (lf 132507192058031) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 16912523388) (lf 127005338443943) (lf 127005338443943)) (lf 12819325087) (lf 999917328870719638)) (node (node (lf 3422740499) (lf 1153058409375531192) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 102264782405656) (lf 12685025453) (lf 12685025453)) (lf 4899512387) (lf 12913148743045081579550)) (node (node (lf 7969822190145161576596) (lf 3293443) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466515) (lf 15705260122) (lf 1466515) (lf 1466515)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 13893198023) (lf 9150666052578913616040))) (node (node (node (lf 237573) (lf 1974385) (lf 237573) (lf 237573)) (node (lf 128104447402149) (lf 13422878792) (lf 128104447402149) (lf 128104447402149)) (lf 292768064398032928) (lf 51133398278171)) (node (node (lf 1677893651) (lf 1153060608667254972) (lf 1677893651) (lf 1677893651)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 1026932878448541828) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3260687) (lf 102814874558611) (lf 102814874558611)) (node (lf 32989107224596) (lf 16108044400) (lf 32989107224596) (lf 32989107224596)) (lf 120410282221763) (lf 1892455)) (node (node (lf 10805813401) (lf 3318163) (lf 10805813401) (lf 10805813401)) (lf 68723839311931) (lf 16174948559) (lf 68727060930661))) (node (node (node (lf 253969) (lf 141303419363537) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 16912539772) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 120410684874907)) (node (node (lf 10256524826167014998022) (lf 140754603065534) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695688745) (lf 136351925076026) (lf 62125695688745) (lf 62125695688745)) (lf 127007083520195) (lf 14832771233)) (node (node (lf 4093878293) (lf 3178789) (lf 4093878293) (lf 4093878293)) (lf 4362543145) (lf 6241787981) (lf 131407143297191)) (node (node (lf 12013854883) (lf 1105925) (lf 12013854883) (lf 12013854883)) (lf 139101174472891) (lf 14698602707) (lf 130307900350637))))) (node (node (node (node (node (lf 548883) (lf 132507057823917) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 864795044787617948) (lf 981902380672499858)) (node (node (lf 647199) (lf 132507057660081) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 11274616849) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 990912328639266970)) (node (node (lf 10671562903) (lf 141304359002353) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446953) (lf 119859653066816) (lf 62126769446953) (lf 62126769446953)) (lf 127007486173379) (lf 1153043565163249872)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (lf 8120639513) (lf 14027432139) (lf 1071984270166769830))) (node (node (node (lf 303109) (lf 69826572574767) (lf 303109) (lf 303109)) (node (lf 1026915284316102788) (lf 15301640197) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 11732696719070832476190) (lf 47834259308566)) (node (node (lf 401425) (lf 1728691) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 1916945) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 16980353229)) (node (node (lf 252219172996677640) (lf 141303956250817) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 8855301943827497320592) (lf 139651399532616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 43985364615176) (lf 15369789603)) (node (node (lf 6375596059) (lf 3244351) (lf 6375596059) (lf 6375596059)) (lf 1116998273120665752) (lf 5302214727) (lf 136904835899561))) (node (node (node (lf 40134926082057) (lf 131407411994799) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503581351) (lf 1105937) (lf 15503581351) (lf 15503581351)) (lf 17114325151) (lf 119311441666201)) (node (node (lf 10134659219) (lf 8389492796) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 125354526933016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5167980613) (lf 17114587355)) (node (node (lf 50031738724379) (lf 3227913) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094058533) (lf 126459138850916) (lf 4094058533) (lf 4094058533)) (lf 7969930299079227113608) (lf 130307766132963)) (node (node (lf 1318945) (lf 3178833) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 16040845519) (lf 130307900137643))) (node (node (node (lf 9887797121271134814212) (lf 62129789829168) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 15301640199) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744829) (lf 414381199000682522)) (node (node (lf 1946361877) (lf 8523726942) (lf 1946361877) (lf 1946361877)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 47834058006599) (lf 17248805085)) (node (node (lf 120409073901723) (lf 3227927) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308695) (lf 138554572243056) (lf 12819308695) (lf 12819308695)) (lf 129207314800843) (lf 60480052543558)) (node (node (lf 2617548835) (lf 3195245) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 8855378520966094717072) (lf 68726792429645)))) (node (node (node (node (lf 1335429) (lf 139104127590573) (lf 1335429) (lf 1335429)) (node (lf 3020234789) (lf 11274616837) (lf 3020234789) (lf 3020234789)) (lf 1135012671898615964) (lf 6241689621)) (node (node (lf 1433745) (lf 9445818464107210014928) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 12885426193) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933327044768) (lf 8389369947)) (node (node (lf 14429642899) (lf 17249067257) (lf 14429642899) (lf 14429642899)) (node (lf 91882494649641645356941328) (lf 131954281152576) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8486430125394151096454) (lf 1153043564894748832)) (node (node (lf 14832378013) (lf 3195179) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 14027432133) (lf 128108608659657))) (node (node (node (lf 1351813) (lf 13503584176538181550126) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 1916933) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117051) (lf 122609976631447)) (node (node (lf 1450129) (lf 141303956185273) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 16643981329) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 52232909938767)) (node (node (lf 101715094462601) (lf 3162371) (lf 101715094462601) (lf 101715094462601)) (node (lf 483379) (lf 15705227350) (lf 483379) (lf 483379)) (lf 110514274869385) (lf 15772442819)) (node (node (lf 3468267126628559306774) (lf 3178821) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 2287666513556575436826) (lf 7449731143) (lf 132506789159081))) (node (node (node (lf 110512261243017) (lf 140203773452463) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 11274616839) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260897) (lf 16711884953)) (node (node (lf 10403111059) (lf 141304224653533) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 97926681079912863791333380) (lf 14967038111)) (node (node (lf 50031738707987) (lf 3244301) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094107669) (lf 138553766936676) (lf 4094107669) (lf 4094107669)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 10625473221738958618640) (lf 3195229) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 62127843418185) (lf 129207851638955))) (node (node (node (lf 1286277) (lf 132507192107241) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 1916935) (lf 101716705222793) (lf 101716705222793)) (lf 106115691323553) (lf 122610379350171)) (node (node (lf 83572884127876) (lf 69826371108926) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 56630687948871) (lf 17248805073)) (node (node (lf 1286173) (lf 3244315) (lf 1286173) (lf 1286173)) (node (lf 12819161239) (lf 139654889193596) (lf 12819161239) (lf 12819161239)) (lf 1053962173398221003) (lf 128108608643271)) (node (node (lf 3422871587) (lf 3162479) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 680003) (lf 13429788191944442740780)))) (node (node (node (node (lf 1597575) (lf 9298240007368015970476) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 12885426181) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956091) (lf 50583038361620)) (node (node (lf 1695879) (lf 9445818464106941382832) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 14362001425) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 8389369933)) (node (node (lf 18143619768341) (lf 17249067201) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 117661166649416) (lf 132503030849705) (lf 132503030849705)) (lf 1646665) (lf 6778806339)) (node (node (lf 8117414157133615939732) (lf 3178801) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711688377) (lf 15906480325) (lf 132506789404841))) (node (node (node (lf 188423) (lf 132507192090799) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 16643981317) (lf 11342766243) (lf 11342766243)) (lf 140200686117039) (lf 999917878962176150)) (node (node (lf 1812111379) (lf 140754200363192) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 15235375299) (lf 69825364451359)) (node (node (lf 119309428072601) (lf 3227907) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959840787) (lf 139652339056726) (lf 3959840787) (lf 3959840787)) (lf 128107668906183) (lf 59930162520133)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (lf 270248416591036442) (lf 14027448519) (lf 8855486620552901755048))) (node (node (node (lf 237585) (lf 9372026984762365821102) (lf 237585) (lf 237585)) (node (lf 252224121671548936) (lf 12885426183) (lf 252224121671548936) (lf 252224121671548936)) (lf 292768064666533936) (lf 52233044189267)) (node (node (lf 14161240211) (lf 140754468831452) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 105564391079976) (lf 7449468971) (lf 7449468971)) (lf 918844288368394372) (lf 140202699612375)) (node (node (lf 87421711769747) (lf 3162383) (lf 87421711769747) (lf 87421711769747)) (node (lf 32989107339284) (lf 136354877866086) (lf 32989107339284) (lf 32989107339284)) (lf 113813212455107) (lf 1044961022799544484)) (node (node (lf 10805829785) (lf 3211615) (lf 10805829785) (lf 10805829785)) (lf 4362575931) (lf 14027448525) (lf 1062978719843958954))) (node (node (node (lf 1679517) (lf 141303419363561) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 16643981319) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 122610245066955)) (node (node (lf 47830433718291) (lf 141304358756543) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (lf 98531217821735768159698950) (lf 17248788697)) (node (node (lf 2214830101) (lf 3244321) (lf 2214830101) (lf 2214830101)) (lf 104465954029718) (lf 6241755211) (lf 128108608413863)) (node (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 5839151123) (lf 132507057873069)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574823) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 14362001413) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 47834326425623)) (node (node (lf 927837191354318982) (lf 679987) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 15301640209) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 16980353243)) (node (node (lf 18143619751945) (lf 17249050865) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 15705112648) (lf 132504104607917) (lf 132504104607917)) (lf 44535120437257) (lf 13060754226330580041762)) (node (node (lf 4228128799) (lf 3277113) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 5436465227) (lf 136905372803301))) (node (node (node (lf 1237127) (lf 140203907735759) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 17046683653) (lf 15503532199) (lf 15503532199)) (lf 17114325179) (lf 14564384969)) (node (node (lf 5570224147) (lf 1153058409375531192) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 105563317338136) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 12913288357382577569822)) (node (node (lf 7969822186296669536392) (lf 3326211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824099) (lf 131956025983066) (lf 12550824099) (lf 12550824099)) (lf 128107668906181) (lf 59380406698052)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 14966972619) (lf 131407546245347))) (node (node (node (lf 630789) (lf 62129856946257) (lf 630789) (lf 630789)) (node (lf 128104984289447) (lf 14362001415) (lf 128104984289447) (lf 128104984289447)) (lf 292766964886405152) (lf 52232909905947)) (node (node (lf 1677893651) (lf 139104060407996) (lf 1677893651) (lf 1677893651)) (node (lf 4058562945784431853606) (lf 125355600674856) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1026932878649892996) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3293455) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308723) (lf 16644915320) (lf 12819308723) (lf 12819308723)) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 12953329821) (lf 3342687) (lf 12953329821) (lf 12953329821)) (lf 4094124077) (lf 14027432137) (lf 62129722662989))) (node (node (node (lf 385041) (lf 132507191877809) (lf 385041) (lf 385041)) (node (lf 1342097980676988962) (lf 17046683655) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197728417) (lf 999920078253867210)) (node (node (lf 10256777031044682629126) (lf 140754602934462) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62126769446959) (lf 138550948364346) (lf 62126769446959) (lf 62126769446959)) (lf 118211393167559) (lf 17248788641)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (lf 4362543129) (lf 7315529805) (lf 1071984270166999238)) (node (node (lf 15235080355) (lf 1089543) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 14430134467) (lf 139104127639757))))))
set_option maxRecDepth 524288 in
private def p2313934 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35d60348a09019a03c26b9c43f080d35c605880af10661fcc44a4d6f860e219a6b6c6c70e1935ae2f586109ad320743b34d67815e02ac6b2c39b1a1d358e302816a9ac3207447d4d5f87360dd26aec5eb0c25356e05780ab06f6343a6acc2450f11355e12287849aab1a7c46d4d538ada1a226a8c90711ad353e275876a9a9b02bc055823f04e1352e12684569a93132439f4d478d5a19fa6a2c91f11ad350e2fb8d41866e228269fc7db11bd34f62f785f1172934ee5228a050142037c0738b949a7319142658a94976f07340728120926727ec4994935926a13145db4ba39746022a69bc0af015a0e0468d8a909a6b03941ab4d3381d23112698c275103a08a43b44d2f870234b619783d706a934ae11f83789a531ab43414d279296019a692c6ad0e19348e2f58d1c973b0ccc498c9311739348620883d50919347e27586229a3b03a43094d1b886a123a68cc3ed1191345e07483569a2b132c39f4c418bfa31024f9c08b105a257c4ee89f29a2727e44e0440b8952162426e4409881601d42044c938bc6324a688c3931a1f08fc13c4c1d880a3072686c5930b1e1d4a685c83d04861e02684c39306e134166828d078d4e203446b4d05987a3402681c1df0d521c2a680c8d711b21aa460e4cff97a615aa666c50b199933f62cc807b0d52206267dc59509ad33e62ff85090efe18f441e883b0222027a67bc641165533d62ca84dc99e720f444b4cf1815a02c454c86410e1d33ae673880d101e33aa677c7210ead33b6673880b101233ae5d7807b19d3101446d4ce791ae23642018bae99cb0e0c671c047024d14c631b85310c792ebe3528bae99c310d447f4cdf873e07840a04cdd8c9a1c3a66dc5010efd31a60c7859918d13366190848899af0c5c44b4cd591320b9c4474cd3846e0dd2668c8a706e5333e36584ff0c75333641d877e99971f6c3a94cc9848a0dd2663c6f302813316160807a99870e7445c4cc18e521dfa65fc22906e932f61ce8be4997720cc5ec4cb9811610844ae89f1135132de114876c996b172c3864cb38bae166a5d2cba5139d32c6275876698df1c8c4544c2798de28dc1c38027004a309c1ac4caf8e461fc43aa4c718b4631c24eac9f913a932b618a848692c3277c4a0c08b12822582655c3e3076532a66038a1298df31246374ca7914a1f4a636c5fd18d932965158c95144d328e3208ca186f622e264fc89f0c2931be50f8641143e03d4014802518dd32760b483d29937201403d4c998fe2224a64bc82911cd325601480271821324e4028898992320246344c8f89d6323640f8c8b8e2a1d9a644c7150ed5321e38a881f0ed132162148c4c990708fc3c04bc586722f12640c30704b531fe2e2889698fb1b7c63dc84d11f531e6281877e98ef190445c4c7585de027a639c4e10ecd31c62d288e698df18544c985e9144631b6361863698d713842914c69901601ea633c81f11d131963d588b498c7140c31d496b93f225aa630c8eb0b6223a262fc3d511b53176045815312b225b64fd896c98b71f745f44c59882223aa62bc3d506b9315631185af11cd314e41288e698a30c842474c4f8d8a159c3424c4d86720dca625c82711d1312601480251889311e2ee8894988b17ac30a4c4387ba2322620c6d50ace1a2261fc3fd177d30f6407807a98771e6c61cc3a1116d30de35688e6986b20e447e4c338c8230c649488b4985f190448786cd0e1e18dc31d85ff0b6e22d4299850e932700a40128992985b1ab44754c2b8d9a18da613c89f184d30a636c863c984f00a40128614984b0f5c1d84c238ad21a22610c6a900f5307e3208bf0983b100c03d4c1b923a22e260cc91f182f200c46c4c158dae18f249dc93b02a5304e274876698231c543a14c0f867a0cec00f498793ee261a606c91d18170e5c45b4c09940a27f421e843b013d301e1978c05804e00941ac4c03872e22e2600c78d11692ffe3fc88d897fb13bc31185b10ecd2fee281878497f3256c4dec9f713792fd60458bf512b12fde2f986af09de188a5fac935131e09fa4c9c5ed0c2924ee4b8893b132609fa5f9c79317e3249445a4bef93e2264a5f6c32f07c60d525f5c4cb0e852fa638a874097cf243c5f2c64f11712f4e2c58bd297c71d5c3aa8597100e01ea5f0c7570eaa165c26b4bdb8b8a2f6a5efc84f0b8a027a5eec2950fb12f6e179809e97b3243447d4bd78b1a0ae403d4bd5851e0f4a5e9c58d11ad2f4645383c30d052f3e39388a8979b20fc48388fa979705641e64bc9840e1d625e3c1690d052f1621f83cc9787132c3084bc1887e240a5dfc33907992ef6071835697771ca44544bb9906623f25dbc93300152ed6071861297671d643a987a704412ec611483789727002c10a8b92975f1a8c03d4bad88022e3a5d5c7d30fb20b142c6807a975310fc1e54ba786720f2a4a6c067039e25345d2c9fb12e92e8e4ac8ba180ce24d44a64b9f9262038c5cec92f00152e6e39785690fad2e663978731003d2e5e0758b9580162e4e033892f13f2252a5c8c95713f2271a5c7c8010ffe01ea5c6c5670db619fa5c5c8a516e92e263ee8b8787da231a5c2c5030c692e0e27c856309712e06005808b126627ec4ac4b7f92b2022a5bec4ad09521f425bdc39902812de611c878496ef042c31c4b75847e1e125b9c16b001a01ea5b8c02d019206140b5808d00f5) (ReplayFast.packedGroup 6 0x326e1e983cb030e2eaa409c807193520464088079102526e64fc89b89d3308fc1b84e97848a0de274ac07700ea2052749c67f058a061c5e9807a9d2313ac3144e8f8d7623aa6abc72d1aad35ee19c88a907960f4421e8d7a9d1b14342db85c511253a2e21e8bda98431a9c6104e898b42188a743c07700f2101a742c1c308913a0e219810706e53a0657c83dd16192f865f08e7f80621d5a73ec7151a2939ee2f688a09cf31fcc5714e7784361d5263ac04118e939d621f8e449ce7210422088fc9ce31eb4737c39b116d39b62658b1e9cd72104731c44511f935c63228c64985f24346b88e63107e2104419883914e2027c37088ff036a06fc6174e698f3e1d6a733c44711fd39962fe86829cc7243436688fa9ae324346b84e61888e1b8447f4e5f837e18f272ec6830d0a12d42b64e5b8e2a2d4a4abc9f912ad3966254856c9caf210c5e04df1954a169c55a8aa11c361a2c2f5861109962a5446287dd155a1e546f849ef93f227ba72ac3950271394e19783549ca310fc1bc4e4f920a23ea726c7db1c970c1c4364de3816202ac27084eb1bc5392638a8dde9c8f1fc45544e4586720de264cc0b1015e20c464c4e379c3623541d6869f156a17ac3458e45125238da722c0b1015a1c3c3278dae9c870f244544e418bd62f0a71fc6210a4938f61b388b89c77244445c4e39860e117270dce1b15312e66047806b141229245cc4e379a322a4271ac0b1015e1f6c5548831112938ce38987669c63006c0678d529c5f1f3c1e94e2d903e38ae5528e298e522aa25ccc20317320a62713c08d00d2387a6f0c7f91bc1386e1d6869f1c3538961c98490981f28245248c0e9c47023403483391c3f0cf40b54e1b9c361a2c55a86f71c3d388642188fa9c3f02bc0568dcd151a232468c83d5152210a42464e1d8e2a1f7468a4e1b875a235434585a70bfa18dc0878ab5141229246e68aa9151a2e6470cc339115138063ed8da1903a1f4a6bec4cb0c31233e06783cc8b4f1a7c1d6c8d5016202b4034806d0d162a742d386ab0e1e247c700892311a6233c5568ab915220eb454c8d7d11d20244036881f1b522a942b584b51b41385e10983589c2b02bc05684111bb5384e09d8a849be302c405787db1be2224a6d4c81d1b51384611c87809c1f207c3b34e0d903a23a2705c78d0f0138265488c4315192efe2088417177d381e2f98d1e875b1ac42f983ac9b83042c5424d7d882235f26d0c5090c6935f60468069082e2a3419c83cd02da35f40678636875b368433188eb065a051420883ad1b81381605880ad0e1d380e48d88b49c03242438745a7953a169c54c868b0c862a142f68d1c9bff12ec3084dfd882e23a26fdc4eb1915374e3fc8aa88b4f169c558864f12b62a126a1c019003a181a4adc68b1a45169e54e85f30dee2354034806d0d16169c35886af0d662ae435588fb11fe379c208843f12b634de1bd8d3692b72a34548881d148a02845028d5d0c2237a45528dd315421c5426584cd098a22846a18769152a0cd4326800b150a24dc69d89f707b2256c22b82cd0115374e047806b00d202446e988550ff2101c46c4df98f4222626fbc7910ea537d64ad808a9b2b1f6c462495989d6189a2d3ca9d0be62914050868b0b4e2ae433088e711d6188c31282dd0b5e06a424e808b12b227ec4e186110aea154a4e0c78b0ea5252e07a81388b4f2a742f986f711aa02b4055868b0c46189407a85a71aba184406d84bb1b2a193409c8a95099613ac28c8aa1154a1c8447d88ff103a374c556886b10ca1f6c46c875308c21e4454883071511169e54e85f30c460284502868b156a231446486610cc615e40b982b10b4e1274033894b13f227042a94df3811625744f8896901f937c64188aa89bdf1e8c5444ded893a154a6f5c81d1129365e5048a491b2d37a64218aa89ab70e3c6ad8a889bcf242c6704de5803605a46a94de38a8e2a526f0c8a70ad22e6c1e486889bbf1f7439f4ddd81ea18a26edc397091d376621f88fc9baf1f6c6e988949bab1e543d08aa50e2a2a826e9c833155137463ee88c49b9f21643e84dcd87c623226e5c3dd1519365e0878d969b9310a45464dc7815e02b44858d1a9b8b0cec4544bdd8e622f726b4c4e11ad135e61098be891ab35e436688d49b87084c3a14bbf977e2a326e0c3cd151936fe40e88e69b7b0ce414b4dbb8fb61cfa5fccbf9011536e628187990c8a15326dbc645117536d607483589b67207c4734db184260d526d6c4cb0e89235655c8d790d862a742f686e511aa2a443458dad1b5f34745424dad815a02ac6d5c10b072a05026d0c6611142239c2a88713103a1f4455448d59af21b0c54e85ed0dce3684356868b016202bc331866111ce23ac0a28551103a104420b8a8d06720f3446a8895155a36a640f8aa51552369e39487d09b4b036c30b4da3821605026d0cd7900da01a436186aa9b3f1c8c5544d9d8032006c3994d9b8bd6347a6ccc0b101560244524806d1412145426e85489ae335c45544d9797322aa26cac0e91509364e39088a89b2302b4055837b071a363e0a08a849b1b0f544644d8b84260d726c4c2131821361e18382589b0b17ac35686249af32a64356868b0dca35e46c1c0f51b0317ac3124d79815a02ac6918a851af204ea6bfcd23150935f604680691af7035c0b64d7981b635726bbc0f50c49)) (q (ReplayFast.packedGroup 6 0x22d25fcc03b083a239c2d78bf909e534065c78d009edf16744ab4f6d953a005c009801513c13dae267800b136d26be25085a10c26184407185190af626ba7b4c65119853d9e19788a09ecb0e8c45c4f519ea205427b1c4c509e53d861ce88b69ebf235c46d8405171d26be26789af137224c438e84f29ebb10746f94f5b867609227accbd30972165c2ca88d69eaf13343084f558e2a22827a9c7170aa53d464b68b7e9e9f17cc3124f4d87020e1456b4f4b87ae29f27a4c2870fa93d1e36f86e1002d3d162dc85c30a993d0e79784b30c713d0614a8c9a9e7f06f40b64f3d871e011c12d4f3b85da0bc41024f3984861e2279bc2951dce1f4a79acee70fa13cce04e85bf0fb229c414b4f318f2a1dfa797c043007e18e2796c5c30a293cae0de816a9e433c845ae4e7f805e39fa794c87711021f42793c1c102253c96395877e9e4702ac02a4f218fba2d2278fc72f0e62007a78ec10f06e53c6e19282bf05661f4a78cc03f00820dda78ac07702d53af602180410f11206e3e88a711035341652481fb06e133e63e9875914db07e45364c3f84262fb2540c39d158d29f6197837d1b6129e62b484b894eb1e9445d4a718fa20ae43ec4a6d856a0882534c21117d129963958cf894c3248c682401f946a007a52aca2114a9294650c8a50949b28f45264a4994722922523ca41148d27f651889fc93f728744fd49f9941a27e24fbca2d13ed27c651489f093cf28444f349e3942a278a4f0ca2513c129762148c3e813f282404f49dd941227724e7ca07139d00f6015803c806727fc01949ad804226b252cc02f1d7928061708f1480ab00ac02a405180560142029c02b00a5012e051804a8093028c024404d81460132025c0350095012601a8048809b00d4026409f9402027a00bc017013d005600a809e8027004c04f401f94ea007a52aca61003d294652c801e949b29f400f4a4994f2007a523ca81003d27f6538801e93f7297400f49f9949a007a4fbca6d003d27c6534801e93cf294400f49e394aa007a4f0ca65003d2776524801e939f291c00f4095812a007a049c093003d010e021801e8083010400f403d807a007a019c033003d26b64fe801e812f025c00f403f807e007a033c9ad00cd002e4d6800a92f726b44bd498b935a262a4a4c9ad1291022e4ee808a927b277449e495193e2254249fc9f1127d24e64f88938936b27c44da493793ee24da4cec9f7133925fe4fb897e92cf27dc4b3494793ee251a38fc9fb0e3d270e4fd89e6934727ec4e7498f93f6270a4c6c9fb131d260e4fc89a292c727e44c6495f93f2260a4aec9f912c51c7e4f0871e92ab278c38f408b92be022a4a8c95d0115019e4aa8066929f253c033493f92a2019a005c93f001524f649e800a927324e40054937926e002a67cc01719f131a60568c689d1b010c7464e318c0a38c26f2c6051bc933b64908cec925f009c4974eeb8e463baa5dbc37f176d3a2e0218e8a98731e9c61c4e9786763a5a741c3951d05342e3968d0a9a07248c6814bdf80862f7a186c0a706190c2e053830a861f029c18741d1814a07420e7c0a5039d0c260538308842f009c10b40ff806e03fa07ec03701f908c601c8230846700e411944f1807613c227bc03b09ed13d601d84f489e700ec27944cf8052133a2e8c0a90ba1012e011804a8093008c02445d38152174a026c02300993af615a8ebc9e2b02bc78a4c998f16326267dc03119f5359e3cd8d6699eb00c467a451580861452286c0430a19144602185108a27010c289450f8086143a26dc03109b5015601e80548bcf02c42f340ef805a03ba078c02d01e10c960578324864702bc1914329815e0ca2195c0af0655078e05681e280a300f40284053807a014a5edc04317b5044e01f811289af00c426b40f3805a03ca193c0af064d089e01782268493010412444dd8062137226cc03109b1137e01884de844b00bc1124223805e088a110c02f04413afe0168ebe9cb3162472c440b8062102a78bc7a7117524be38a871b0e3a002c10b892f13f225f278ac2b3064d3c4e19c8e989e2301e42074f0f809e0502786c5670cfd3c2e28587889e131c3438381e10ca53c1e0ef84909e0b1fcc46c4f038ace1f420edc1db09213c062e385b9112d3bfe44885bb11313bf62b38729108a1f4277dc04f0a993be62b385c89def1ab43844ef58c7e18d2779c04f02853bc611484e10f093bbe3e187549ddb060c2454eeb8ff61f442c487529dd306f41e64c6991b231a446d4ee78fea1fdc03d4ee58fb6219a771cb8f11b13b8614683ca9dbf05fc464495792ae022a76ec2b905313a7e2758e9e9db716543ac4ed98d9a23fa76bc2af06a93b561fa88c89da703941fa83569da305fc1ab495380ce27744a94ecf8d623b362f986229d97226c39f4ec9914e0f32763c7db0eb11c0e38188989d8b077c24649339266002a653cca7079526ce4fb89b29d67081c7594ec3939226c64fd89b09d830ff446c4ebf819206140784ebd83f2089275dc04f02713ae60fe81fb07953ade42189029d6b20744814eb38fb61d6a5c8cb9101153ac614a83ca9d5f081c1aa4ead89a21d4a467c341119d3aae36b89029d5317f44544e9f9d3e1d9a753c7ad116d3a963d388b69d470f544634db78f6236da750c7b111753a7e44d86269d3b0c843d7892b0bca225a74dc4d50ea5) (ReplayFast.packedGroup 6 0x136289dd041115144e62758520a267251c4a74edb8e463b6c899513786b2186489ac207203144ce39187590eaa21dc3d0913196fa135a897c5ed0c2144b6271911aa257257449884e3017d109604589ab084944a638a8b5aa1a343440e7512783e609fa892c65b0765448e3288a74a0e7254c4ca83e3065e41ca890d10d0efd447e3aa87590f4a135a88ec7ab117542061c18d16a0e72fb48399080a23717d4311511986061f944335117804a009c1ad5115814e21aa80bc27d103a209c13f899512a62a9c80b8aa2a227254c109911193d61faa887c78d11754436270910b8bd6188a884c79918f1441e3288799220b0e7445d5103a1762c32880c33d0676294287fc645170943f61c18d351f322e8287dc41721f30f5c7c450f7816e0ee287acf2b0d0d43ce6088b4ea1e316f42b650d3a1a619fa877c7f10ea543b649990a0a1d71d64874ca6d0fad439e5368754a1cb1814871c33d115143863c5872110061d5286fc33b21bb1cc445450db808e339409280dd01fd2f3e19d8bcea1b3435c45045778cc615dc33450d7883e10746fa89bd12ce428405f862509c212847ae877f09e6001428b871f0e6a1ef286ac0470a45434e0de8686a1a325444bc509f808e427a867c33d067615a452850cd848e1e22865c0f50245432607b89330bea22842508622a18f09041b850c58ebe2fe2861cb4719822d2285cc32f2171420684083b6a1831e3c63c4cd1821633447d750bf8e321c5c2c28b9498bb0cbc1ab83b30762038c0d38c5ca16f428485b857d174142f620e841f21423d7482e8df512a22e8400489bd13b61af42f586271142184438e84c709e542ee3fc88dea1730f8476850b791ca428443290b58b0a2e82859c525152542c61048358a15f1fe43ac4d35865e0f8469a50ad800e1c7a855cacf215317f47d74003800609fa853c3851fed429613f83b8a1470f9446382a507613dfe4138f7ea143107c20e8b7ea13f31c42d78524a13b1fa4534509b8766196c4755099958e2cac58d903d168d068e0d180bb02a5425e1678258a12b06a40cf8124a0e70694839509385aa09fa848c0170026423e00a89e6a11b0054524508b83d20a8c13f508992ba03f205fc6290c4602fc07e5087816a17dc31250858f3e302a841c7230eb14206104827ea0ff00940118c27024541f6085813ea0f7149c54950799ca63e6483bc209172941d62fb80bb0c4941ce1978f9906ae24fc05b897102a541c64ab8dcd0d2e1a647cc8d26917b1eac45e4c558d723152837c5af0c4541b635c8c96a0d70e1419783e31b9a231c7e58e531fee0d5c2c2820901c6349c4b5896302a641a613f83b6a0bb255c82e8b7ea0cf1ca43c4506581ce049a831c8db11b2203c5d750618996148a82fc71517d5417669384c11265416e4c78b7e926b41644508743066a24d282cc7190e2e24ca82bc719046541566ae90538b021852810c5b10bd61aec45087190e2e4082828c5ef0be224ca827c2f7091d41363918754a09707ec14b4f5d883e3d72824c5fd0c923eba7c6cf8d1815411e07580e31a4e253c49889470456012c12b50458d1637fa821c5eb166d410619d833d148d40f6085903ca07f17f481d82450c7a1b547f8503d8c8e140c31c503b848a142c7f85039a00a339c5c78b5ea06f25046fa89bf12ce03f407184f3206b132c30a5033806a00e412b50318146029c12d502f828a1a0a816c6471f5d40ae265861111362faa814c2d105b6094a813c9ff148a33ac5335025940e02846758a9ea047126c4505021927224dc4b88df502a60b5c1dc501f8c2618647e284cd1a4d407646e868307aa406e0a283b2976b17c45da44c18bde1304308501989761d6280bc7290fa540563228f70a027207c585501196123f0c3cf881f161d403e6e98aa0a01b03a46be500b8f4a22d2804c759200f1c8c51850058d4a33a2801ca211eca2832800c5fd1d253ffe5148ffd8ff228c27fdc6511ee13fe6398828b0fa53fde19783e11feb03ac1ab4ff3836e12327f8c017002601027f7c04704b13e963ab875303ee3e927f6c96d131a09fc1db8feb816e054a7f4c98d16fd3f8639087f11fc13f9e39187fd0eb13f9602385269fc71c847f0c78b0ea93ede10987151af220ac7db4fdf8426394a7eec2130e893f6e5b3881f16b13f661cb848a98bb0b5c62e4e9391b6235c74986829a033d7c35186a51a013f5e2df8e589fab207461b4f7b8bda1844331866111d6239c0a685750b563dea7e9c68d1ead3f46418877e9f9f12ec30a4fcd8ff22d8a7e5c3851f330cbc7cc4fc986b23f1e44d860d0e853f162f785f112613d963248f649f872c243c68b0a9f83042c09e4fbf95763ef63248cc29f7717ec49b4fb9882e23aa7dbc74316fe160c5d04fb58fda3ece03389ec9f632a8c5358ba29f5f042c31b4fad8bf222827d5c22d04562e027d4c2070eb53e9e3ab87531f4b0b0c1104fa39006223a7d0cae71f122d927cfc30708ad3e761ca8f9b82160dca7ccc3df1f2f083c1aa4f9584b609640f382329f270c1c4354f9186ae0f544704f8f8976081c6774f8d8f3e1e345b38db316b13e2e3cf87549f130c1c1be84569f0f0e8c45f4f858b8a14327c1c7210f1a1dfa7c0c7210ea53dfe17e886a9efb107c7bdc41d17453de63c988b69eef22e41cb839d157d3dd607a83729ee7053c5ca4f718f32))) (q (q (ReplayFast.packedGroup 6 0x12842798bf9137e028c053898b1f2925561c1844b065e301469a88eb11ce107c20e881d103e20948818955218a299c54f90a11bea255c074896712e60d640e882090242414407f90ad114143168b2908121820f545ff8b5292ab0e0c69a832f180a3e644aa90c4a2070e0c864c32f22b143165338a9f01d2348c2f590531ef925561c18c050e6a03a42f58d8106b21854450803701ee082424d800b12a9415e5b28b6711d628d4556841120ae2b340f0864d072a122c2018c1d1842177c38850c18e42430282bc51720ae2cc447383851a6a3e645558a3314e60cbc86290a11efa03a41ac820920a2414c30950c5903a10441c28a35155a16744148b5516ba439c281872916961e247ef8247048a0f5478d8ff103b2123282bc41f15560cbc47385eb0c46228425090c49b47415c6d1892d217b3e8485e916121921ab41978f99180a440c8b48c6111d22a3c52b8b03157e209c5869153160a190c7fb91670d6e42a4583516792a22dfc4ed86bd0bda2e848adc4c70d1a18428a9ca57151e0cbc60286bb0d622dfc583869f0bd63fdc62e8ba107aa131c85d86151612038c81051038d5a104420b88e5157e440c582864302163ebc31d88a70c0217fc270837914a208a41229152a19345847d090c897eb069c5fa50c9865e3e646028d35219231844749169104e2a3c52b915b1605432620b8a8f14ae2c0c02390d9219142f67d083a91b5645745888a1915222a3c52b90bd157e23ac4738411083e107440e881f104a2c3458589510e5225a489884e1017e2c14321810b0a123a5c8808ebd06f2180412386370d9e40ea898c7290f121dfc12382450f7a1fe43e98a6d052e1d6403c9130a2bb105c8b450bd9f72285c5478a57160623ac473841f083a2094850895112d225e430f4dab9f722c3a6d1cf230896248c5b58b6703e72c946d1915d15a207840f98b350e3f190c6d541f3870a3e645b38b2514762acc53d832f0d761ae435890bd11d2319c413895116fe25c42f58ff711422e842e784c70c22148430a858509c6038c7ee871f02a607cc1dc515d870a3e6451d8ab314f6011c69a90d9219223a4413915b81d233940d0895112f2074286ccc710b5a149271fcd35008e3e6435d86b9219223a4413895116fe25e487e81d10b9e38fc09250c991ca3df42e788650b063f926d1cb2516ce2dac51d8ab314f6112c791832f11d6239c20f841d103a207c412895116fe25a44bc861f15a207841ca90c9166a190c6d150c996b22acc53d8b610e5217ac86c461f870a0cbc0238d3521fa07442e7812521b61494864861f041222840f88256a0af415c8ae892d1a7e3e861c2837d162134fe8b08d3f22ce1ab47d088e9103e45a455f8b0b160a19348ad4fa1a2c234fc8b388e90d621ae435d91611a7e459c28b8827065e30147d09169151e295c82a51678d5a104420b88e516222afc1c2864d1f96440c5828faf0216229c1bc863b0452138428191538eda2c2a881c41714ae2a3c50b90b69a7f458469f8383065e301463088e9103a207c41391030d6e459c8b48a8f14ae2c245bf915321f945a61eb8f9ea2cf0cbc84083d7161a439c5855165965e439c596510387060cbc881908101d20f5c8b1c35904262c228abcf4b1671440e19791570d3e42041ea83d72205455e59e90e7167534fe1c1832f082e23945888a17151e295c7e58d35210203a41ea83590412455c35a8c71160e219434f8d3ea2c30cbc5b28a7315562c3c1c2841707ae45841ab83b307623184474845902ee069c16b90d0a2c32c3c1eb915f865e42028aec6ad12462dac5b3824d18c223a440e881f104e2d845ac872922aa2b4432690a5166a456e281810b0c75429651d8ab314f6145c35d86b120ab37d44a3804b16fe26344b68fcb070a0cbc2f58ff718ba22845d09055065e0d4c071825702a607c48525155870a0cbc8aa8b3521822d3c8acc0e91c2d455651d8ab314f61aec5bf90fd1a461604699424d8d5a10441268ad10c9a0e548aa8cd1166945567e58385217b28ec5598a7b216f1ac435c832f1fee42dc5da90bc849b23947e58385156a28ec5598a7b065e045469a805122aa2d6489f824d22af428485b90511a39093663885ad10d61db41268db4a2ab0e1469a88e51f9628ec5598a7b0d5a0cbc8aa90a1216e3df48a98b4f0f1e455c59a863f0a0618d42a58d570c0212ac5265157a2ae21942c18d6aa2af15ec6b551558d5a1ad435c8b43166a17f45c2c63f1709415e82b88ea9f432c441eb8fa0a0af105c20e841f0a2e0cbc473881d22aa2c4c5888f4d161e285c5478a57103e20945868b0b214237d48738947130e2c247e582131fbe0f847be91530fbe012c3a0905704ad4556473881d083a107c2088517065e248c53d8ab316d62d9c1c2881f104a2d845ac90a11bea1ca44a3898707562b4402581e10c9a0e547ca82f7090e0f547ef8357169e036c3c7813d0f021dfc081824509fa29321d5c38514762acc53d832f21fa454c5a7878f0f021dfc11484e10756430459a43ab870a0cbc31186291136432410481f507560d528a9c2130fbe0d643a080dd20b145463b3889b0c45453e1f388c8a18f0cec863514d87ca452e3f288c6a2930b4416d8258a28f0abc463514593ea20b28a1c337076545062708cb6a27f1c741158768a1cf1ca43fc878f21ce1f4a89ec4a90b12) (ReplayFast.packedGroup 6 0x28d41d58b5c83e70cbc0f98ae9150e293c5738ae50c3e2b5c20b83d711d640844748c61103a207c5718ae10e5226d456f87f90fa609f41d849b587ae0cbc69783b10766083410a8bf48c3f07cc30f8ae891bb271c2e8461f95c6248c5088a8907573d7c3549026849b1b3c3658ff083e709340f98fa1217a34fa0f9c24d1e46368c22583ab0c3e07cc5b5461f9e46187c46e89b5166642647fe8b4d16be2ac451c8d0116821adc35a8aaf14ee28dc71f8f9d96fe42846254e3f9f323fdc8198ba091bb3c8c71f8385213e400486b90211f3a2374474841f1f960e141978c051fee459c63885ad21b2148402384cb158e1c7c59548dd870a400486b90211f960cbc60288e50b624154356832f11ba28845148a250bfa132c34f901d0fb63f72800c0350072299c109825691bb0e1446e90a5167123761c2869f20023f7c26588dca0031ab485b900116553e761978c0514b62c6c109903306b23f1c7ce88a0a13f1ab485b838520423f2c84f50db8152445285bc0ad0162386c386509f865e30145fc862b163e29bc55386b520ab1adc7fb9166a04310746254c3d901a30f271fc44b20ae41541c290d70d623f2c1978c0513fe287451482131fbe38fc1ac83e1216e038c81088e8a0ab0e1482b86b120aa427c5a48b3d1fbe132c34f88dd87aa23747ee50d7a062084c54f509f8d5a1ac454e909ea15b07841ca848aa13f0e1484f90a584263f7c265902b07aa3f7434588dd8fb6237284fcd01167141561c2832f14b62a4c58d821306b203a482a50578d5a1ac43158a9d815a02c454e869f0e1918ae5fc8b3d146233aa30fc61f0c562ccc7fe8b4d0426415a84cc3830e3e2b3a82bcf23065e1c7c5679039870636d24aac19d03a118ae30f8b5f0bd60ea4473881d103e2d5c89884e10c45187e79183a911d6239c40e881f104a255430f9057207202b40588e1b15322a94386862b226140e67919038a0af3c8c46a903997f21ef47e58385065e30147fb90390426440c81990311efa292c38f8a5ea0732c6c5338a9f21863df427085cf1c0b131c2904bf9a15a2eae39187f9005e00c43ac461f870a239c41288eb083a107c1978c0508962c7c5978a6f154e1c7c5bf89571bea2b2c4b989670c3d25564738825103e2074475841d083e112c5fc895517552fe61c2832f180a0ea40508a45152a2aa45528b7f12ae37d4898897312ce138430f80be97571ef41c288e7104a207c40e88eb083a107c19785eb17f23604311803709c2138c8618213220640c481b495591ce207c39a8955005e00c45188a2d1ffe1ca43ac48d59c0a02b405888d50e2125561c288e7104a207c40e88eb083a107c1978c05089642b46758b1f167a29bc5538b530be62dfc4ab8df50e4222844b989670c3e435a1d5cb6516ce2c841d586ad12aa2cc45d58b4b070a084c51a8aad155628cc5399001167e40ac5f5868d1f3b1c5c38c909887572d941c28b21155629cc2258f2311d6239c20f841d07562cc438f8acd1a6a427c4ab8df512e6259c0e890da8e3f078438f43ab91ce207459083a90bd6188c27084eb16aa44c45ae424d849a3e841d58d3f96ce457458943ab9f4234fc7d083ab16ca457458843ab9f4236ac8ae8a17151e295c7e588eb11ce207440f8825161a2c2c8738b091fbe0f848198f7c849b368c1d586ad1f3a093451c8ab116d626d4599863f1a06409c5af50018d3e40027fecab11472454a4dacab114721ac481c8b40849b1ab44da824d11d2318440e881f104e2d845ac872922aa2b4485281e10c9a2cd438790c10a0617642ef86350bfa17fc2b5881a936b0e147e5832f180a145c4da8ff71ffa415c109903320620d645d080e91f8e2514450804b0e2e1c6412b80392131415e3568a2915422cac31f8d031692409e7af8ee3080630827fec32f0d5a0ea481385ed11421c4c82b863f1c0a459401780311ffa1d628b2c6ad20ae18fc6818a60a2c317b419780e3029e031282bca21153242b45975027a04e18fc8b08e0520ad4586681800d144a1a7c2fe91610d0607640b55057a15a33ac59e502794422a646758b28936b0e141978c050a2e17ac45089b5042640cc38b871920624264812c03b006e189a4dac385065e17ac4508ff70d6226d48129055204e298a812d0251535415635886b90d760e147e5832f180a42dc474882720a926d62f580e91a46185424d8581099e1a6c4da89d0a09f15ec7be4f9d96ca2d9c1c28a3314e6112c28b832f1f962eac5a5821306b203a47e380e3126a25144cc804b04b6095c166830c975728d455690ad16b925561c28a35155a2aac5198a73065e1ac42f58b3f0d3e33ac5a582131fbe0f5446e88a10fb61c5c38c8fdd099a42621d5c5171b46415c4aa8a7b15662dac1c288eb11ce104420f841d103a207c4128b611bea2dfc5ac8947130e1ca41d58ad1009607841ca904f1f2925564aa8f9d159e07845d551618d3e1b0c3854bab956228e447588e70822207440f8b5f072a122c5ab8729091e10145d582e11e35454e8568b5ea18b174403389cca1330cbc7cc8ff706b22e7e5cf8d26a06713343ef8fdc9f3b145c1978385180a23ac4738411103a207c4128bf9218a3e74109903106b23f1c0719033126a42827cecac721322cac4538f9ca18b45948608a2d154a2d4c856cbff080a29825fcc8eb083a107c2f588a10c46)) (q (ReplayFast.packedGroup 6 0x2b945278a0f150e3e741bd8387157633447e0d12515b53e763568417083e293c5078a871b9a45347f6868f0d2e1a6435c8add17422b6c4ba85fd215218dc0e88abb01ea3d7e0748120980f2b945278a87141e3ff254ec1ed042d000e0f9832f153a405c7af9171180e193c320800314160e0c6024003865e0f8c8b680030706292c56191730d7641c2001c32f07c645b40014c07980e0df48a9916b180e0df484c83830d5a37348a690e70d2e1a645d0916f0d761ae47ce4c07a2ba301c001cdcd0d32453434b8953132a0f8c1978fc107624084001515d987e2a7c8ba8aa3180224a48ae8a8ea2eb207c86d51719ebe405c1f1832f22e2193c320916d22ea0e0c5258a0b22e63fb28bac32f07c645b4602917322e945de0748122a2eb0f8c197908114963fb28b9c6b921022b0a8b8d01722e63d7a8b7d17122de2c1c8548b04a2e70f8c46387dd082e45ac84c91530d5a37347f6868b0d1e1ae4852841716122c345838b050e4617f4867c8a9219e19fa8b8cabf22df24a47bb4f5f94662aac7af864f159a0e0c8b74f5f955628cc7af916f87c6373446386970d323e644a989eb187e1faa834c1a705ae2dfa80bd0170c9e44c4475832f07c645b483483831496282c7fe5069865e0f8c8b68c0520d145b68408a82a0d337343479068a2630f8c1979130a02f405c47551658a32185287dc7dd10d9405e80b83e3118e1f748b290fb1b660e0c1bd8f77117624a47e15165a1f645948b5d0a5151d45961f188c70fc637348a690fb22a6426485c8c531ef9454e8528a16a133429452b506987c63734463914d21721f8c20e9072a02f405c4754f5f86fa3d7a80bc4171ebf42945874a9d83e62a748a99017146e29dc5578f5f20d20e0c567864316661aec35c9070a0d3405c84c9068a24b1ae47f65099955e29dc51b83e3065e3fb435c91649ebf454c80b8ab10d5a3d7c1bd83831f422b3c89286b1166642646688faf0216015421984310c0217fc31d8a4909fe0052892d153202e0e0c56786ad168242a459986bb0d722abc53b8a3720e30f8c6e688c7229a1f8c34c8ba11f393d7e7af9070a1cf0f8c19791251b9941c68a9901720d32abc53b8a371f830f8c19783b3204231840d390709ebf454c80b906907062b3c5578a77146e37348a68f5f155e29dc51b86ad1f821ae48548b32a0d341a48a94f5f96821ad47af5069a02e41a2855c5cf10c941a67cc8aaf14ee28dc35683e3065e373446390b90fc63df435a86b916822ccc84090aaa02f0f8c19783851b9a231c8a6911706aa408485c87db0fc6082483483b111d2207c80b5069a1720cbc1f1911711ca436c693907312c6196c8344a9d83e6454c4758a9d21cd45968408b330c862b3a54ec38511d6239c810841f1539454e1f18b6514662aac1c28fdf1f96373446390b922231614650c95322212a7640f8a9d1c7e328254ec825103e3e641978c05083a0f8c6e688c721721f8c430894f1efa261c54e50e7955e29dc51b8ffd91ce20947f6cdcd229a3f0634c86971ef93d7e34986951ef938fe3478dcc99432fb41048f99194208cc4c2832f07c60d5c6e690b91fd9328605180a704b12a7601a8f948c3f07841ca8fc083e70ea40f9861f15d22a24508891b1ffa1ab454e86410c962b6c3588add0d3e45947af8ae2953b1ab448d83a9153a2b5c8738ca115ba1ac456d83d7065e38fc1ab511585fe115a7feca9d1f722b5a7dfc37f1a2d38fe0748fbe953b246c5088a8907562b8a30fc1f30c3e2a7471f86ad0752246c88a8ffd0c82192c8b2915321f62c128b2c69f11ae236c74382c5080e061c0c686850e1a45562da85e69ffb445448d86ad0752439c7fe837d07063dda7fed15312360cbc7fe915507ae3d2c8408b2b1f7a2b1a8aac32f1612084c1ac80e91eed3ff648d915d1eee0cbc7fe51538d6243ec5835115865e2c3c1eb91150c9e44c68408acca22b2c3c48d86ad0752439c59f86b11662246c1eb832f21023ef456651038e362282873c69f0e16235c46d90d9831a33c61628406953b112c54e8b6719e242927c6c52d094e1362678cab314f6193c320864b15a22cd459286bb0d7240844a8897919e134fe0bd81d099e303a41c18ff703a2339254ec9290d5a42943208a9d19e228841d58b2e953b34fc852864f12521ab43588a9d1f1a0e0c5658a0d0755415e07490349a7f34fc8528641165e24a482b496192c21af27c6cdab1f1a084c85ec3d51ca53e367c68d5516793e361d588db0d3e28926d5ca2907562d2230fc1f30c3e36ac71fcb6721f62c4a6d5cdab21f6285c5478a571f1a193c320864b157e0e0c47588e7217a20945848e3f214142f6473881d103e2c3458587230ff23e0c3e8909f895e16f42864f8d9b5643ec48d8f8d1eed404635488da9f1b36ac87d8f8d22062c227c6c91b0e6a3e327fed08107aa2ffc5864f8d91d6239c20b90111169187e0f9861f1ffa3e345a790a50c9e19043258ad1166a31145924f8d92523e327fecbf51ffa427c4948b49163e300c327864115963114597509f97ea427a852c9291805427e49488eb1c2a0eac50e8a291806193c3208a0d1442311607484cb18893ff64948d3f1ff941563208b2ea04f25d40e8501d9252368a7fec9b51b471e346054d3f92522fe43fc8e3711ad2fd6494864b180526d6473881f16a5187e4948b67155a) (q (ReplayFast.packedGroup 6 0x17943885171830e103a8b7c21315d545b61e682b707a545ae0d88708a2c7231c46283f107de15f4862515d8e82454e44e8354836f06dc0f14b93841a2e4a7e8c7291fa144ae1f987e9118d445e38c83311141429e38a881f214e1d9a876c03b222d429e40f88e70b5a43b401d88e9214e06b438a87dd21b621944ab89c70e7e16b42bd85d0a22f2e8482950ed903e1c543ee88650a321cfa853c2d9190d41ee1f18356a0e721344815071922e3b62835c72b0e5a27f2829c5ad209f06b45bf4fd98bea138c3134f7b847e0e6c13b4e1581ba0ccc1ab4935924e42121f0c7a9009e152a1d6c74d0e9e166a02ac3ad03e624d41f080549b570e0c61f43e187522304204892b08220cbc1f08e15159e193432181e1072a3c8c24782bd081a06540c8813901ea36aa7aec015002e00fa6d5cb330bd62c8c49588a10c4a189c38986ad09c213ac7848b57111a21fc3bf43e1883a107c7bd83e3065e0e1468b405587c207cc1d483ad118224d4204892b11aa0f8c2088f5d00aa36aa1f0c1f307520eb44608935081224ac46a84111eba0f8402a8ace87c30eb449a83e11fb13ff60f0814287c30ea446083e10811289635a8c96926b0eb41f181f3065e24d484084170822289420e841f1ef73dec3268fd89ef73734347832f07c6445c541906a926b0eb41f18417082207cc7bd8e15126a30645124935961224ac49a4f7b882e10440f98f5d1ef62896588892b14493dee1d68f7b1fb30e141f1841d065e3f2c8538dcd222e0d5c34786970c1e0c348394f7b875a105c20e841f1ef638fc50b8a8f20d53dee1d683e183e624ac46a85e507c63734463868b0fb61c440f0805107c13d761d68e1587c6457a6d5cacf158e30661c28fde982f20c43c04a25a15a2b3a1f0c92b11aa17943d0854d0e22226444783e10b8a076418c831f002a08821f0cfe31132223c3aa83190b8a1c8c42d43ad882e07cc197824f07c22c4c51283d5075a193c8408ad0944b0f84492841716260e5c20890710916071c0748c030c96414a1f0c417065e28941ea83e10c9e305c8408abe982f193c1ea89251c2a305c8408a0c982f101420189251842324446b4a25882e0f8432786410c96289455f8b05160603a42f58c17206a2c2260bc925182d289632586410c9e24942088e15183228945148a0d144228f66228a1c944b2494512915311c128964928c9103be3f621f0c925082e0cbc1d68f77116a0e0c074879f22c50eb64928c02849f105c0f9832f07c2093c1ea83ad14f62acc51d8b1316d60e141aa83570412036c68b80e315a2193432181e1072a3c8c5928b35027217ac07a8d810c4e1ae427190ec875b105c6d5891f07aa105c20f832f070a3f2c7ef8c0506aa0d5c10490a701d2038c1d68b0914ce28a454f8aa1158e100c60e864d0c86078461085710bc62c6c595870d1a4e1ab489543ad870a0cbc1ea835701c603a41aa8207082e200c7f183ad151e295c5858abf0c9a190c5818b050bd613ac8368f5d0c4d0eb64018385065e0f541ab80e3214e0d541048c051f96247c20e841f0806235c345869f075a30844ff8a07144a3dec35a905c861b02a4051907a849f105c20e841f08222174197915d14f62acc51d8b6b20e20e147e58d3501d20c341ac8b4f041228f47fe916b040e28ec5598a7b1fc62d6464b88290d7216b459a876d0c7e093c8278b24a2d71fc45b0504f8a4a148c638904ea2bb105c6d5885d083a105c7e5830d123e104460386f90d3e1aa41d6915d14323b8c586515d8d3e0eb448f848d063e308460c8a28a2a71be4246831f184144963588b2a87c3105c0f983e116d636ae588891f156228e41d58b5e87c3105c208832f07520e141f083d51a2e36ac55a8b1315a224ac02ac1e1072a123c15e840d032a064438881430bca01526d5c32f070a0f5468b8fdf082e36ac48f88d5161228a45638403224a078461091378bc61c426d5c91f11aa0cbc1c283d51a2e105c1d488031b561a9c34f8195224a2c1c20385ed056e0b044508b0d0e263f9c3eb87d30b8212a467f5125983a00ac0168a0d03c20e540a14dab900635121f0c385082e104419783e11fbe345c838891f183224d658490ad158d0f861c28417083a107c208885d065e0f841ef830d1b5629ec51d8b4f20e203a41ac8209147a1a2c49a4ffd9efa42842c090510c2928f60748bb51a46184c8288f9c926b104420b907101d20cbc1ac8209040e2c4c4958ab5147a24d47f18b591ffa239c35687070e1617940e3905399ca2c927feca3b156629ec197882916c23df4850872320a2414c89b4935925624d44094dab90ba107420b83df061a36aa49ac1df1ff90c361c2832f0e6a084c60283592002038c7e38935114226144cc87190e2a0c326d5c91f11aa105c60c8dab1611439e18f848ca15317b433150999b7e2252838cb1315a224ac8565017863e22527fec48d110e1c427f6c1e109150c36119830d04a53e764b2897501fe07440904c07923e236a0f9c1f300062b946038f9c9f83422c1d84f9d91d6293c5078a8707c60cbc6e6914d0d2e1a645d083b3204231840d38b7e99a30a8c10b4c0795ca293c5078a87082e2b5c60390a50c822b6c8928ffc980f2b945278a0f150e2b9c6038cd11f3a0e1c55d86431f813e765278a0f150e0f8c1978fed06ae1ae40748adb0c862aea668c6ad0822) (ReplayFast.packedGroup 6 0xc4010802f1b7a29348ed875914521834508839f13f244ac0748ed306b247841068697203d1836514837b065a18344508e0123920dec19688c30e720d52700ce011189183619691e7118a23243f487e723ca1cf43068358a3cb226c50389ff004218643a1817d23c9479e44d8a0713fe008434b86990c121cfc3a187e923cb082c69e51e38c1222828edd1e323b628a28f1c011001e0034526837b0fb6231c46281810d2e0cb48f091c913cd47861bd8a0713fe00440078021001a0e7c4fc912b01d2349c1ac820d1f8a477e45091d18e7618528e4c32d23733f741098e7f8c1e0d62700c8a10e6e18426dec011001e00346c2837b065a46e446c83d5072a47426c2c011001e00346518a491b0a2294038802b005e36f41c28a11064247043d78797067209c43d18a1d13ee08a411d8a2909961c543b482970e7e38044fe4dbd801e00340088d85114a01c4015802f1cfe47243d183210f5e1e5c5148271143a27dc11484cb0e2a1da439f89fd103a1f6c3e982e91b794726007800d00220cb44528031005e279c8e483d506aa084c8eeca290eb2476e3f88a30a393003c00680111b0a39fc4f391c9065a12440e391db13f203a4672835913f6084c3d08a28a3b73614007800d002239fc4f391c923b3078424851c98022003c006832d114a281c4ff8031004200bc17b88850eb228a4109835506b2096c1ea80e901c603ac7e388d9149a44ac45091170e2e416449889451a4e012c34b902a9cff003c00680111b0a0cb4452802d005639fc51491c113ce084c1aa835907aa03a450681e109160db409c51c1805600bc8e44d858022003c0068a191b0a0f541f691c11499475e2818a2ca3ab084c3a051d38da22f326c2c00f001a004450c8ca314920e041968d8523a3345c4fc4d85801e00340088a19239e29046518a49070247446c2864314a936168e88a19005a00ac8e9813901ea36128e9c1c708b2104437688fea3a300b4015813f01ea41f45108d8586da361447f51cf867228548e6c4170022003c0068ca314920e041968a0713fe00841ab83551fee0ec41d988e911d6318422b80e303d20a9c16b81a718ba196c82e51cb838e04e28e4c32104f5471e3f88758a36736045105003908220fc04f4ca38022003c0069003149a246c65151a78426281c4ff8021206646cc5f551a58e2e1c644984e4180e200ac017827704f60b8c1934ca3801a003c0088e41114a328c73f88b5116e28a4324837b13f203a48d2839b142146961968e16994700340078011200629344528073005e46947208ca3234d47164fb8d8913cd470646c91b98fe628c28d3d1a7143a3904265800d001e00448018a4d23721e6c4fb8715238227e4074873f0fb6235c3458618a38319248ddc3a5117146e68d38a1d001a003c0089003149a279c10984cb065a3f743ed88d907aa0d528d3c00d001e004472086450f4a1ec445c8a2913ce084c8d351af860e094a8d3c37b065a469c1ac50038022003c00691af200627ec3d287b10f321eac51489e713ee007c8cbc21318b5400e8e08a2920060044007800d1252249450c8b89003d400e72091c11452132c8dc861b0022003c00688b9232e0fb45289003074203a44f38d7d0426230c3a25197a38228a426591bb235e0cb4008800f001a465c00f87dd238a1e6c7ee89e6a38b470428b91af23870e6c3db51c1a37246bc72088a50022003c039800d005e447c3c687a70f3e1f6c4fb89e7003e470445c8c030022003c00689e714320c1c8de8a4106be3b628e0c929121e286452091bf860e46f640f8866a37746e41bd91af1c8222e48dd907d141946ee1c191bb14221e9c514507d805a00ac83e51bb8022003c006837f070629445088911124e1e6c52091a9a352007a8dcc6411c8146be72091af06f646da8d3c0e9234d46de32088baa36b226c30a51b38e2e1c645ca51af914a39fc5148e41065a0044007800d235e03a4506864911760e8c1d28a1913ce0fb46d851af9c820cb4008800f001a0d5c1f68c3314a13ffe38688ad0e113906007800d002246bc4fc80e91ffe0cb41ab800d0022003c7208a4d07c646728d7c39d0c9e003c00680111c82293445c8be711762494520801f067228548d781f2a36323fc5204fff86f6003400780111c822934016802b1ffe28345f3864f0286290445c88bb03c2249450c801f06fa28448d7c7a70f3628a48d4d0a713ed3ffe006800f00223904526837b06fe0e0c5288a111252302c7528c3b0f621eb451489f7143a387400f4e4194420044007800d1236390446b91a91172193c32589f91ffe28728d6c7150e7d3ffe69984cb1ffd46ae3588a40a353246c72088db00e201bc19c8397080d3906510868b1c820044007800d073a348c4fc51a7873a2832720ca2100221a2c48d88a500e600bc45c864b143a39048d2ca290e6a3ffc88f51a38f021e248d0c7990a19467e223809ea33b0ce44f1519b85ba2e8a8ccc7dd003d465e008800f001a1eb46d889e6a32b2ed410a820d232703ac8c8c4cd231f13145ca518d8fb61f743ac8a28a31700b401581d5020e04e28c4c1e30dda06d447f51878ffa1fec03d518580ee01d440c51838f56153a8c0c4ed09de2e02662c8d911ae1d540ca8cc4889f113c090517187a60f2c1609170a2ff1fc4447517d81d218528bdc5e50a9945e62538514a2e7))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c8c68a4d12163b02763c3d507fa394c50a4e338022003c006906913ce21742258a0713fe00c40178a41103e000c63388e7035a3b1c8ed842110ca26ac3ed808b0eb216b47194ec78022003c006906913ce00c401782d905fa1da443387131d8d476e50389ff11d231c447381ad1971459634588c4a0d3003c008800d24b229441c99265003e47c44fb925d0f5222ac1b69069129645940858373082210d46338a40a2cb0044006800f23e227dc92c8a5124ca007c92e87a9143a27e4074916492972874016802b1442194c2f584eb03c2252c3135069801e003400891f113ee49645289265003e0e4c016802b24c2283483e813f144203d48ed85eb20d2189a930c011001e003492c8a5124ca498400f526783b21c22932c3930f464702930c00f0022003492c8a5123e227dc074839323b6287492e9165a4c645943ed918d149a248c90188d6a2cb0e4c015802f24c209c4114876910ca1db444d9164a4c7207440f8a41122e328a930c36d05ee097c4338d09103e497e21a8a40a4bb00c401790070ead476e018802b005e1ea43ad827b0a9e1f6c8ed525980220034007925924b70fb49265259806200bc92892578fb64022929c2d924a549560f781e706a9494e1668456a4a30044006800f249f231c926ca4d24972eac51851f1806200bc8f850af8e4642ba924c5a10ba546d626591b51a29471e018802f238d4636008800f001a4632692c1c71a49491e33d87d4a31b1f748c689fd0e4628a2922c68f1191490e63689e0a48317b43478612a47f1d943114f9787d23e5a91ec3e906aa48ee1538456818b038c062523985260f4a91bc5ad0ecd2ef64268bbca46b0ba43e95233852611041e9523187da115a83bc20f20ed3fd61f58ff4a45f244c47d522d8d72139c31150bf940e27fc0108d6b0e8a42fc3a1522b8f3622ea914cfd91265489e4758c6112c148964999052a4470fb468b52218242071c385521f9236236a8f3c64f23cd22f649388bca43b0f5490dc68b1191486663885d0a42f250c074804aa42b1f9c7ee92138b022312908c0b702a1483e1f9914a899313242be8520a41b00c401585e50c7e153a905c75b102e1c8c3ab520981d2281c0108d1d0c2a06042c083f7127e26828efc5ed23bd481e39d88a099b3248466c51f18f2233ba8f3c3a31ff9473e008800f001a28f6320864f0c96288451e89f8a39b1a5c4624ffd805a00ac7fe51c98c9e3ff28d9c293013d46c6016802b08ca118409c51ab809a048a834c4eb143934a6074907a99a30b9c1924ca3886a23f2504c0f5021646ca1b6c011001e00346518a491a520cb45048cd111b60f541b689f90c1b0e1c68b436d801a00440078d29067201c40378a0919a2236c20388d70fb6183400f802d00560e5438f81e1144204e407a836d1b02123c35691e694130034008800f19a234a434f89e10bda1a2c3089207141a0cb4016802b1142282407a906914a20e540f08138a0d30034008800f067228546948ca3149201c4037844b1a5e101c39d91f099a30ce450a8d291212248c52091cf143128260068011001e34a434f89e10bda1a2c6518a490c220ce450a832d1142126c9038a0d23562824306801f13fe00848d88a1907ae34bc8e681ed0e762904498906912fa10448b48cd1076146c60068011001e34a434f89e1005a00ac1ca871f03c2288409c81431b020db437286b1236146ae2f68d290022003c006802d00560dec8e48a5112461c7c0f08a21027203d41b68d8120d246aa903cd29240b03a4901c011001e0034345869f13c248062f68612a3ff209435c88eea3fb248c6aa417988ba05e422b51fb921223ea8fcc57b0afa35aa8fbd1f308b247d60bd81771ab947ce0c0817d1ab9478645391e0a3e328a45ff8a30a33b0f0414b4d298022003c0068a4d1a5246728f7c6b918a547b60918955024d47ae18a82f4a3cf1c348edc2f70b9621b28aac1e10e161c343269154a2c31b1c47f4d29a3b62dca5dec84f013d2826008800d001e28244fc80dd22c20ce450a832d176a0d5c34583d507c60f5c5268a511246236a5b9c3e3118d282619c8a15141228641eb9161065a2ef2504c011001e003419c8a15114e2824038806f005a00ac039839503c2462c38f813916e634a45105161801a004400791e7141201bc038807306720dec8e48a51194629241c38a0d23162dcc50a88a7005a00ac32181e1144204e4694c0f5176a45846948d80a3d308ec2188376a3cf2824037807100e60034008800f06720dec8e48a51194629241c38a0d23162dcc50a832d114e00b4015813f20fa03d451085f101c603148b08d5d20ea34a64f0868b1a5141a647f8ed90d5a41a28f2c3ed177947863218636a3bb2e840d58b7ea3b70044007800d0c1a007c452918d806200bc8c650698c4a28826c2c21507d20d52306c00d001e00448ce800d001e00448348a4d0c1a248450c8d851482473e1eb91cea0d3476c306892b143247246c28a410022003c006832d233a281c4ff8021082e0f746fe8c43214631841d983b108b205ec34b8ba120d1476e306892b143236145208011001e0034475841723394726008800f001a328c1c08a489b7b0a4c3e94d85922618364528031005e47746c2860d14320dec1968339142a0f5c7a58a111a2e0e64506460d9b0a0dec008800f001a0cb44528a0713fe) (ReplayFast.packedGroup 6 0xabc106927d01c603a4075927f0afe1614260852712624a064a18048a4ff281c4ff80211742349c4a2893100921394291527d940e27fc01086150c32227c7e285851fea349a93dcbab1452281c4ff8011001e0084006821324da27ec3ca89f71af2304426684c524e60ccc1988931126e485c1ae83e907d6253a90bcbab145213142668213140e27fc01080e9242e411c155825aa4e72eac5148213140e27fc01083591f2e03a4823526d975628a41098a0713fe00842658beb20563f7444d889d0e321c5c2c286151fea3e5c5cf4ebb94720044007800d147a2eac5148a1906da217475d89e70f6a084c1838f4b04a627f44f182290e520dc421e843b013e21149394ebb90ba28e4008800f001a28f45d5836d24da27dc3d98ebb24df49bc1b88bab14521c54006822904761da4643881d1482240c35681c11412027c36f8f269d770044006800f10ba49b44fb8bab14522864038802d005600bc208924b04e208a41b78c87148210fc50a832f07ae345c22c8a0d038e3aea936c36d00e200ac017926c947b2eac5148011001e003493d8a4d123628f445c527b801e00340088a19239e249493d801ea39f2eac51491cf117149ee5d58b891451496e20d8ba2a4a31ac447551e7920e23fa8c5c36d06e603d40858a211ffb17ac4ac4a39801e0034008837b1ffa28e41b691e714824944528843512220dcc8c589f90706284493d81c111fd462e1bd836d001e0044006925114a210d41b88911231649ec47e8bbd801e2ef492d527b86f60db40078011001a4944528843506e2244411d88ff11fa49d62e3809ea4a30dec1be8a1124ea49428f3c37b1ffa28e4016802b005e49ec8f38a1906fa0dfc5088a0d24ea09dc1b7864f027d479e93d800f001a00447fe8a3900de10a42188433142a05ac04f91e7149a3734345868f13fa313c4f051e7801e0034008837b123a22dc93a89e70706479a93dc00f001a00447fe8a3924fa49ec4f3527d9ffa28e41bd836d175628a4008800f001a3a6493a89f724fa007c72090a7149a247445b527d86f649e2928c8b7121a494293dc37d070629448f3d1e7141949e649288b6a4bf00ac017827704522eac5148011001e003400f8e41190e497a93acbab14520044006800f24ea27dc38a87ad0f62007c50e8e1d09962fac526873f0fb60d4430c868b24ef246c46b5275805600bc7bdc79b1ef546ce92e91b2a4df0db41b951b1a4de00ac017846323620dbc138526f975628a41b68011001e003474c837313ee042c38a8a2124d717ac4504ffd91560dec008800f001a49ac51a926f13ee0e047fe8a50a39700b4015841106de472c22d526f86f600ac017926f14320e2c5088797047e09da937c37b070a28443cb91c0a4d70dec1b68011001e00349358a2d24de3a6493a526f90ba49bc1bd8011001e00342088435086210cc520809f11d220744fe872924e608fc93ac38513cd49ce1b683750f1203d4270850b144249c62f58626a4df0dec1b68071005600bc50c838b142249b611f8e99249609c2935d26b07022862935c8ab06f60044007800d1ffb252c1c389f8929700ac38f8ffd0c9a252a934c64d1ff9499638d871d126d498e33f92618b8e1f4292ec8490db6240a927c35d0662092c10b524d833e0684475524b85ca0c9a905c90310ee23fa8edc0e92481467e1ca918d82163212842c10b0c8631b2804c445233d3b061ca81129757492c5d54bd985de09225d5c00f001a00445d58a3906da01c40188073005e29345ec8a411d82007c905918d0f4e1e344f389f7103e000c6b789e314a20e5c21483710452092404e82f105d2400c3ac881718de1f641e9867d0ad5400e389876897b32eac51c8071006200bc8048a35121a42143cf88b719de0e6c8ed8445088e0c8c04f90031e022f62804d24f175628e442e8031005e4934804525b85e20922926d20b0f1a496c1b6807100e600343a38817115249341b88379073a22bc47f862f1e4d4936008800f00e6092404e82f105d2240c92687d8a41701c40188073005e482a92dc39b1d4a1e9c928c9111c81493e006800f002229348c68435170e2862926c6770ad538ce3ed88c697572eac018802f1c6628b439087590fb64942834c06f001a19e479f4bab8022003c006906913ce0e147198a2d005e00c4677878b003e1e3c50e836d07aa1c843ac89fd175629341f68a5107c6278c21483cd07961f0c0388293064a493463783f5122e29049279257872a0784243524f801e00440068a5113c610a41ea836d140e27fc4fc8047249e121c92b83790452096412b82fd06a6339409191ed033a25cc4c1895724b310846305257801a0da40dc87890c62044a927c1c70906049407a8c84a49b0f541b68011001e0034856848d13f2071c0238127024a0d4c07a8bb104ad38ce018802f24ae0044007800d249e38cc50c8011001e003492d51f1866622828edc36d001e23f447f9003108207048e3c24906f1352e50c8011001e00344f388ab0452401c2088d4aa00f0db41b8837902160e9a6a5c43f142a0f5c6a58d2e9c6738cc51a8ec1a00e471c5184ca3922a328a719d263200e38cc008800f001a00c401787590fb62dcc9264e339c660044007800d086a0db403789e31d82219c17b9007115227f45d58a4d118e0f5448b848d079a23fc0ec867902d93b06008800f001a)) (q (ReplayFast.packedGroup 6 0xb41cb844b072a27e41c98a3920da3e7426080f91b013e76008800f001a00b41cb8a3907260e544fc844b0d721aec260cbab14520044007800d0e2a279c8ea8213140e27fc12f8ec709821da4474822d1971130640f84c09d8f0ac44a5c0e906b9130650389ff10562dfc4e18bab1452084c608858300423edc3f683f501ca0d7212fc8e30022003c0068a49175628a44f38a0713fe008402a8d351f963edc474402f975628a41098d790fb63b1c46c402d89820db40178a41086a0dcc1b8802d122e23f447f81c1177900b6008800d001e0db4260802f148210d474c89f7005a097c937801e84bf1ebc8e0402f975628a412f802d09820044007800d129600bc3d7879d235128f6853801e92970044007800d13ce2eac514894b003e097c3ee8a391ba2475444e91b892970044007800d13ce097c01684c114722eac514836d12961e544fb8715187e47544f187db08520dc412482f105c624ac2f28894943b48d4124494b805a1304934802d098228e45d58a2906da0044007800d1296278c2148c8506e208a4109825305ee4834495811303b2123a50ac64b1179252e12f8bab145228e461f425f898228e45d58a290022003c0068a4d1296290412f8a1d13f228f450a832f005e45644f3402f975628a40158011001e00340178277238208fc1148f9d003d28f6260894b148228746428a5d037228f27cecc8713ed097e260894b04be29024a5c36d086a379c4a581c106e5097e2608923147228745d58a29001e0034008836d147a10cc0ec83710916123c1ea83fd04be28547ef89e6947b0044006800f13f22eac51484c1005a28e451e863f1442044c2f580e9190a185450a832f240e0d6251ec4c112460044006800f13f200b451c836d147a3e741b980f501d2480c9104f9d924610c404f85d9240a1c1a51ec6ad18b20db4018802b001a0dcc1b881130c661b2c2a3809f0de20b8c2474a1d805a49a4260494b86da10d46f3890b06e223f41789274805b2eac5148011001e00348d38a39147a3e7451084c1005a00ac83e894b03c228b409c80f514121ab450e8a4d1bce29048e789e123fa0f541fe8a15065e3f7c8d88a10943b13045d58a29143a28e42f590bf215a28541978bed16e61ce445050ad975610a478990ad12561ef285fc8c1175628a426585eb0c2a003c006801101c635ac0bf84c100e201bc1ea840d118e10a478987e913ce084c85f507d975628a450e84cb0022003c0068f9d144217ac30a80e913f13e7650e8011001e0034260844b24be41f44fc927f1482186c5d58a2909960044007800d01d23e7430a80f50bda490a93fc43520e1497e50e8011001e0034260836d24be0dcc07a810b13f249fc8388a40a4ff186c260844b1f3948d617892349f3b2eac51484cb1472281c01080e9236a186430a81210b0a226c2f8924d02f62fac7ce82151741497e5d58a29143a132c008800f001a13040378411085210c4219843502d6027c52088eb0d5a497c526927f13c217f434f8682a4ff17b430a80e90c86283292fc011001e00345188c4113c217b48ebc68f0c21473e2f9927ea34f130449491cea317084c70b889d17d528f650e84c1175628a41b6802b0022003c006802f147a284413b823b047e470411489f7003e321c644871524be2904275876906e6295440e8111013e1b7c4814a3d943a28f451c8bab1452132c5d58a2904260044007800d1fba1d0c60887db0e2628b44fe88311fa21e0427082290a42094c2e5900985ee224a51ec011001e003451e801e9d7712fc38b87429c8327fc0108333066224c251ecbab1452132c7ee8bab1452132c3f0821317d6226c30a80e301d6469a260c4c123162872260ca190022003c00684c11d7639044f3836d147a29048eb8a210bd64a142708627250603d451683730a024022942c011001e003400f8307006200ac2a4854b0b9621b47c987db103a27f494290090e0223f2942c071001e02742dc85b512061f5421f8296a3af00c401591d724db18fc2a551d7975628a41b68011001e003427084ff0a0640244fb83710452322251eca190022003c00684c11d76007c72089e7175628a493684e1147a32348eb8a54a4db00c40158011001e00342a485cb1f26207440f89fd198228b251ec5eb0022003c0068ebb003e2eac514836d09c232343138a2d01ea14041b991cb14793aee9368a151432003c006801107ae0cbc5d58a2914720db48c589fb250a28f41b983711e960d5c50880e904763aec5064a3d942a2864007800d00220f5c2608a3d14922eac5148a39005600bc2088c19142209ec943c2f708ad4a162608011001e0034018802b0bb6152427084ff0a0228844fb85eb250549b62608011001e00349428a55231648344fd51cb887a10ec04f518b89820044007800d143228e45d58a29005600bc265926d142209dc11f827b13ee0bdc38a8d1517d6083410a927d01d20d4c50691cb23154a16007800d002200bc2608a19147200ac2f59285143a49b45088277047e27dc2759282a50b17ac260836d250a1384313928301ea28b41b98375048e140421e809ea50b00c401585e50a914a0e5d58a2906da189c6448cbf81ea32fa93fc6b10c4949ee2ee888e9d77041c04f44c194720044007800d175628a450c89ff00423aec51a927b14221ebc3cb8a1d13ee132c38a873f17d6) (ReplayFast.packedGroup 6 0x1ca44188782946b2ff42768a298aaa1292503c7151412281c5108a28946317943ca8548945b189c2d68624940f2fa45348a0694533eac5bf825305562e82510c22d20521da250cc0f90c4a06840904a0d8c4a349409043ab92460eaa504c211140f082c5ca49ff8bd61854109809f098a0d641ae889d066647cc3a089370562253a260c39308523c4a1b6c00d008200fc196832f1ca2278a04fc20d06620d62038c43500df0e4c1bb402f8f56097a016c64b1ee100ae074918a804304441b940118f5a22fa007c7ad17e10036518800d0022003c5d58a29005a00ac506839913ce084c1ca8a19073a292469789e3005e28b4394802106ca472c42287890f0214042de84c10f7900860068011001e2eac514802d005628341cc89e704260e5450c839d149228e469789e3005e28b4504806f00421f6c77e807300e2027a039c729108e36f2038c02b141a0044006800f005a0e5450c839d14922eac514839913ce084c69789e3020e059c0eb81c480432eac5148213140e27fc01087410e8a227438c87171f2e0d541ac83eb099a2e7a037c00d0022003c5d58a29005a00ac506839913ce084c1ca8a19073a292451c8d2f13c600bc516872906da01bc0398071079a05b404d81070ad60de41148253060e28d441884c18fa21f6c3f98b87149901c60068011001e2784016802b141a0e740388a4114722eac514839913ce084c1ca8a1907aa0d741aa889d23aa1d0c51086b114aa401c0758d4b098128865d58a290022003c006802d005628341ce8a4900e229041cc89e71472084c1aa889d23aa1f6c44f835d017227841ca8a191a5e00bc5168729140e27fc03988eb11ce106c20c881d0fa215442b586610cd216740bf8f5094131ab4008800f001a00b40158a0d073a29245d58a290732279c1098395143228e469789e3005e28b41b68a2107aa0d741aa889d23aa1d0c50480eb09820de46a5c22922b12886394836d079a41a44544071801a00440078bab145200b40158a0d0732279c109839514320e745248d2f13c600bc516836d00e201bc21f8a21146a20e461a8903120e103c5d48bc51e7e06f4518843f236528860068011001e2eac514802d005628341cc89e704260e5450c839d149228e469789e3087e00bc516836d060e094c4fe82291a961ca4421878906f2288448184e101ea47f63568628a3bf210c47e51c7920e23f28dcc5e51125407e0dc81129c8306e40b64bbd90e61c32018c797190500ae5d58a29005a28e4008800f001a03a40158a510726279c109835906ba227444f832f0e82184c15888c3241100ae0748bab145228e48d880e9175628a451c802b042600c2508c91b04bf192c45a4031975628a4503802106b20d7444f83eb0c2a133412f402b805e28b451c8a1101d22eac514803100560044007800d1c820d647fa820d177a133426584c513f646e43ce8a550a0649b25decbab1452185493e8eca805f00b451c8bab14520044007800d005e28645de824b073227e407491b11c820d640068011001e00b45de802f14320e644fc8bab145228e412580e9236239047fa92230e2a281c4ff8021041a407c8e3927d0e7d471e5d58a29140e0084266893f13a2477c34d51c1921223fa720c0e9175628a45038021113e185426684cb098a39044a18d27009a073409351b9940e27fc0108d27174224c44a280f7235546c61f4821506b946a6287863ca34f03d41bc4fb781f21acc6c04bbd975628a4008800f001a279c0178a190e2a28e48ea8213177a30445f58fb6a2b30c041088252a17f1cfc856c5790aa941f627584cb21a93ede2c184c5242e39049394bbd975628a41098d7918220d741ac82b107d613025dcc3f10d2a2322260cbab1452281c010858304bf13147208d26805f2eac51487150eba00b451c836d00de0044007800d072e0e541c989f913ce47545de8a55005e13044f0825f13c610a45dc816d14ba0f345268ec787aa49125dcc36d001e026408891c684bf29045128011001e00344f3805504be14c635b88ea8983112c008800f001a00b41ca89f9175628a41c989e704261c5451c91d51d8e1304074835906ba227c197920889830034008800f177a29542fe8a39005a0e4c4f38bab14521c548ea802f14821f6c3ae836d214e30fc51a89e313fa10a45dc84c1052620dc298924707a513060068011001e00b41c989e7175628a451c8c3f13c610a45de8a550eba0db412484c11f3b04441bc453188520e4c1cb8bab052620dc18c82f5112222541b485310f7113060068011001e00b41c989e7175628a41cb8a39187e278c214871523aa00bc520844b072a27e43ae836d0492027c1bc859d01ea13049268f5e97730034008800f005a0e4c4f38bab145228e438a91d5005e2904853892b146900be21a8bab14520044007800d005e29343ee8a3513fa24545dc402f921600ba5decbab14520044007800d005a1c5451c839313ce4754109839513f2186c7ce8a41177a3edc4f04bbd886a2eac5148011001e00345de86dd1bce23fc526891523312ef621a8011001e00344f38bab14521c541b6811306f208a45de876904a623f4430891514693ede21a8bab14521c542f9911711420ccc7ef862501f23eda7efc4350d5a245c47f4fb78eba0db450389ff001e0084312862301ea46041bc82c904913e76008800f001a))) (q (q (ReplayFast.packedGroup 6 0x132c95a4a098dc62a94714820b152a1b8c5528e1701ea356c6f78aa11be24adc07a8a45015a02ac0508a050bd6132c31186110c2a138427180db02fe421c09d8a850232149c2be8785045208fc5448a0904ad37be3718aa51bde4adc473881d22414ae6286877e9bdf4ae455a8e17148a02c405780a1140a1a2c46288c90fb60ac46f788eb11ce06a440e82dd11262ab441287e316fe47cc5d04defa5722ad470b868b118a1f6c3108def257712ec3a952b99ba6385c07a875309764ad605680ab0bd61854709c0db01d2384a6adc0ad0156356a70bce170dc617ac552808f011a024431291cf256e3db43458df10d3e18443908ab50976332c4624e178dc62a9470b878b155a1e44544820b152a2914050808f011a281404885eb0c4a473c3138a2d0d764adc7b6868b0d3e184455a84c70a32232446282b123e62e847bf8b7ea5430e3c02381229c2f1b8c6f892b71b01303e1c28e1684171b8c5528a45016202ac5028517256a2a846f892b725721e743ca8a89155a303c314862511ce138444d85f70bea20942a384f3097626ec3a1820b1265303e3718aa5256a4ae43ce8a89015a02ac07a8c0f1b1f0dec1c78d8e981f03d45528df1256e2a849508a85015602b409d80db0f3a2a240588c0f0a8e12ec1098e22a54303d45528795155a1e745448df1256e2a8428b80b1015601b407c80f7181e151c25d92bb09ba188c2498aa515521ca452280a1140a239c475881d104a1e2411492a0981f1ddc27e8c0f257b31641bc52bb948a0284502889b0bea239c3a18827104a082c5c052b98dc64ad46f892b715422a9452280b1015e02ac0508a050a9a153c27084a70976188c314889b0bee17d407a88e711d6207420882dd0352303c1bc823f15121cfc3a187db0416224c4998aad104a2dfa95bc0b1015a3bda95ac6e3154a02c4055878f0a9a153c27084bb1bdf17ac05880ad0c461ab4384868b0c21356e1bd81411ab62a12371c0b101564ad43718def152a17ac31184e10a9a1e846d98aac9bdf291405880af014228142758d1f0c52454444d85f70bea207440f882911d61dac5568aa903521fc47d58def11254ad6046808f01221ac47b680ad0d5a02c438485eb0d3e2ad434586b90d7629140508a050c2212ec6f18613118a23240be858305622e845bf92b390564ac63b682d911d11b8e3718aa0a55f0e6454446e38dc62352711c743113a0d62371c8ab0dc52e662a691790a9d1b8e9588a910e2a186c05880ab0dc62ad448f8aad191a13842758de3152a12ec2a68743041a4aba371ca9111c602c4056808d00d601a404888c1170e346420787db0d162aa438486ad0dc6239c475881d0822105c5df8a8d1c4619ec1e5816917321f42958c92312562ad48538aaca55f1d7439a8a45016202b405085a7123e1c2455687b50d5a207c6438c8d049623bc6a584ef08324ab604592ab931208c2954cc8909d62a5464387af15594a9e3fd84d30fa2171425c52a586422242951c405171d4a8627989bb137e24cc4a0820b059e094a94fc37517b20dca94ec2950fad27d64a089f4a53711044258902a5330a4c1e582f30fa54a5e1e8867b0fad312e1678c4a87cf231446487e307ce349a94ac2af0696019c45089ed25271ce43f55291897a183c1ae8357055e07ac1998b94a51f1c9c3ac4fbb8b32065403d45f98bf23eea946c83b0d961722945c661215223ac2d581a5016e05c416e89511bea2dfc4b8893720b20544944c33511414a1694186a9184232441ff88d89ea319a433081a502ea3d42941c8db11ae1004648527d8f2e49d611e87809a931f9c6a4527387c60fcc21089831a4d49be21c88fea4db213c21b88fca4d324841908898a4bf23a4630924d05a22dfa923c5e512561c42921c029004e1d1291ac7810efe13f41228042a44b1ce48a9522181a63c9a90bca85002a005c00989f8a41b229c1b88375037e044a904c0cd01dd481e29f8cfa9ae701ac03484351ae5461e05780ab04ea22cc1384d6d921235b288dc3051745093624a911a801b00341264f5d801a3d7261ec00d1879418e00691869dc700347714cc5801a3312749c00d1d2540fe00690629a0300346804ce7801a339a81dc00d20753fc60068ff09e87003481f4f37801a3cda7a0c00d1e81025600680949e6b003479a4093801a024a01fc00d007d3c660068f18812f003404b4041801a0102797c00d1e5d010e00680429d7b003475e4ee7801a3d0a634c00d18d1204e0068812984300346104c9b801a326a69bc00d1dcd33f60068cfc992300346484ceb801a33aa530c00d14c130760068c1c99db00346764baf801a2eba5ebc00d17ad2f8e0068be2976700345d9407b801a01ea5c7c00d171d2eb60068bac98bf23542f58d37016202b4047808d0122193454280e91a461a2c6b6870d141a3db435680f718be188a6b6c0b1015a35b262fc0e90a2e17cc69b8d1d0d1a1a4430a849518be29140508a0506ae0d741988b931ed548160ca8189079d46568ca8d5ca4071ac447351cb8b1215aa8cec2b7233946ce0c3816aa2b320743c45069853e0b1a827c2b5052d39460068e50a00f062c2464f3f8b46413a728c81d103e3af44fb43ab801a0eaa6a5c6bb083623ba692c90911ad2eae1f688cc972713342628b929483227405c88e711d21d9c3b4849503de28e616c92248f07) (ReplayFast.packedGroup 6 0x23ac4738411082e207c5468aa5067214541bc8229047e2a2418387bf8426094a28ac417151a0ce40fa862f115113266c8838d1b8107d67158d9f15421efc28a84c903ea2ad42d387130c7e2a5468a87db11ae349469847bf8a2a13240fa8ab50f7e23543668d31923e34c264fc3871a2e03a464f47bf8992228c31a863709662aa439887be8a2b1ab4264875d1146024428a8d971b5f12cc2874d979b2e18f23dfc10f13b9145628a84c88dc7218422d451583ea2ad42d3863f256d13266cf8aa10e2629140508a05153217ac5fe8515152a2fac68a84cb09d6347c1578d6b0c2a1d9c3b58627099205fc16d91dc8a2b02443ae85151b3e2a642f5806d1c5a07d455a85a7114602c4055808f011a15242a386e301ea18943568aa90e621efc39789dd1eda2f6606786828f7f17ac31286ad03ea2ad42d380b1015a473c55c89090e19145625985148dc7367c55087bf15621d740fa8ab5114a1b8c1bd837506e608a40ff8bd90f5e2ab46438ab91b8e0e0454846e3953236bc37181f5156a367c2d387db11be0f5455085eb114a1c4c52280a1140a375c3a18e5306ba13342628a8d222e03ac071893707fa0de44a78a910822385e15584569baf367c55085eb0e7a1854074864d15091b8e6cf8aa1114a1c4c39f8be906f22aa4398872f13ba02cc54c84111b3e2a8452280a1140a46545c9860f030247dc1ab86e3152136be3898d9f15421d740fa8ab50b4e229452280a1011e281411481ff0ed209243d7826125522ab41b98ab91552104421a872f152227748fb80b31b5e2fa45c9873e9b5f1f6c43088df07aa115a6c7c37904c20dca6b4c7f31a8934c65568e17157107d66cf81f51c3634c434585eb154201b430884cb152a38b405880ab0c360244554872f0a2a151c3268dae9a631d743908df08f8b05a41e841f58f8a02b405887091b3e1f14047808d00d602445508aa90e521cc43978aa513ba02cc0fa837b044a34c47148d691532375c54280e924823db46c78a8d1dbf0cbc83d4dd79146191c08291a89ad344ac6eb80e91ad138a634b87e7118935a68958dd701d617ac52280a1140a38a426584c5172635a48238a889c5303ac38980a1140a1cfc3a187dd2529375e2f58a450142281404f8d5d0c2a1a6434b918e9b9304cc0794d3195422aa43948aa50e2602c405780ab00da12ec6e4873f0e8614fc3ed87dd04262ab45448d311125363e4518bc69ad31c4c05880af0156316c3a08beb155a1f6c54a87af0a9235a444941f595421efc5588729154a1cbc39889dd01661f14389806b044a363c3ee87e70fd22ab46eb8a89070a30fc109874314420a042628a050142253c52281f5045624da140c3f51dbe0d720faca45014228144a78d27126e258c198828103e9375e55289dd11461c4c05780ab012209ec13887af04522a54287876b09d62a64087863c9b1f1ca4552872f0e6227740598713148a02bc05580a1140a23143a0873f1af208541068581151209c4114876b092a24c434c8d268f8b38a46c78ab91bae367c55086ad016202bc55290a7155a239c4758c97103a2aa43e290b78dd62252709c8a507260dca3e2c411114a1c4c52280a1140a1f6c3e288c5118e1cfc3a083d503020ab42c083cb1efa2a326ebcdd70f7e2ac46c78ab901f62a64451809115521ca47094dd795521efc5588d8f157203ec54c86ad114a02c4055808f00da1ca43918731154a2a848538aad1c5a151c2a786330f5e092495e4d8f9b32363c55689131bae23126ccc08f011a02446cc4d8f9b1e023c04680910fba23146ccc6c70d1e3db23dfc7bf1b1d34e634788c48f7f38a469c8aad0e6a448405880ab00da38b43df8a950c8a1eac6cc47bf8f7e44844568e29154a38dc05880ad0c821c3454c86ad1b351efe69c8aad016202bc55490b70f7e249444c50b7816202bc49288969b33366425985489a731cd48908e370e2602bc055806b15521ca439890b7154a08943228d39152a1cfc3a18e1d0fb6084c55a8a8911ae22c4456827aa16f2a64552872f256a2a548c390b71c3a2ad285bce37216e235a8c3caa509d61cc40358735044a448438987db1af22a248c382290ed54ad65528735224238dc6cc87b1115a2a246bc87db0fba235c55a512191aa44844928aac9c271cc439789dd0a1e384a890cd9f1542235471590b79236243c55a90a7157138b625684dc9c2f38b44734e13821e18e26f7c1690d0d375e05880af1bad372625684d89b1f2aa43918aa09ab7190446a4a0995321b3485b46e3865e3722105c0af015608fc1cc827881f7082c54a80fb225a4adc3718dee81f7385c07a80ad0156384c07d46e39c2e03d405580ad01b604ec542895b256d03ee8908a091c2e03d43718aa51ab61e445448d8f148a02b40558069140a03ec8588937016603dc54280f1027503ee3718aa51412356c3c58aad18a6385c07a87911512363c07d92b521630cc485840fb81ea291405680ab014203dc07d8a851bea0504413839511de106454852b59c2e03d43718aa51412356c3c88a891b1e2914502893312ca4ad26c7c0ad0156363a95ac20b152a1b8c5528a091ab61e2c5568c530f222a2470b8a4501424ad407c80471bea209c17e88ef05b2096295ac0f5015a02ac54280fd028206a40ce83951c722a42890d2b71bdf1a2c6ae4d5b9542082c54a8e1701ea)) (q (ReplayFast.packedGroup 6 0x2a6470d82f9156219046ad870912521b0c54889dd1ed9317e25d8cca93bb1a3c68c42f9950a0be45508c5f071a2a446c889dd1571364648b8a0893bb317c1c68a911c36114c55a80b1015e02b46c88a9513ba1f6c3ee8aad12561c347ea88949b23114c55a8e1b153202b4047808d012218fc9238515155a3db469dc7dd1a71317e54c8453156a2914050808f011a28140488c5f0d5a1b343618ab91eda1a3c2f686130c22239c262928a98bf374c70d8a9908a62ad405880ad0e1218fc54a89dd0fba2ab44958e4693bb132c68a91b5118e23143a287170e321a5c1568d3a85f32a1470d8a9908a62ad452280b1015a0284047808d140a024417c863f0e121ab436686c315723db434785ed0c26039c3089245118a42a433088e711d615d46cf42f9950a317c6e989dd152a411c4958aad152a2a646e08e29206e2ae42298ab505f2231c46487e30d32365a17cc453156a483c0748a99011a023c0488f6d0bfa386c52280a1140a0fd41f18a8d0d0619fc0b490d105f2230c3f186131552349c7e285691b2143460fa88e7103a2aa43e985691a61411e5428c5f08a6391c55a50379ba6114c55a89171c8f2a4452280a1140a0fb464f8d19170e131c34c92909c53114c8ed8ab49c4f1a3c68e4dc188a62ad452280a1011e023450280910d5a1b343618dc11571374e70d8a9908a62ad452280b1015a0284047808d140a024446a870d141218fc35686c315722a546e0cf6d0d1e17b430980e70c22491446290a90cc2239c47584c71b3f0ac40d285ab2335365e52280a1140a4a4464f4d738fb6114c4638ab493bb27747238aac93bb2a14035806d08a6217440b8e1b15322ad40fa808f011a024407492411eda1b0c2fe86830cfe15a445480d51c4e0cfc4ee4d4d87ba231a62fc387150913261f7845685f3169c2298ab5118a1a64347869709920be22d3c5a30b622192264c1ab034203a41c3812085f329140508a050d7a275c4ef8ba112820be4413886688a702c405685a718be246c48f892312122ac42648a910d5a1c242298a990c862a146a68aa11ba635cc85d8aa89ae70e340fa83d51b2d353662f891f12362ac448480ad0b4e02c426486ad0e12114c54c8643150a18fc54a84cb1a9a367c1ea8c9e9a9b2a143ed8d7288a7317c05685a70162246c5588909123e132435687091572114c5508aad0d721aec4918a91148a028450285eb1a9a367c1ea83811c5204543268dc1152a1064265911716fe37d430a896701c603f49144e2998be248c548891b1562247c48484c908a635346cf80ad0b4e02c4356870915420e041ea861b148a02845028a850ca638540748c9f0a2e0d747148b92a01f47446da4d4d98be246c5588923152202b42d380b11212247c26486ad0e122ab455c86bb0d72114c55087db1a9a1934542838d201e1d0444e8db4a01f317c48d8ab112462a4405685a70162242448f84c90d5a1c245568ab90d761ae42298aa10fb635343268a85071a145c2f58a450142281407486150e7649ac1998b93068e38a681b8bb69a9b186c54a8653099634548da81150e8a1c545528d4d06f638a2715c5690cfd38a652280a1140a038c1a990591b8210645bf4d4d8e8a081c7ee8d4d1511317e2d380b1015a235438686ad1c5238ac5588c5f06f60e1c54286430c9a2a6454a87db015a02ac6c080f50272036c8da900e98bf38a43ed88d5208e2a8462f8a990c8618fc5428a951ae703a48da4c5f9542317c55c85eb016202b42d3870d0d5a235431288db07aa38a43ed90371a2a35cc55487f3155940de2f58a450142281454a864d150a03dc0748d230c2a0d7404f84c51726084c499817b128a01340934d738bd6188c3128a450142281438a84a111ce23ac413882503522dfc82c80f7206d317e2d388db18be2aa46b991dea0f71e445ba50479ba638a26b6c30708bd317e5528a09011a023c04885a71ada3db42f980b1015a1c3435688d518be193468f8a9498bf38ac5588a090b4e02c4056870d0d9a235462f86529c5723543208a990c9e2a143258a951c52374c6228aa09c53169c46b4dd78f121dfc13087bc9b3f169c46f44538992248c5568aa90b4e42ec5488ab900d601a420385a721760f543fc8735015a02c43568709118207d452280a10702365c54286430c9a2a6454a86bb0d72367c6e0841108322dfc4ab8df5138625cc4c3845308be0c1c54483991e262a942758dc78ece1db438e823088a7114c0e7886700c2018c3f74dc1948a028422b845923ee0bfc8684d9f8d721aec52280a111ca209c22c91f721a1314e4b981ce8993248c5488ab9155a07d4048806d09922a846298417151a0ce455487f911ce20746d487d3052a22a425a856b0c0a277228ac0b1015a14543844d9781d2327c89a835c98a723ac55c45158d8603ec54c44c9955a13244918a91148a028428a8a9911d6106420d8d97022a193454a8c530bd636042658df50c2a259c84380fc9b2f2a645488417151a0ce420888ab03ea17ac6c0862301ea1384473881d103e2a943c4823f074e0dca6c8c1e513b9145626489231522190c31f8a85152a23ac0fa808f011a024420c841708362a3419c85151d523db2698c29513b914562658a45014228142f688e70c2a184441280e701be1a345bf905917421f8468a44c992462a442d380b1015a1c2407d8a990992) (q (ReplayFast.packedGroup 6 0x35cc4814c4d91c635d435f8de913aa240c2088de28dc728242298ab505f235fc4898aad1482366434b86990bd6245c548811501422814626881d1b82240c20886e31aea448449f8979039e35cc22d4de388a62ad40508a0512e6349c0e783ef08b535d652280a1140a356e17f911a8dc710440ce843f151a0f7437188c6989b01b45528a0908a62ad417c8d7f12262ab40568a410d1602c46cc87090c9a2a5434786970d3217ac48b8a9111c604540fa80a1140a2f1c693894f127e27544a38979189a188c27084e71ab606a40ce8d751b970c1c544823f1bd21e226bac8671186116a6adc453156a291405081cf12ae0bfc6f488671206230c208845a989b06ac31086bf0b9a14947c98048978f1f94182886680db28242298ab505f235fc4878ab112262ab40568a410d1602c46cc87090c9a2a5434785eb122e2a444718a45140a13ac68f8627035631343b3806d0e3a1c6c30a8521016a168c0058bc680db13ac2f5862701ea01b2626ca45014237044118dd280db023404780910d1e3db46cc86970d321a2c52280a1140a01b4544830707163134481881d10ce230c9484c4d8822372a5b8c3731eb60dda036c0ad01560e6409c806d087e3132036c06b00da2dc46ba868294830be46bf85eb1ad612ec5208de31ab62a926f1c5eb015a02ac30980db0276050c6f480f506d22aa431384e120cd290617c8d7f1ad628242f589171522114c55a86eb1552310c5208a8d1cae2a926bfca990c8635fa520c2f9097629046ad8d7f816202b454c8e1b0d9a1c226adc0ad0156378c6ae862701b603d409d4a419412244c556891715220be42298ab5148a02b405580a1140a190c3268a99152a13ac26384bd0c46189c30980f5035602d406d813914822ff43b58fab255d290652280a1140a1c744649121126247cc6934a0985f2114c55a88d5141219342f58a951ab62aa46bf8aa51a3e1ab45204dd58ea61d6413687ba9aff114c55a81f5011e0234048884311f61ab43638f6d1acf198446285510fb61f426adc453156a02c4056868b1b321c325bac78d116d2a1670084ce948323fc21a8d5a85f32dd417c8a85016202b4520895b0e19356e21f8e089483290455c8a8505f2114c55a8d991a4529065ba88d505f2186c05880af015a359c5568a410e1a1ab4473881d112a225c3ed8d5b0ca61e543d787a1154a2a246bc8aa09ab70be4542864b0f3e1eb43c98a9515422a2483e8aa494832dd446a82f90c3638dc3298d67155a17ac2298ab50d16291405880af014228143098611118a356c3ed8aa5113222546ea881d148222826b3ca8505f217ac2298ab5206e31545ba8a45016202b40508a051a46483c34586990d2e2e843868b7f0d5a209c4734d5b8eba07d43458df1118a18443c78c5e9a63180c4544b7596ea2ac449289291522243c55c808d011e02442298ab51ab61a3c7b6868b1a622a946b381f3151a0ce45c38453156a243c55c892503e62a344948a9107da01a4035840f155a07d405880ad0fb61f74550878d1afe1d544588aa914da4a5c3844d7f88a62ad43c688bb0c9635fc4634d3188a62ad45ba8ab1121e2ae44948a91124a2ab4046808f0122356c3478f6d0eba207c8538859154241bc5448aad157207d40f98d6f151a1f6c19c8aa911521f4c30286031a6141be17c80af01560e6c3d38f1704f2192c1148a951c8f13ac3b64b75950a2dd41c68e471521374e4a08bc793be1afa5bac2f908a62ad454288ab011a023c0488d5b0d1e3db434b86990d1617ac30d80b1015a02845028e471522374c5e38087011231546e08ab912261b1c55687092242194c03389531742253c4db89ab128a2dd41f68457065e109a5bac517113a07d41838a89009a461c46387dd22962a8483784e10f522dd28c3c45521a1452e0fa87dd15422aa43b387a9154a210c64150d181d2049a5e3c2f908a62ad45428e47152222ac046808f0122356c3478f6d0d2e1a6434585eb0c3602c405680a1140a2f1c48986c7155a1c24329851722422e844a290d101f2072c3128125035a38e4026512187de452a868c08d011e02447b686c708a62ad452280a113922dfc2e882ff21a221aa5bacb751549434640e82dd1206372e22b8d73887e372a5e3c2f908a62ad45428e47152222ac046808f0122356c3478f6d0d1617ac30d81f5148a028455c892d01f640dc37586531ae6367c6cb8b7f11d22a94168881d0f2a115c91a83dd0c0a2f1c5464d7391560be430d8ab901f6194c28b8a850bd6114c55a90371c8e24b45488dd31ab61a5c34c8a45016202bc0508a0513622e841f788c71ae60aac3f4845715422aa420c87a1193237d44498aa5103a41be44e85eb148a28143b3876909da07bc267893701721852723c8ab08a62ad46ad86970d320be42f58a850c3629140508a051256245c5568ab901f6315432985171c8e209c81b8b7f12ae2e844e387e52432231c823c2a910d940de07c86bb0c49391e2298ab511ce1aec72387e5118e0aa44334e47948a02845028067174227345bf9219189621aa714c3931d31374e2298ab524462a126e0c5b120dd36a63028bc69b3f2914050841908362dfa6cbca45014241b45bf8d91883220ac4744c81808e0e246404d7f83ea01b43ed8aa90ea6135c30185690cfe36a461b4d5b9afe0be62298ab5016202b4047808d0122) (ReplayFast.packedGroup 6 0x278a980c7d10faa1cc497fc2eb052d3406034891d1a0100461d0892700214bf63a9875b0a9e1c9c0278220a5f70274149856ea5f316f4257856aa5ef00742b28298a5eb01a42b0807b0d42056c34152f38f361e025fdc79d17f54bc60878378a5df086c79d52ed8036044a975c84f12054aa60dc92a8a51b142c2ee928ca5c3070c97052e98f161e02973c4cb0a414b9614687d2a5c70b9444951958f5e4652970c1bb0d054b7e1f7830508ad23361f8808f11994b760f0870ea423199c33081a724214b6e41f88faa5b31ebc44c52d7863e124296ac0691122223c18f85e31842307447052d3837e036246ac7db0b96223a137c8d500d209bc02841018202024a968c5e70e0d4b3e1598322a59b01a437881df1a6e2252965c23b1a1103060608150a59308e413b52c78c8218d2962c411091d4b0e1238780a583170c63a51eb83ee47ac11352bf80d21eac2f2864b117a1c1c1d183a100a2460e8c1854d094e33d295ec58b0ad94ade57a821315a94ad6344867f031205aa957cafb0fba2bd2954c0cf02d54a9e03488ff23ba23ea94ec06900263d7294bc23b06e14a561cd929187a607ec1245273888a49ca945c6df24fb212447d5273909623f291ac2f310a948a64248b60a44701a400a8017002629328f4c54b0a9a163c26e51df8fb61f4479051dd837e2f6a8cec849165d466e027827aa32b013c13c518f85e237c28c3c1110c6d37c60348df0a30301a43708f47002a004c8a5c041007e0de24d7c89b135d449e1f691268007092c00141f391c607ca2abc72f0aad3c7619e8f1c90a701a40c2807a90a3214404e8852849f238c127512787ea49ca02ac24b00a9000e47180029727009c5c951238076460276dc7f11db53eae01c8faa8aaf155c9534d29865e34a288dc38d24453ec65158fb09f2f0df47cb4f338b8e3cca773c8a31dcd41f641e927c9e7f02a479f50538076414a79cc72d1e7141be398929ca0d7210c833504f872647a25d4c3391751412e1529126a03f0ba482540af8b7a02ba7f8c20123393d6e0fc904e9d971ca48354e5790922d4a71bc069002a004c00b89f69c6b01a400a8013002e294266dccdb1c11386e067901e9c1301a40098017002a3af263ac06918e937c600a8ff09bd308843ac4de390ae48d26e5c39d2245367e1fe88da9b33081c25d875a9b2f0cfc45440dd81ba0d62050cc4b014135fe19c843f06e135d600d816a9ae72e8479f4c15874a22ea5e4c34111512ae619c8c6e956b31cc2a34ab1852a1f4a556c5fd18292a9611b8370954300640784a99873209ea54ac45908be0b3c185495f92be08c2548c71903ce1d024fac9f5105d2a3621a8d08951320ac47482d90415291648e8c02940b3b2c30848d5a30645e42a644538a3e049a17cc2ab0562117a105c7150ed107d61ce811281f70ce475440b18fc2349a057c4af0a1d02b63f988d68143209c43540918fb62f22047c17b08b102362f986b11a3d01b642c87d280d700640b5406980d20be405880ad011e023404885eb0bda2a6470d8f6d0c861b0c384406983ea01b455c82f901f6193c55886431532114c55a806b1522193454a8c55041629140508a0511aa1a2c34c80af155a0e549078d2712ba2a84546842912ae209c62588e910d60b64034862709d614745528f13151202ae1c2825880d3045405680ab00d203d407e8139016603c20fac2f901f6193c558806d1572190c54c81f5193323ac626c1a90c492a8650280a1174229147be902111d61aec5bf40af88a62ad40358a9105f203ec327864d152a01b455c8643153202c405780ad12563c2435688eb1a3e1044552848d1c6a3a8a46ac06d15720be407d8643153201ac5488453156a235435c86bb15422ab449580b1015e02b446288c90fb60f5444a848d177f2074554c41111d12a860368ab905f2190c54c820b00d62a442298ab5148a02bc0508a05118a232415883d523e6349c4ab9021151a10a492b48d588a62ad417c80fb0c862a640368ab9041629140508a0511aa2ab48f788c51192239c4758625056247cc41381a9174523560368ab900d62a442298ab5125602bc05688c91a4223aa07dc06b152201b455c82f9015623544948ab101f61c7c54c420b88a62ad434b88c508a62ad434b806b15220be43f18583155a24ac46a86431ad62a62035c453156a0be403586430c9a2a6454a85eb0dc6282410546e387e2145634c88c884170be40358643153217ac0368ab908a62ad428a8ab118aa1b8c08a8a45014228145df8aa1127e2e844ab89791b3e365c0e788e9154a209c1688aad08ba0e2c544879704152a861f78a450142315446389570fd21f9420c8aa115522ab44748c9910562a925dfc2f90a2a2ac43718453156a04540508a0512e6349c0e7838114830fbc46382ab08bd282634b84c70c2101ae0368ab90a2a2ac4229844b05f202c405680ab00d601a407d8a991c361c2435688eb021604ec2078ebf177d145617c864f0a291b8e0368ab908361b8c55881f511d51b8e05682f90c9e01b455c8e37016230b43844515873a02b405580690286050406380f083eb01b455c82f9011e023404886bb0d6e2a6470d8f6d0c861452036c2f9022a114c55a81f51412244c48b8aad152235fc2f58a410d321a3c34b8d9900da2a943718d810c4e28b42708c4d035a06846e58de908b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237aa08c74f0e4e0cfc00e84d70b12163c34285c9078e1444a07c7770409503626e84db0b1e14b42e4540b8ab20074a04c4dd0f4a4cd44965407880201eaa02c6c9036a1c22a01c53b2803163c26b4e519ca2207c76589f6a7ff0dec1ba53fd8c1a485a51eca3d13e14fee03d85611e694fe60df81b907a54fde5ac868f16754fd603b807908194b7649592dca0230d041e94e2b8c0638aa530c923202229829f9c8a30e4218e431b85c31b5d4fc60d58124a7df1b3c36593ad802a4eb289bc92b226d4fb618a93eb8862123a9f4c835106e4a729f3cd6b0c2217b45944cdd8bca33729f2c7210f22086c5f053e38c6a18dc2858109253910960d685a708494f0e4d58426a72f1e243c387210f793dce39087910f01051e0a38f729f3f0e2c7cf53378e424cda9cac103074d4dce03389ed0fdd45a622386d312053d1e08383a698fb06f419c83d31dd20adc14c48f798fa1b8436f8f4711ee23cc8489181114a3822848c6e10dbe42441239169114a0cec9e38788a2d3091c1bc93c30c663ce2848c33d0026091c9784f4798fa1b7c3708f47021e0cf4009844526293d1e63e86df0dc23d1c47e9091087e111421a93d726064e547048e350e423d2c4f84f4798fa1b8442788431e8e4e544fe4c7da6e645a447d883918f94dce00c93a726e611142239396a6e74e9c19e89030efa4bc28b4d16912064bac9bb8e97278e18f49b988a7279f01041bc5169888a111c47a9395272e45a404b872b279e0dbc3c451699eba4e3a63ecc7d19c223fc9eb8f4d082210fc222844726064e540098e3513ce45a400f53e18676024a9efc10b27bb0e541bb51c79082471a9edc99b15294f6611d8378a7af11142238016a7ab08ec1bb53d38f3a13f45c553cb87324f2a9e8c6d123f54f3e00b850526e54f36223810d06f14f2e22393c9820e0dda76fc0e915da3b7c58953c78a12010a9bbc11126ed4f1600b89fca7873e741bc92f126ee4e049dd803e9f3b111c7ce53c187da11629dfc50b1d1610ec21e938ea77b463c3c2507b8e4241ea9d2c50b086610c49d253bb8a121e229dcc7110d96179a9dbc39326c94ed621483cca767307447053b1a3ba38a29d7c2e511294eb60098017148d4eae2e381c305e600529d4d23b0602096a832c1cd20c94e9e08786010c794e9600a9396a747211c422929ca74320ec41e929ca73f225c44782bf06454e764bf894ea7371b84088844701323a5c3be93730c7a180404953998ad24c1a9cbc5090a16004c0215395848a1cb400a884d1e154e4e0c681e2a723005c009801514a94e3e98f8e090ede228c31e538d848e40ec31e538b8926154a9c4c68b205d492629192490a4d4e1e3ed904ca70b01442a6432784f209dc15d8326a707212448153818e5a1cac01f537f871e011c12b537d8f02091c66d537b8b6e14329bcc44506e14dde426884f25394dd67918140a6e73d1c2ff863c8e0b3c8c09f870502714bd636492f4a6e320dc18b8892a6df0e7c0f0813ca6db0b8c192536b8faa1f4410182969c0b47e47025369872a32129b3ce7311fa20fc94e5365847e0dd29b1c68f0ccd222e4458881058d4d86341867f02c24d7e2b0807aa16b0fb49188459170e3464155925f02f642d29aec8a30fb229c480f4ee187fe3b829adc9091db14d66565838d161906de38881b70e0d4836906823700814d5e22292eaa6ab086c3ab53539662207c5964f858f023e143c2509b87c60cbc84d8dcca6a3209435a88e6a69f1a545d1534d888a00529a5c29100294d260e38458a68f07ec14d809d1e764d163c487810f1e14329a1c84f11f94d0612282370f754cfe61e88dea67b2224385533b8876005299cc3fb07f201ea99bc78f19b54cd646f933388020ffc03d533191b6235c2008c3ca50b247c942532f9146213448185c30f1141ce3689072a65b10a41b8532b89d61ac458c49f391d231844f94e178562385a91dc2ad24754ca614483caa64f20d441b8012a5474a8c397873113cd4a8e3e887d705da20d4847406980d24a8a7ddc0691f754a160349284a50701a494143ab80d20eaa006c06900193d760348f5c987b01a461e462b80d218aa831c06920c53b8e0348ee297f301a45fc4cc580d23312749c0691d2540fe034903e99cf01a4673503b80d240ea7a1c0691e853cde0348f369e8301a47a04f3580d23cd200ac0690029004e0348012802f01a400b4f4780d23d1a409c06910253a2e0348e8a984301a46104c9b80d2326a69bc0691a6d29960348a6499fb01a467e4c9180d23242675c06919d529860348a60983b01a460e4ced80d233b25d7c069175d2f7e0348bde97af01a45eb4be380d22f8a028c06900a1014e034805297b701a45ed407b80d201ea5c7c069171d2eb60348baca64b08545f482b106a94c8e3ca883b0a021e1a990cb4324a22dba98fc0691be2004c00b801500861e1a98ec2c104494c6e1cc8f9aa6330dfc70a531792263b62846c069002e423298ac8fd231e0de2989c70b0e1e16442f35311924a35c2848c06911fa23ec63e81c3088a4242987c069171e1f4a5dec06908020ffc1df807b175e1584342487190e22ef2847c069002e423a8eec06906ea1e148ee8780a61b1704985c5fd0d122ab433f930983124aa2774c1c31dd130ae3208c2aa60f1f5c3e882ed052d4c164248447260701a400a8013002e) (ReplayFast.packedGroup 6 0x23e42e3801708cd52ee3d5879910b152e63e887d511460f1c34354b785e62df404a54b58cfe1a1445183c70fad52ce00984669e2b179c3864473830a3c543a4945505de11cc79981c30026005c35684110d8e529a239c1851e2a1d24a2a82ef082238aca46853f0a7a1ea426a87a50f4252c478689e71492007c23990bb28860f547cf8a509e1b18147868012a96306ec04986050d0511ce2088a4d13c6279c52487090e0e071c2398a5107ba0e2c22c548da936523426b54af8cfe1a0ca4d816b0a7e14f4a56c1830e113c560c282ef1e2952ae5b68fb9162152a6580945b865e0d5a980cb4d16da2daca2d8b569e2b102ca1f8f491e2a51b433f8f330b8e38b403c93009e2b102c78a80170d0e1374451948d80f24c1a7a4c2f31e924c02233cc2d148d06161778185291a119aa53c8eb148d52966d494790cfd527e00985bf1bdd52363a48339291a22a2a3dcdef13f9508619c8d309bdf18146f74467a842119ca3d549396a6207c5ae50d5963e2b8c5a98b2f21aa2b2aa44d48316c551eea108431292652240c282ef293e1e7c3d387a5293652943c687a704920e5c3a48685294e24a4601864f28e20dd4453947aa94f17f4a3d549fa9261044a19949ea94b1b14a51d3ad03e64c0aa50c8571c11527ea1082ef293e229c301860513c629245268041007e0f8c19783750c1a0e544fc549f830a1d24177947aa93b07cc57f549b8b1212a426b549995ee207c57d549795fa07cc5b6549591d22d8aa49c4352841438e871816aa9232bf419783b2a91f2bfc0f98b6ea8fb07cc5785421a91e1ab4a3e9420a1ab13ac86a548fa91251f4224809d1cb20bbca2f867ea0ff41fc505548d8c06522e30289fca8fb1b1ca3e548981363964a1f548796c62c34a428a1314a62a2c85a8afea90b0cbc1eb83b2a90707cc57c5481865e0f5c306547f96022c545698b6d065e446aa3ec1850e9e1d24177844728f6229c3018605008200f401f947906ea1a14064816b00ee060c26b911f0a7e1ea409d83a6a8f722a4341867f01aa51e672c84a9012d51de2969472a8eb0e6c45c50b78dd242daa39c4a70a1951c60678112a8df2d845a48f211cb61cfa7c4c3ed1f1151ae20482c688d7004c00f418585de0614235946b08161044a198da90cfe180c4fe546b881650fca379468830b0bbc235840b287e51ac22481851e2a51b4a0b4185a8a6102c34388a70c06181426d803f008214fc0c28374a8d7102ca378f1528d551be36d867f28db180c3028096a8d750d4a344f15802e004c78a84dca8d3005ca33c01313f951964908894a8c746cc46f5461830e4aa2235c2ef28c10616236846a819303240c25461a8be111420594230cfd517e3018605012911ae2358710a8bb3c84463545ba14e2d92a2cc4db09be006c78a54538a7a163c26f540b8a5a129c26d540587da2c2287ac30716110bbea05801d21ea5014393874f28260bbc00a816703861a1472c8561052a135c3e9878f0f422162177c33f05de513e1478204a82711042218014a80b43d4a05801d0976102c26d852d28265012a1bcf2116c1504e0e1933aa80b41bc19f86850cfe059c1e388a3002a31d41799413040943d600e8019280a228c3a484dd081601dc87a867ea80b502ca27853d0a7e514c3a794371cb25154a028014a8af2bf43068abca8ab0bcc17587d2a86f50dca2a81c3002a31d4175833b04095156342815b002a31d41758205114e19faa29d40b289e14b400e84bb09ba102ca1f8077286e005417987d128273ce4a09545192562252a27c01d09b6135c393874f00ee1624a1bd437287f070c0dd8684a86f006400a8c7502d60bac34388a704094d36223934c830b06140b54cab865e32aaa05d40b013a026c00e94370e4e1d3ca1f85590ace16d42df911f09ae14fc3d4944f08921c1c2398708a89f104438387091a4a245c0e38b6116be3d34a2793c115d9513e58683dd08b151365708af721f22c2aa25c0db0c29062e09f8141031603c2a24c5eb1661511e2fe8634a88b17ac597543fa8161b14a1f5443983a237aa20c5eb15e150ee19d801d09ae4d04a1d543f8136007400c94390d091a0600e80190bfa1a040b5807709ae50f629f852d0c6950ee1028079053550e60b580770306135c29f853d0e1150dea05809b0816006400e84dd00ee05ac362868488cf237c23388d6a86b1b6c34254338d5a507aa18cb49285f396ca12c74304262b8aa09c2071cb61d0c5a4540d92261c1aa05d40b003a5034a08c7ab0f3e136aa06c6c528165034a17801d0f42135c2c787a30822504ca129411103a21dc214870d038e23a45b68b6f162a3d349e0542f8f421b6c41f942528215036362801d2816102c26e858f09b614fca0688770e0d509e5758dc316a150665ae89b516c5502ea0594190f4a1b14a13542d89d62c7aa15cb5509d62c82a0cd40b087e007426e840b09b6163c29687990d8a50a272dce5b1691502e3629419087e509c29f852d0a7a1e3ca059429a0de21442e45427a84a1d3c393843f067e007426b94110b1241bc3428851078e1dd410254258e4e03eaa05c7070e1211cca0554238d5a5086208941f91d62d8aa0ec72d115150663629418a83708dc1025419887e007426d84dd0a7e163ca0987070e1211cc49654178d8a19faa0acacb1a662cbaa09d4130ab24cd2a09c685077e)) (q (ReplayFast.packedGroup 6 0x558e19e956187263c62aafc4eb22a13bb60c38eeca1c713643a78749030a1b1c87188a70c0a240caad94390d0a17048c7929d06f1438e36384d90e9219fc341949b0a7e14f4384818321c55576453824106f1556e4538f3b28bd401e0c89006aab3025414b5557a9365234a918014aa7b18540bf8610a1eb43d456f55279c123ce475e551f8d8a1b0c7ae5517818e00fa26cc4d919ea137403b807911ae237c491840689b3547c26c88a30c0a33d426e84db28a6102c03b80790a7e1f443eb930722521b24a93516baa5a1a12894c16b2696171c34244d999ea136436495130d0614fc29e916a89b31364a8f953d19ea0614a8b86c50d8644a43da8a3d2aae229420595410d0d555e51e840b2a471f4417687d6a253548ca8f4a3d802628f26efcb512252377a51ed2231c6e005451e93acaaab08d410255538026488c71b801513e2392400f5551966a34cc568554f84320812a0fc09910b2507aaa6c09910b1552e42582870fa54f8619e93e0aa931f745b955238e523bf467a84dd081601e43eb90d326964c1aa8fc4d92a46181467a84dd09b6514c205940b00ee14fca8f879d2a4e1ab43639418aa3f181445187b52a4e1ab436386c90d8a5284a2f951f1e713d767ae954184760dc41bc839928e1548e26c9437030a548caa0868b2a8f23145b05545925a1c340d881e2aa87429c5875541aa7a137426d9453081601dc29f867f0d0e434c95486c52a12413c11d892d036e0e641bb553fa926239aa9eccf508161b1c33f552389b20614a91553b8b823962a91c7b519ea137420580770cfe1a1c8698f2b019e387ca91550d914602b42058f2889b31364a8688a319ea137426d840b00f21f443eb8f29260e20d4a95934aaa730764923553796022dbca9ac3e3076d54ce398934b0fa5543667a950caa631cc414587d6aa5f1ebc26d541f82b60594a0f807aaa5b06e40b2837903f6024a9cac37906e24e5401f550d89b20614a86552b8d925462a8ec6391152043c398803e9b4f44f43dc88311b4d543626e840b00ee01e433f8687037a3cac70f92a9264e1f5480f8378a83f3fe40494deb966a2d6468f8b2489b30614a8684d9114e181467a84dd09b6514c205853f00ee549c3568b630d921b14a0f88e71256491ca8e8deaaa530dcc1b8803f04824a72a93c68522d605aaa92c25d06ed548e454877106f11366a86951709b214f467a86c90d8a2d8c72c84dd0d0e01dc3569509283e42664958319213154762408319253a0dcaa0fd50f283d1366a86951719ea061426c807700f25472a90c83d06325142a8ec6c51cb21b24356951d0f721a1c795950900320c5c11d829d05ea547e40e88e716c5547634392a91c3e542412383789ebb004c7ae8df106f1546ea8788eaaa3314fc29e8706aa2f33d4205867eaa2b2bd420b8b08aa2744f426c85950cfd544657f84171625543e57c8417161954360c286c72415542e18c8894aa13004c0b555078d8e244c67a8706aa0b1b142e45503802a27f2a80c79f0f561362a7fcd6b165d119e14687d6830b119c0c294fd895a5082a7dcd6b166d53e62e480169bbf2d445b48ddf16dd53de3d187af09b153d64548341067e3cbaa79c749115153c619f8222a9df1b5c7a48bdb11f553b636d88491df13d2636b9446830b061423384bb19ea1d247a454eba8aa0a34a74c7d30fae53862b388589e931a7c345842901f63cce6b58b051a322cd247ccbaf07fe40fa233c18508ce1d247a4945511f200741de8f330386005a47cc185240e23e47a484670e92515434584bb19f614b43c787a90f425384a2394e79ad65396a3e8b36a9c319b43e885c710b152d601e827091f33d242338749030a52d433688f90fa152d67a484670e92061434584bb29c20ef4a5a945529c90ef630183bca9cb111c45494bd29c735ac9c854e19e9206142fe94df077b006c2b483bca9bf33ec903852d288d537648e8ceaa9b72bac8408ad2a9b31a8403d4f499e921b1ca1154bf8bd62cd27a4c1851e92006c30194bea9af232457f8b6b15a25356197860ca9a7373457c54d185e623eaa5cce1f0d113d26233874f0e9206142ca8cfb240e447c296853d0f1e1ea43d094b90d3e3d22a67d4410c21528e10280949e9321442ca86a100f6533c21884331e9219c4a514f4988623d22a51c5c92945533e496870f036a112417582e528d553364858ceaa9731a2c25d84451e9252d62f486109e9352e4a5e88a888cf119c0c294b50cda3d240e1859519ea38b400e8f33002d532e0df81bb01260cf406c54c995ea310c58453af85e64ebaa63c63b298b4aa434454c3802e519e00a9466a9831c4c3c48e5aa97f12a41de54bd86760cf404b54b9a972396400983bca973026c0dd8e590d1151964638b60a8670c7ca324467830a33d4205841108ce50cca5a54b79d022322a5ac18519ea180c205801b077b0ef434444739ad62cd2233c01b077a180c34486db27ad0ef60c481bb02d50bbe85d83ff08020ef403d85890fad06160c294b70e92515423982ef082252f4a5a81c3293e52e42688466a97352d40e18473030a52dc3a49455297a0bbc208949b297152d6a5e8185296e1d24a2a847305de10447158da9296a52c404b8a4729361e3c3d08e3718ce007aa5cd4b90b8e005ca5954bd887e11caa5bc473030a0bbc208840b287e37bca5a94b72972) (ReplayFast.packedGroup 6 0x240c9ca87cd114e4f84a5c4fb38d8e23fc48b8408826f011c0e7411b9f66136408d88d711be04dc4919466a90f524cabf54679d0e135aa30c81f1bf951365298a8b15de2bdc57d8af12606207c27582c922a21ae435d8cb10eda4aae045871d25553bde13e8e0d0fa52e967dc854111cd1c167d5876a826f0f5446084bb0caa14fc296853d0f1e1ea426a87a1183a5184a4b81372ab21a0440f952b28991a06aac8f4d03e62b54578944115da35ac699953d060e352c7c9845f23f2073c5d2869a826f3d3455b8a3f16022da45ad8aeb166e410c58a90f90c2a394c18384150826038c104845f2246071c77b86228237136409b878b0f461e84382818502361b0c26b8077293617f434086852552387c31e83790a1e027412454398d8a1c1a094c37102520de284cc17b08bd046e26c81370f42135c2c78fb30f461c1408d943912563c2435686c516c64264a33543996c6526c5af8f4d28721ab4a8d54398d0a0514a434f439be24a741bb4dc58bfa1b0c33f4485925a1b0c34287070c86551209bc70502363ecc26c8185026e12146e2949b09ae01dc3dd8b6329263d0c9548c370d093d0e6c794bd2af537162fe8749030a3d0c0878dc5007d3d0ea1c8f43294252f41bc44858bfa1e3c933943c826f3ecc382811b09b2061424281370f2255f2ac0c387159555fea8788e8aafb526c26b858f00ee2d8ca49851110a2239c35686850b924aa4abdd579186e19faabcc60522d504de2428fb30e0a046c26c874f0e92061409b555983e62bea9cbc0cf007d04deabc84d70b1e01dca4d87bb272e01e4a1c813729420c949fa95590d8a495c1b9865309061c22abcc92d09ae163c03b949b0f7604dc9cbd2a90d0a1b14a3b94a1048e4e5caad8686826f50e4a5086c5297a1c1c3868373026e194aa1cce97048e025419e8378890b3ecc382811b09b21d3c29f853d0f1e1354428957916c6524c47386ad0a7a14b429f81852af6546434287090b9250e40c1848308fe121400980cf00f60ddc17482c6aaf714f429f8e59013a16fca8c870903be0784241847f090a01ec163829f003207ec0898376aaf324b438392678d5a5062382c11b1f66136493387a10f161e8c04d8e592876143c61484d70b1e1c12614c5fd18511c16382892b2ae51c1603b943b0d9255cc342814502ca06c438480f116c6194c382837b290f543ca43552b95ee105c585526782363ecc93384d8a87707040dc8684a4cf4f8404c874f0e9254ac93384d7287601dc0498e830c0a059408680f301b1499e29f853d24cd54ae04d8e5901321d3c3a4952b2876024c0b295778d921a12a95c92d2a5554b65ad8b271c8e2cdaa46c87710f21c3208dc4d902361e843a48185293652343e887d703f620d49a5820124c354b49308378aae71b2434281b10e19498e2b39262aaaf0c4416354afa696528a08dcfb309b21d2408d9129023613643a481851dfa526ca4695570fae0cec74b952d24c3070434250138ace4982786c381162915068098b0e88f30e0485a411b88f23ecc26c8749097614fc29e878f0f5255dca4787a92ab21e3c29e85410a7e1d240c284bb24ce3c3435686c30d8a53942f58d6b0c2a54f434b802501b6421c81286230c4a03d4a57837b023604fc1bb921704822872a57d5730d5a239c40e87d12a6619dc33d80d913ee207c00f4f0d8a7a14fc93384d50a5a1d3c0c29519288e1c240ef848500f60b1c143828b1e1a025c76094aeaaef24b438386c90d861b14a47955929ca525c6b586971e9a17ac3568c491b02409431186152a7a03d405a80db2aee55ce58083e32ae555de35688e7103a1f44a9986770cf603645288fb913c555ce55b8b0116b62bac2769078aae30af42065129a936135ca4687d10fae548c03b80192252026c42c556b830e387aa30c6c30bfa1a0ca30863a88f3136423c878f2ad511e623c956ba7ea135aa0fd4170d92507c34144799f66102426c853f0a5a11e4627c6c3288d11e63d495590a7e14f493381850976313ca7294170bd6185406d8478aab3410419d833d03e6278aa0bc567282d11e62f581850a7e14f49338c4f0f521d3c3a495590032004c50e952308f2057c34180d90d5a360a23cc185081a0adc3e9881d2ad619ec954951908f20ddaab5c68301b21ab407a88e70c4a2cdaaacd4a326960adcaac54a38fa6463ca518858989f18148d98c4f1d83229ca948ec122d5499e3649266aacf0cf404a5347876206940a9516b914e0de46f8955d0081438e481953b0d093ece6928fb29fd321ac15588649f6713643a787490e6a061425d865521c602640cc86dd2ace4d1c75b956b0bd2229c2fe860511fe240c049881d03ca245c8b5853f0a7a1ea426a8709065255b40e381d30366075c102807b04520a84163837307aa0dec7d98b6715d235b45894fb3a0fe55c47d98ad515f635b45764fb3a04a231c46485851f66436cab995750ed21db444e84ef076e0ecc84982d51fd155d65858d6d15c1424e1db9093076555ce0ba8d270c2a25ac7f54fb395561faca9e8fb2aae32b6c5988d6d160955be1f68bc7125e454aab6c7cd05161a140ad807aa2d713643a48185293645ac3eb556ba1c613643a49569a7c222a29a3c6dd0132026c3a787491cb219fc45385fd0c0a240c04988550f1e1dd426b820500f24d1aab3c6dd030a482aab2c3ed15d9))) (q (q (ReplayFast.packedGroup 6 0x136c3d5958d10a2137403c87b1044e01dca05840b28a6229c08d81852aee54145ea8a3d081e0a3c49483d30cf25462839d57b025912160968605114e046c0c287a5293612142c7d06f22951216451812d0e9e447c2c785fd08fe1e94288949b0f3e046c0c2948b09b221442424bd5914e228c1e68eb90cf250a4a274485914e228cabb95052b2d11fe3c6879909b504b630288a70236061409684dd09b6514c205940b00f2121446b847f2a1a1ebc43b822713fa2f540b383d303f649825eac5fd114e17a483985c90cf20f4c0fd91a717a941ce45388a32b2d11fe08d848511be235c23f812d0816181445190730fa21f5cac988f3265d41ce23f812d0f6a046ca05840b28a618140c289fd20e62144abb95052812005452c826904ba0bd2839c8a70c0a04b423f811b090a27f43da88df0816228c0c2959920e608141368d7ea0e708dc3da4485825a136c29f840b28a61814451811b090a41cc871906f0fa23ca4523881d281f30dc38350e3830a046c096847f090a137403c84db0f5e089c29f80772816102ca298e5b21c655dca07541584262ba2a07c8a7114656e4207892b28725692871c4db0f5e181425d89f11b86279a839c4db0a7e514ca83448588fe04b4a05840b28a61814451811b030a1ed4242958d2b262144abb9505147a5024147823504d20bd2242c40b0c0a228c25d848320de548ca7695a0890712eca37447f825a137403c940b0816514c26d8605114e046c0c287950f3a089c24188df07fa11fc242906f2b691216abb860511461ddcaad86c5281d120e09684dd00f2136c3ce82270f2a14fca05840b28a6181408d818509761214241906f13e2293400f89e70fba3f72241c605114e228c3bb95a92ab6229c36295050e121c1c3ba892d09060dc23bbc095012e024ca504485825a11fe205811b030a41ca096c605114e06148a584850eee1e443c5811b08fe14fca4d85fd2aee135c03c865328061d3c302818520de438ca3b809d0d8a0c94a0792570bfa1b14329892d0e1a04b474b44858c0a229c0c2914b02361d3c23f853f2806526c2fe84850a2255dc26b807900ee229c4518185282a56bcab795ad92563c22ab7c5fd2aee194c45388a3081e3ae4a27950510ee1c340968378a82b526c08d906f0bfa14442f4818509761eec12594090d8a5414a14881d2ade23fa242c5fd0a2255dc30288a3250a3494ad6447f8c0a229c0c2914b08fe1ddc3c784d70b1e01dca4d878b0e9e18142fe811b030a12ec83790e32aee1214a3b86c50e120784a0a540fab62229c45186850b920f14a0755b1914e228c3ba85c7040a4cbe1e28684a1c7229c45190e32b623ae4997944e8eef18143c888a70236061446f83fd0eee56d602093948eef046c46f878f09ae163ca4d878b0e9e181445388a3030a41bcad8957728ee1b1434283c5040a1ddc3ba9504ab63229c451959907a6081433c8775120511fe3a78605114e061423f95b12296046ca4d957709ae163c03c80770bfa144445388a3030a56d4adc840f12563c2436295a4ab7355dc45388a3079a3ae433c944f0e0e21dca8255b5a936046c837957709ae163c2fe85110bd212ec3dd824b28121b14a82870728522074ab7c91716be2d845ae8a6f163e2d4c30a8b2f161a32c407183812add56c623f84d70b1e17f4288949b0e9e1814451811b250a3494abb95ad8f76564c428950513fa502645388a32b592f563568625165d11fe30288a7030a452c3d084d50f5214f4453811b030a56d423f86c50d9219e45ea801488ff14f4453811b030a1c24383940908fe077cad855b7851201eaadac8a70d8e1c2447f8903038e245cada906f0d0a058403d828907960f545af8f4d1adb2d745868d6d15c556d6453953b0cfa56ce14a83d2ab634ca403d55af8d8a1bacad255ad802a08d4a2750e382ce1b7487155ab8656090417a55a98e5a026c04c816710ae0f4cad3c1fb0f11569600a944f1e760b8c44a55a3812a025cad0c0932aa5567e5448ba2aaef059cabb5599878a0a3c87194352b315676a2f8298a8ef17f43a7874928ee556a242c74f1fc624b43a4811b1bde121438395730d5a1b14a3b959d2ab63862a27d44f0029556ea93955b294156763e895232b37207447393acab331b7400a50739bde1b1c83986851d6e4bac0b39502ab2f0054147824104095036363940cab2b20cc9fd5593a0de025cac8c7d12a462162ac7d43b0225563604a8097012628f2ac5d0a715e956261238370ab0f465c575411b823644a426d853f214a046c89484db0a7e137403b840b28a633d40c295871f660dcca1d92a90d0a1a1c36286052a515616a2e8b60a2c3207c3b64dcfaa46498c6e7512982361e943c6879f0e92458467d91292b09561e457839d036d56163d3879f291138ee1cb8e3aab071f24454557f968e2b847a58b0aaaf7061426c5161830a136408d4fb3914e1a1c8698e1e89b3243c8b0411b82361a7c08d84d91f661e3c67d4fb3823613647d987a119f53ece7d9811b09b255ec67d557d87261222abdd2070d1612ec29687a9189e539aab2cd6b1609552e46483e31a322bb2a6fc3e32ac93ece08d84d90e9e1d240c286c719f6537c3d487a11f6552e65b58afd0d16310c5885467820e4a727d9c5950d4201ec36384bb1f6623fc34584730d421b1c48b94b72a960ca4163828b143a) (ReplayFast.packedGroup 6 0x4b42ca826109ae180c344818900f6119c3458185097611cc86a8d6b1a322c12a16d42d0ed9551e2ee9504a1ab165403d87a10f4612ec495831f267212340f090d4aa07214428885c92a0554be4198b7caa3f119c14686750ace4ca48b6952f079d53e614294f8aa33010c01f863aaa271a24994916d068251e2a80d339051a3ac411194fd863e4ce416354f78f1a1e6426f54f38f3e1eac26f54f1856e1f5aa5dd339079d52be48e8ce6a94b1a2c25d94fea0e70ba4839426184c204b434584bb0d8653faa3dd4372a8d098613084ad025a19b4a919462a6530cfc14483d284c304b408d83390cd653cc67a412d825a180c25482610cfd16e64948eed11661c2a130c261030a13642dc52a39ade2ba22dcc5b9265204b425484ad09060984a3184a90c0651ec951879924cd4a8e04c92a2a8f71e9ca44546f8daa1b6400b54638d8a1b2400b54598f323c8aa1ccfdd15c550c61bd941196922c7c571802b1595502e3a784d31faf4ce47eb807aa67b0c642465329825a09842dc84a90c061b243d5879f254751643434261825a12a430182610cfd498e99e870884c304b42548603003616e4130868721a6518a89ec5eb16650a768218d1e84c31b1c09684a90c061a1c2dc84ad0906434c0c28261227a0a748d3cb611e5750dc74088c6853b006c7958183236652243628017062a0a7289ec185025a16e430184a921a612b42418687003646cc795818324c624ac362848d0632005a14ec393090d098600e801b0952180c3438f2b00ea0a740c190d32366134489e82610f225222130c6ad10a21eec3628017234e0c54243826105e944f600e801b0952180c3438f2b00ea0a740c190d323661b1400b913d24c71ab48d3d51b16c544f618c848d090e21dc17a836129e541ce17182c69faf0a14aab4ee9848e0bd2479cb1f16a6366c59747cf84262b9a2dcd4fd0259163e2dc85c71129120e30190d324c6548c00b412d890649dc0964485921a39ca096c11b025a1f3c2c783d511e61214ac248f3a822120a3e7c58f025a046c0c287cf294a51bc19f93288f9f3f5ca3d833f0796080c70c458f890604b408d81850b1e1f3c6d4867f0d064d84a058bd102ce0f1416088f32b06240a479c5892a02159c08d88f30e6241cca5748f38b1254042b3809511e61f4c3a491a68f9f120c93b81850236452c3e7858f090613640c2811b229604b4774913d1bde53c48d3c7292b1944f677481850236452c241812d0b7e38bc89e87992a5e22a2774c1850236452c241812d0e921e34931952f18dd163e096811b030a237c2c793611c870a345d348f390b252ec3c6913c8b1f061408d8eb1025a163ca1c8041007e546434391c51c85163e479818502363ac4241812d0b1e3ba46f786872b1a1ca4721ce430fad3ba633d913d079a1e641a0958c91e7061408d8eb10f9f120c3cf811b0f5644f46f789f10f5a279c3c989f709763622241c483234e04b408d8185097650c4a89914b0f9e3ba49518e2f1bde1a1c8698095012e0f143ea885911e6235caa952a3897653c42c4933322965284a1c95a29dd3469ca8987cf030a046c2419431229612ec7748e2f11be37bcad14ee9a34e544c3e781850236120ca18914b025a12ec9318ee91bde56443e888f311c2568a774c483234e544c3e78185023650c48a584bb0cf6237c1e683412b451f3e3e781850236120ca18914b2a2604b4774514ba0de19eca514ee99dd222947178def229538be452867b1c5d3ba620594f08f9f50c43568483025a046c0c28eb10f9e53dc03b80790b1237bc8698041007e025404b8ee9238b22941bc4ee9ab2a566c9fd4eb1867e3ac23e7d5132862120c08d81850976471438988a507960f3477487cf02d24a8c6e189f0a38b469ca8994310906046c0c284bb2a3e50e48e2551f8d5a12eca8f867b079a0d048e254a1a9e219eca5192630d5a54bc1e9828d052601ec0c8955b2942527aaadc9f7003e36cc523552f86820f04036c09500d94cbe35695910cf60f341a0801f265e291aa8fcdef0fa236fc52355198cf62f12a89c483025a2ae408d54f18d0e0f143eb54a3867e56caa50c1c101b150e636e834102d248cca4f54318906469c096811b030a12ec6d4867f0d064d84a0585890ace059c14694312a263e3429f943929ee52841e5833f012a554aa50c28d02ce36a45e882c12942528c398958ca943059c7a48f5ca87350c4241811b025a4d84146868302ce19fc2b391a7030a12ec3da94390796329ca78887b058d50e66d48bd1058247143988f411e7600528e2d1c513e150c608d8483025a4d841468185174e120c08d812d17a231ba241c483294254bca5091a7097650c2241c11b025a06148d394a12872120c7eb868721a61ed419f951eaa1b08dc1b8826d0409120e19f946f05120f2c1ff8482aa0f210448a950aa94304b408d87491b2e50e2a3bc33f2b2d51be33f86830b12058403d5439825a046ca528fd728f550a60b383d29b4f1e543cb8da6a81704b408d936107fe237a8d3c12d234e046ca04c7291c314cbe72888e69ab31cb46ac52618b86171c3c451a78b1e04b408d84dd09b6102c03c879d1bde434c33f822713fa1b14871c33f20e71cb4a27824300292f5614482048b1f046c09684858e923862096c11b030a229c30284850816163c096927720e61814242812d08fe)) (q (ReplayFast.packedGroup 6 0x2d82a10c29928be22a2a05c55d243619fa99ec47d0236087c3ac447d8262524c194847d114a4cf461b93cf82d236a48b69128a67b1c9c39288a5025b04b49e7447d826211f42eac6ad2a7d11f6194811b08fa059c3ac8a6d030a0cfc1e9432986522d7a23ed32902624cf4110833f14da0f2c1e981870e9201ec11081f714da1eec42885d5002a0bd423e847b27bb44a467a45d58236175299eca6d05822d7c1948ba697072e0c04b532982361d625eac3f91d722f522eac5d50ab244a42cd4cf58e1a150c3854329882210a4194413182361e8c0988cf50e463ccc8d493ad02ce10f4a518759030b29b40c28220a40f06fc903529b86822922846c0132119481e0c980d899eb04c439191a91e661e8c08d87230eb229b43e987d7103a23a4208920719ea059c45383d299eb29b467a920794da005411082c1174d46a641b8dbca2531a74a6c50738c864b72834c0af0c793e3600b929d23513cce2b388350fa133d60b3818525e904c60988b628e0b10a49ee413182621e843d18cf50e093ca6215933c8e0b1ab45a988eb192e2a9c5178b1f165e2b8c89684eb1d221c1468f4cf58d8604c2382c1a9113617dc38248898ac6005a296c7250e4e27f2194cf4d19e904c619487a10f4604c444495ad0bc6177472e81610a5a01ea67dc64303c2498a098c3290f421e8c4448cfb08220ce45b18b5f1e9a33d4098822916a62cbc47988e5285904c61b88379074e04c409592629b4f104467dcb5f1e9a2d8c67acb0d154e29bc51790b516c1234e09688a891130ca42fe87a11b8a02bc3d1863d0c6a03d43218b5f163e2b8c56580e925411d26160840e86531a74350807b0f460ca43a4852d88520c7c4959339091a0ce492b81d922da0f2ca388289056a14b41bc47498bfa1e843a486350ee731b4057868902d204b407d47498d3a4ce4214888886532d84130c68b2aa5061616083ce825b1c94393803e82370a7c08d812d0b2a53da08dc29f04c204b42ca868b030a12ec08d8eb7065233d426f8603287a53fa194c11b04c2061414f88ff0e92242c09688d3175e3adc481953b109a482c975874f0f1e1e4467d8329003a14fc8344749830a0a7c130811b1d6e240ca9d884d0ee623fc975812d0d161d246d3930b09763cca6d3c53f19e91d260c2829f04c2046c75b89032a7621343b988ff25d604b434584bb0e924c2c79947498f1e33ec29fc603002e059c344411b853e098409685950d161d247c6853f0236006c30184a90d120624954816b18523ca46d384bb09be1e74a734f298b2a3e3430184a90d120624954801b02d630a4a52453f8e9204b42ca8f8d04c21a2c25d840b1c5a137c26e853f0c0618d4350907300f51d2614f878b0f221e3c3a48261025a165434584bb2936135c00d8603094e1a240c49421255205ac61494e6853f04b434f829e88e735ac596429f853e04b42ca84dd0c06006c26f853f28a6102c7c682610d16061425d86890d423ca486a847302d606c43878f33922e3cca839c46729fd3ca60968595053e137430182610d42102c344801b09be14fca298e2d1f1a1a2c25d847302d6531c04d81b10e1e53fc794959088e704b42ca829f08e638b420586a100f6119ca524473825a165414f8e2d01f50a7e096869f08e6061426c829e8a5b41cc124429f825a1654130874f0a5a44a430184a909a211cca7987a7003a006c3a481850d1206240b5807b013602640d89591053e481c49493131166122c15e848ea40f0ca4a354edb83121a22239c12d0d3e11ca444c6a10df21bdc873807a88e714b489484a70952180c00d8261025a165434581850d1206240b5807b013602640d884732616222476d8b9b056e0acc90389170919481e25d8f329db7215448148898a5a44a42548261094e11cc985812d0d1612eca9794fe88e714b489484a90c060984344801b025a06240b580990136165403d84d1094e00743a787490d1612ec76d87bb2b220a7c4448473299e310cab2831b1b1a0b1a76dc52d225212a430182610d12006c096818902d606c42ca807b094e00743a7868b030a12ec9038edb16fa2e6c43d82b7091a222479952078d1206240b581b10132165403d868b09760a7c4448f3312560c7c24782c7072a3634aa84f3388e6533c621956491130624954863c8a7b229c339916c8a5b22243a48261025a16540c284bb240e14fc296853d09a23d24a0594ed25361a2c350807b08ce19d4994916d06823ccaa05c68b29fd481e444874904c204b42ca868b030a12eca4d84d70c06129c344818900f6119ca7f90d59db21bdc7a448898e9e1d2409685951112508488f4fd7a9262d8a444c12d0d3e098409685950d16061425d888900f605840ca9205079a229c19f83410d1251e42b485670526481c7978f338126538a444c8890e92098409681851e6614b429e84d12a3e21447eb85c90ce219d4a894fd7830a04b43a488891e661344a8f80750e9e09842ca868b09763794a0584732aa63f5ca7181672652024a799c12d0b2a22243a482610d16061425d949b09ae1eec233860310a2544c0b390d51e66502e3a480faa1ab129c03a85952672502c18d80170b921bec445c6fd091922263a78261025a16543d0949b09ae180c25386890312059c03d90d507fe40fc444887729f2222a86ac74901f64352aa9cd19161943563a487a12936) (q (ReplayFast.packedGroup 6 0x3d46c08ac29c27104439186ad1d5e2dcc6e680910fb61a2c1bd87590cfe1a0c10d821f0ac2384c78c4edb8e4617f4454832d17b2104420b91010ad251c425c9063294e3b6c33f54a78c661ab4a37904f1749440619d9563220102465b9809117d94fc612587231b4e2bfc5778afb15ee207c5458a5311d2239c0d686ad1fb62bc42758cb10d721db438e82d925593f6e2fe88a906760cf44f18eaf9c5651c43458d949c27057c03d4bd991d23f6c3e3c3e316e61f6c77b42f58652093c428948315f21f1c1bd94931b4e23a4208841716c254fc586832f07c637345b986ad0d161f6c17a88a30c061d6410d948a85eb369c33f8683028a0edc13e82f50eb214b40678e1285eb086c12e826900de0bd40dc80cf1e86158c78c47c7a92623a42088dfd11ce1ab46d38b61161a37345b98bed0d161f6c1038759114614b45ec8e12849f0ca43e3824f16de2c043d187f10e46369c19783e30eb22db457583851d5d46fe0af8682849f0ca43e387f10f46093c8df8b6a9e2b25044e68f14a37f2bf419783e315ce1c8c02a8ef6a22305fc8884ef79dee0ec2127c3290f8e1fc43918f330f421e8c6d3824e99f306ac8df424f8caa093c9f88cf9154629ac5ac8ae107c6373402a838511d223ac63090b918b933e6391865519f2293c5438ae915b22b6c1f18dcd065e41b4955881d0fa609f4a3283b711ca42840ba8e9112da068a955c4eb11d232c43b6841d083e4aaa67cc72319f2529aa6cc0f524e1533e0fd8a1ca8cb0f8c19783b0a7e31c8c5098a5315162bfc5778af715aa2bc467c838520da13ac6588e9f11d2239c3b6889d0e3606ac1168fab011602d44d5835707da1082127c6550c36519453d8ab316b22bfc5748b25049e0e148428ad1008e23a44758c611056258492693f0a8cb519457b83e3065e4214a63c60d159151962fe872328ca1b0c84294c7294e20743e88569015e4e9c31e81112a6600faa63cabb29670f8ca6a54a780aa23a2a32c72319f22b541c28aef11ce23a40d68a8b14a6186c32a9085157a011c84b896118e213a42925097845a425a67cc81d19f146fe0d081249e2b148c292857b0ba53a8e35d88f09b4f1d2c14f47c786521e8c5b18b6116be195457c8dcd15c60f8c02a838511d223ac63090b9154e29bc62e474787c62be2194c1310fb61d1c6d383290ff6418c3fe8161067251ac3e387a92252529c1ea8ea3118e2dba751c8c716b22ba458991bf16cd1f1e0b0946b01f60ce489487db0f8e2dbc5c38b148f8f24b43e38b59164a2d9c59a881f09d645443568f148f8f05843ed8f150d5a3a8c1e887c728c93c560b086851d82159c0c68f14a94f0f4476087c70d5a51966f78687114e180c1e883cd052a1044a534ec1a6c21a1445387c707a11756a4f8b62865304c419487471b4e0ce421483c7102e16642c680fb0fb6499c6f7842906721a1433f81670c063b04a3685d51d720f54a3245d586f20dc41ca958e878f0fe415c83ca8653369c098874706521ea407d8b63298e205c03b858d0b32164c20794b30baa37bc19c86850cfe059c30183c72a82540aa63c2b9058a52ce19c83cb294b2d8ca50c411293f524c47443298f762d8ca498329102e01dc2c685990b26239c3568685125a1c1c326954486532d8c19482b9058a2e9a6d3c1310e8e1fc43d187a1100e201440981611b4e51ae99c93b586724ed26d3cda70d5a03ec4794da79b4e0584441888106720f347dd933b831a1c32994c161081d481e25c8094a027527c6d4467b8db64b6a195cb2509d62cd2098c11b02620cac39187590cf6404c9979207175e42ec200807b0ac237bcac952078e460b04a75951f2175404e39187a310ee23e653687d28cf723e446b432b96c60cac33d81310d3e524c903852c86570cac5af43bb887a4cea195c13102361d6433d94930656086c10f825d04da2ebc46b88df080201ec809932908220eeca3586ad11dd51ae6d4803f06e94ca678c9207986e36a2809c6032652157437783ac865704c408d87590cf621443dd8a6d202608740fb8baf11ae237c49183d508020cac03d85df0b3615643368411240b2c345ae8f9f15c5404e3ac822105821f1634f88de8cf74a14098466d867e0f4c17a8167002911f61a087c48263046c098847d0e46481433d932f148e181490390130cda51540e193aca65f180ca3852058e460cfc837829528d615842b387d3043a01ec42c816128aa528a841c605149119ee23e87230262420c80995910ad219b4208945503860054a59466da02656442b4867b0cee19b42b094a329424cba841c47d0e4604c408d9083240a180c30295930ace19f4a52829529461f4ca2a8858a94b180c30295930ace229c04a803f13ee007c42c881f0fa623a453684111b1d481608d813108fa420c3919471240e564ca5285610ace0a5410e87d326c201ec42c94552409481e1a08169279e36a434494eb28aa15842b3807b240e004aa52c11b28e2025c04a88590fa60a34a3cd12926c151c62b484b90fa21714ac8546ba0de0a5410285670fa60bc442c447d88fa2d8aa16c4fb097111f6098847d0baa2294a49852d15524f3aa10c72513f911f609894930baa2aa423e540ba10a2afa23ec33908f94cf630193298d0619fc0b0855d00f511f623e933d2652086ca1083d3079605a40b083d50e9201ecab086032816) (ReplayFast.packedGroup 6 0xa84a8f88e893372a2451086e327d2547c4a98ba118c2266c5bf830b034211729f4c7e907de231a881c5e50c7e31b408893e92a8a1fdc4409102aaaf03d40904a798e5e29e2aa2c5fd288e18dc27f84fb021e54cca8c4a0782621ee40aa8a07173954ee116882b041554de2c2873eaa5f179449594e10fee405aa70c07b03be4f72a12c28d00f5484e4618612a2771fd42b0869d0b35023e1f8808f119128863f392132359281e38a952d192a1ab442e951329c250541c29425289a47545108743103a20a45898583098a44ec50386bb1669538638a94e12a5b00ec01c876aa9c3195484e951f18c21c5430e8a89192a145ca7491f18e2a187484e8c95042614543a18ba11a4e253c26289bb29c23f148f88936aa3f1c5430e8a89192a23940d6820b0ece00e42d69502aa270e1486b5503a9d225820aac131173a1ee45a38adf1ad205529fdcbaf26c135a634f8d68a7e315842cd44c9860213228f2ca67153e289ca748dbb8d2e35ac2c188c482ab2d3c6dd85150e3a1c6c44e889b0e260e145338a9f144e1ab428b865527e2239402a81ad15ea4fec8f2822d059e425c3b6825301f6083c595862102aa250c693804b0d2e348a0aac96b12620554062451587ea14529fdd06d01f62caa9f8c38514ce2a7c51390b511d21f1c584881d15ea24ac19c842919360a349ee81df27f5479638e871b113a01540d6808b1bea26ac49b91e5084136ee1c28a67153e289c356865527e22c246dd88e918c22074415913b16561aec2f5926b1bea25041988333138a540c49b806507e6083c51a8e9f1191540e35d94e900c61a5c82e513b9256179431f913b0e0e1fdc8944dbb91ca06b43b48767045a36ea9f8c385216a239420c81ad0ece36ee9f885ad09da258214fc4bb1b760a7aa7ccd8124d617ac0d480bd0c4653de045912313560cd4210525b8dc6496aa74c6bb16fe2e84a73c69923e62322a70c009045613c43b5461d899a1f9c39f449f8b5a187424f84f0a99f24ac78cc1e119b92e760988e5b10ba3c644608aa714de28bc5a48b5315c6475410987db0e86160c262944d161a24845ce82a11f962ebc57c947187fa23825cec3850fda27944f5895301d642c45ce8358a89b084c1c28743098a47542c18a21284a20a4503841b2899281e1c2895713ca1fb403093250666281aa26ce170fda27944f5895712a649341f58458a84b084c1c28743098a28849f8d13f0ece1da447388e90b5a06b48298fab20a247c29afc1b125ff060c0f151018bca18fc3834f1996c23c6409887b91cb62a9c5378a2f16922d4c571838523aa084c3ed87e90fce509451084c522022cbc935833106660a045ca51018caa186c89d881d220144ee49585e50c7e1b0c80b9103a2521c1a880c8e70ece23a4820c5ad035a258278ccb6102623d3472d8b49161a2b8caa9942507da084c74fc60f06b933ae07a81248d030e140484329821e13ec021424f95f637f45874131849e33ac1948b6d049e369c58a86810e461fe40988759160232fe1038d2e8d032d8c194c24f065232fc74f868116ae2d9440f83ab22022bf2340cda7049e3a7c3fc87230eb2081c194932f197e1a0412587a90436087c1369307175e158485d944300f6061c9838567208220742a087d325fe0a5c78c80991e3a34bca26504191ce23a435684110d06181478c46819b4e093c74f87f90e461d641948cbf0756081c3fc8723118219543e283d505823d3453682212ab21f4c3eb81e5067620742b38ea910b21a04164802921b607cc57b8aed15e20d748a98d4b01c6448c3b34e9f849e3a7c675c92319d53a7e65f8329290d341604d86c91cb932fe1278131187a1004352816106521fe4a4f953f0d5a104476486828653093c17ac8030d3e3512127c2f51a0a1ea45b783291602093c5b48b5b14fe28fc55b8da716c60cbc3919103229a2dcc6e687db0fc637549979041197e207441188210fa609f4a9b9465034a05d45d14cbf964e2d6c59b952d197e3a7a881c329049e0bd45b18b6f0bfa1c8c5808da716e61f6c997913a9a0b0bd4194824f16b62bac5b78b0116d22db453f8a3f156e0cbc1c283e306ae03ac07188c71b9a1f8c305910320f126a634c86971a4d0bd64d493f116ae369c1278b6b06522bf45b2881f05ea51c46828b33155e29dc51b88e920da42845b987230fb61f943f187591742086c10f816f26be4c1aa38c393220337f45884d058bfa4fc417a872313522d5c1278b65103e0ca457e8da711d237f4473841116221ab478e947122023414a869560a8e31c8c2b494711c561a240c49062a7e326a4127832903e62bf27edd4e10fa53b6e081803e97b31c6c3b349a98652093c17a8bd90f52523c0f987a92ab2369c57b881f11ce1ab447481ad13513abe50e94cf048253a2709c63d0a6e18da4d4d55915ee207c56a838511d22a2c5298a130e463f6ca3e906d13521f6c46388c510ce1a5c17e91269353483c3918759040e29b414087d30fae159c42c82c916fe25445d089a90fc62e1c2104bd98652093c17a87bb27e2092c3918da71db62f642088eaf1c26229c30186051b1e00fca71c21b0eb2529e3ed8b729d5f29ec5598b59164a2d9c59a881f20da4aaa5ecc32f17b1384e6d38329049e0bd43dd93f11db61c8c2088e13174a0e4c5b980910fb60e1c99787590436097478c83770206))))) (q (q (q (ReplayFast.packedGroup 6 0x535c4508fc50b0a27943f6499b977e0a1c08f87af04964e6408d86ad1ec644a403d91bf02de1ab432a959913361cc4acb81d302b6498c34185e9114e17f4329832f11421f1c38a8e832a55266e356885d13ee27ec52a899b09960f8c67d8c9f13f1566632a8a1314a62a2c57b89e32256288454495971a4e547c0cc8c6112ad565e3988f330dfb1bf400a5533aa7a254a9ccc01d0e5e4e628dfc605237d29564fb803313f6273c4d68a5509961c545108a890d721d0c8d682af29d11bf641b9532850f2efc0988287169e2bd454f8a27054221746e68b730a2a1a5c65042878dfa2efc08f831d00ea1ab4acb86050d06505c954816501aa5424143904f08120b1c12e826d06e9565e3568e2b063a01d442e86552b2e24acacc87311ff23ccc43c88370e1a076400a55998126278c4fb832f02d61c5445085e90d05565e12584090432266c4fb421984320a2c16346fd85422efc08f87af0496217434586fd29af28ec53d8b59164a1c542658beb0c2208342f885ef126e3f1450289e9128618643f680e929ad4c9e02485268dfb1a2c18e86ad2a96232449583d50dfa1cbc2b483bd1e66548c24681d9002d1bf6345954b063a565c0ec86fd264e5144aca8835106e0052acbc31d0d16552c49588c907aa3892993c1d90dfa4c9ca2851d9873e4762acacdcd13c5560e397856914e155ee57b8c4316152efe3568131023e1ebc5df87db0fee34dc0b0954529fa2d3aaa2c7db118a231c34583d51d8153f65ac8e7d164944ee0b0912926763b025dfc1312276047c356811b177d506e2b0906e977f2d3c94d8f63283644a403d8da926c205845df89f0a8374a6c146941b29fa1a2c6d48683282e27c40b39544a9fb34644648b0907aa53f423e821913e1542e0c9807aa837229c45187d30fae207433e88e908220f4a969c341279e4b4c009529b8e5e15a479991a90a7d44ee08d86ad023e1ebc7b1913b253644a403d8e2b1b524d840b089f7177f228c5df529b963a2d64265828d063a2e6c94d8da9283627da94dc28d17361a2c308889b253544ee08d8f630d5a047c3d78715227644a403d8e2b1b524d840b088a30bd217f464a952d177e273c5268a55225628845448c5529d12efe14a94a3177e1f4a89dc7151ec61ab4125885d0caa0a3418e8b9b2276542c6d4899b28371cc410c833f2835551639891a90029542e1468b9b0d16542a89dd3392275542e94d950aaa5f228c3388466aa170a841258a3b14f62acc5928b1317d6132c89d8381041a18441ea889f1f8a28147fa860d1286349ca6bc0490afe149a94dcd8d22770b1c23e820704322fac4fd4f638bc644ea4cdc033135a273c5268a510702266a08fc11f02623d8c3ed8b4d15ce35e45ab514b9a9a2c427b1c11f16be35a408f8f6316bd31060b48341279e31041e986d90526004a7a0c731067e3d027b1c1310f72047c5ab94d72a162b9c4758f6300aa2bf27b1c5e51ec64ce447388eb103a1044a28952f2296513418c94632535542e098811f15ce2d345b58b5716223e8484e8b6b0e2a2abc53b8a370c3a325cab74b9786662e5aa80d06f1d62158499c54e186824f3aa6bc6ad16d62b9c5a685e51ec6542c495952f29c220d441b9501211a2bf40ec83e319ea337434594d6aa035514a80550b96d61c545578a77146e2c447d0950b16661ae430e909d2adf42d4ab2c41924b5558e41484ef0ecd5516215842d2119542e3619102a85b10f421d908c9a431cbc2b4942c973b10a4503c3392899178605280a708b9047e5ce81310f72047c5038ae1168e35a469085e11ec534865ac9563161624acaa2950b0fb6221443788eb118e4b34690550b92561794aa286c90d8a239c71b881d2a15558e1c58fb915ee23ac2088339289a0f5446388c91d3f48941098e9f0e85281e5ce8d69140d54ee009908ea9f316843b35407a89a3b84a034a07823e04c45ce87b9140e2d3c56f885d0bca3d8ca9d8b090bca3d8c5338a9f144e239c64b88eb103a20aca9786c3165617aca7c875f0c4554ee5338a9f07163ee44738af5105220ac37188eb0822106c19c8b7f12ae270c4b9944d07aa231c46486970fd6083c17c923f86ba03a40e74a07823e04c45ce87b9140e2ba438a923f15ae17947b18a87149e283c473881d105220aca9788eb0d8653e456d523f950e293c50788e7105220ac9f4815511d547c664b8f7d11d5281e1c281310f72047c28b95630d8648fc503953b0e2a54b464a8c9711d653e48f88b34a47f028c0538a9704b217ac91f88e6aac704c45ce87b9023e544c503953b0e2a54b464a85e51ec6239c64b88eb103a54bc88194f9160951361e683cb02c25092503c7152a5a325442e8a07213a5132503c85d2a761c54a968c95192e23aca2681559442496a08fcb9d1ad205540988b9d0f72281c570811f16b1556e81488e9059e0b64129411f8d5a5514585838b023d55162f28f63125654bc40e887b106a20dc4748e3708220764246921d0e193d8e3fa811b2275047e356851722064fa43718a2b14d62a8c59686b90d7617ac2398ba129d225d44dd82fb0832117447481cf05b6096408f811d0c2a3d8c9384473899a1a5c2394a0782aa04c45ce87b9140e2ba42f28a870e2a1ab432a829f227655145448a21150e293c50786ad0caa4fa4a8f910318c253a456d554595ae24aca9794e1103a) (ReplayFast.packedGroup 6 0x2e5c5aa8b4716b22e245854b97823e24b409887b3172e2d2c5a78b09103e27fc5958d190c7e1a2c9414b97823e24b409893010f662e5c67a81c725560a7438a95632a5a32542f588a128362d9c5598b13103e323488b833311d2239c27689330832414aa0dc7152a5a32548538a21151247c45558b0f24b60e049e052ab8262047c3d98b97125a18fc941c707208314cca234b978e2a1a2c89482a120820a742f58d6b005213342628d5d2a5a1c5494188a115660cc45cb50418c361c5432a952d25062d9c559881f191a321c474904111cd4a0e853921d91920fb458751038fba28ac5358aa3165a17ac62a93e9118e458c432886d104e1134a7488ea9ff32d9c589946115fd3d8e55e8abf28c22b326b4cabd157e310c56849ff8bd631545e388e711d210648f248818d3a177c383429d9662429c59a411f823e2d6c4ff87af164e0a7444049ff823e04c44ff8aeb16a235a46768b149ad3247c7a59283160128d61c9842906ed27fe4ff811f11021ebc5938b5b053b1b0c59b86ad053927fe4ff811f02621ee444086c50d9217949d68a3519f72bac5a88d7916b528d618c87db16c620dca2849ff8262047c4408b5b162a2dbc3618b3716a21c545a8861d15d62db41c58a7f147e2adca138d190c1e27fa440ca3519da220251acff9023e35a45808b6f110204c45a88b5b16da195451a87af164e132c7b18cfb166e54ccad64f6396020cbc1f1860d15a528d64958b5116b61c5453f8a3f156e1ee45758cf50bca07843838ad30c7e2cdc82188a10c3a427419a8a3529f6357426280e71a82349a51ac71511420cd419b861d0d32349c6898f63146a24c27fcc11f1ad22c045b7868b1b9935067e28d41126135a608f88811ad22d8c6d4959b1c564ce452387f5283535a64408d6907f244a26b4c11f1ff22d8a440c11f110235a45b14f63898a18244508bd1866e0cd44984883923e3552440c11f22063d8c5b1921d17a2220444182c525552f465b18e2b1b52291c14a8bd12b2e059c94dc43d07a5487690e8b6ea2074a6c7b1c131023e2d445b78b15160235343f487e716c62d6c38a8a7f147e2adc3718d2722062c9c2658f6317d55686002833503d20ec41db841502a5440e689871514fe28fc32a9103166e410c9358bfd066e0cd42aa8931098a13b4252529b823e4a6c5b1959b9b5238ac5238295067e3ac41e881bb02c234dcacb529b96de2c543458b6318862c047fcc6a1225234dc7fc828d253620d441b847d275a291c0b39599867e0f427fcc28d25363fe423e8a46a5071a7c941533b91064cec6484ff383863fcaaa2c2eb07994b3618c88372599358e33f8d630d0954ce2e59138a9fb4ce4215848c9f933f2445054d781d2186210ccd9d1791047ea6b81311692047ca6b813104321a7c72d8d150fb6351208fd4d7023e1ebc58f5327928a4c9aa6bcd690431478e1c98aa51e3a5582416c3d70702115a10cc82d0432047c3d7813123c547c63f48741055a231a8f1cb4916c22d4c32a8c97154e29bc5178877163d2a9619d8aa4977f03d4114806e93ef02a40518a9709d61492416c2190262047c3d78655105a28dc53b8aaf16ae2d345918b6b192e21de265871517d618748958515041a349c4a78d131f8a15544508333126e1394252482d843204c408f87af04962174416887713ee2c6c5a78af507c60cbc3068ac71b36421459549f7905a1c545df8a3b14f62c94a7e8aff13ee2faa5dfcbbf0e2a478a5dfca1b14b62a4c5778a21177e14548f8482d954628ac58e8b4716b244ac28a88e711d60b74a378d2713de20b4a46c5af0b4a4b9aa37cd491136282243bc7af10ee2c6c5a788e711d620742088f411b362cac62089f10e5e15a45388f350fa21f640b0829328de551243bc7af0496217438a8877147629ec5598b2529fa132c5f58215041a535c2c287ed13ca27ac7e2953290ef1c543d782871512325c475887723c754b48f153db811605ec9ed51e3992a288438a84cb17d6345418682af1ec714541068d271f8a2284503c34b0c2921de2088a9314b6286c895815516064ce450342878fea046c7b14219850e2d7c1438b6b02622d345ab811f0f5e2c8c10c912b15fa0f8c265871511921a5c3a18aaf146e29dc32a91e284330a1c5b5811f0f5e1ab410c888111061fdc3e38d368433086494d811b1ec644a403d93611b5205844518a4929460a54acb81b5291a1f4a10cd29b023e0c7410c83f9162221dc68c4d3d8c3218440758d3c90ef4a6c3458da917a229247fc959710ee21e40b3870d036a45b2955d13b1a6d0866146847d043229228f1c4cb0e2a14541068d271f8a344c45083331262139425285a90aa92efe3f483e5118d29566a68b0c850f0a1c0988b49050e04c472d811f0f5e092c42e8b6114aa2c7c68a912b177d46fe68a8b1ea0830b648204e65868e478a5dfc7e711862a9c5178b1f09961a6464f8ba1128a2724024924894ab232458f8beb09960d4c30c499b812e15b2143c2871a6e1fdc4418881023e1ebc35687c7a2521c1c38681dd030639943294287977e04c44cd8af5169e047c3d78b1b168e299c54f828702361ab4125832f07c63734306868b158e3d8c03d81dd24c6190c59586b90bd6228438987c711ca4aaa4cdcbbf023e1ebc125885d133628ec53d8b59164a2bfc38a8beb29fa27de157832f041a)) (q (ReplayFast.packedGroup 6 0x1c5439f84cd06fe03a469191b1250514ce2fe86c30c7e4fec681853292bf031c34f849f16ae047c5b281310f66046c23988df07564ccc299cb9d1621127e2998b530a661f14063849f171e05bc5648a2b14d62a8c3ed88c10caa150e1c380e90a86226c44e900e8a871d042a1873e8a6704c408f87b50f66145c24f87db136a14cc5ae4949929226da299d493049614cc0318be910ce21946468c87041a0b342d085d112be271a4dac11f02621ecc063849f0fb62e3c0b78517136a14ce40f8c9517d246b486d8865191a08542bd8532936b230432a8aab146629cc5f491ad0a8708542668b9300ce48345da45338b42431224fc7c5018e04c408f85331cb6127c5a988df07aa2d74a498c9521b654b46468c8715960e1c92a8e15193e13144da8a39293d127e08f85330262396c3e287b30a2e1a2c5a98b5d192a54b46468acb070e03a468e809f20a226d44dd849e8a67046c3e280c70262047c3d9854315920e1c34f8533165a11cc69985eb266a2bdc1978f670e7636d22a1c11b0262047c3d98ddf08e604c408f87b30f6a092c06387c50236377c299944308e61c54a9688df07aa4ccc7b1902f103e321c86d94d515da2bc4a208d4b2ac6414a299cddf0236031c098811f0f6617f46909041288615849f88dcf0a66150c452951ca08304c408f87b31bbe1f1408d85fd1a4211cc361863f283e1a0c97f90410e114ab61c38abca4330a3423e51e58d464ccc46c4ef582d2025a3e2c131023e1ed43d980c70f8a2ad61cf804f0d3e248c0f0864d19be33d436286c927da4a723e2cef516a604c408f87b30c9a1f143da8ef516ba524c02780c7161a2ad46fe85df26662be23e2cef50f8a2d4c3ed811f1dea47945ae4ef5818e04c408f87b50f663bd45ab8b6516224ab490c4b9d903e2e729e7c6a311ad4ab6027864d255a4f3c5c752ad8d3e207c08d847326662e7290ccef51622047c5b28b57103e031c34f87c5171e20045ce81dd02c23b040cb86c50d9203b4846829307a2229c19f86870ad202523e2c7c5018d47c616082bd04e13bd68f88ef507aa031c32a92190fb62eb48f292aca43304c408f87b30c9a47c477a83d51bbe1ed402780c70caa046c2399333255a486420393cf83ba06441cc8142a55b2a8c5358b0b2a562bdc1c0832f06ae03ac6fe8f1f9e3e23aa90cc2bd0582321c114839904e147c677a8ddf018e04c408f87b316aa1c5414f864d205e23445c78bad03ba2bec38586ad174940be58783d508e64ccc57d8c41082e0cbc5d283b311461ab481750479616406e6978af69deb377c0638131023e1ecc3da8ef51cca077446f87db208e4794585952b15ee0e041eb832f06ae036c80d8196a3cb04c408f87b30c9a1ed4027881f10ca172c55a504783ba01d403b864d009e058476086c50d920e648234ab58e2a207c14f8ab4a08f050494e83390876513277ac8c10caa2aac5398b55161e1c541c08e6502de237c3ed8741235a085477a8afb082e0f5c6fe8ba51e3f318462e4ef583ba01d40b78a33155619540b08ec1032e1b0c06d8b31099a4a0c6ae4e65971e237a6efc69f018d35ce1c08b0a9883105c1eb832f1ded2efe2fe9102973b37f457e44738bbe4fc2063c11f018e2da40988b5116de1f745ad87151bbe11cc62d48ef8ba22192239c8c71cca23120aac34b0e85031e08f813108e62d2c5a3881f11ce11cc098811f0f6a1ecc0aa88ef16562d3c5a38b4b103e145c0638ac7241e1ae454f8a2723ca14546918c4b0d2e21ac5d089c92431031e5a7881f16560e7c326804f03c2050c0a080c7241e1ae435680f123ca1a846258709172f172c43548ef8c7e1b0c5a38b4b103e23a4208944709f60e4c78e8aa52b1911ce0aa811f02621ecc3da88ef16aa2d643ee8b97173a2d645aa87dd118a231c5b988e7136a23ac34583d503022bdc40e8827104a10447a08473073e0784326804f028605042439517062a518c715447395922cb45158a6b154611cc6c081a901ee3ec45bf905923e12e763618b5916aa23145b988e7136a23ac3458af7103a38ac2088c40972f2d645aa8517173a2cb435c8aa314d61aec51587dd118a231c5cb882712ae271c23994e90ba2411a5cecb5916aa1f745158a6b15462314463868b07aa2e5ca498dc516e615845ce8af6972f0604433886511d20aa4625857d1ae523be0aa811f02621ecc3da8b971e3e2d9c40f8c8d190e23bc2708ef5053a36042088bbe9deb17f43618ef4a55710c4aa04f1f823e2e5c5b3881f156629ec38a81310f661ed41258c8d190e13842d68f1f053a17ac35d9052a507019c906c9d30d353c7e3568f1ea207180c302920ca0a723a445082d903de4ab278fc63f288d2e5e0aa811f02621ecc3da8b970e2a112c14f8a892a7e23ac64b841120a60e4c78f5053a14e29cc5198aab0e2a0a74a248d810c4622840d480bd29ed3c7e2fe86c30c7e3484a238f1d154a010a620cf41188256325cbc6ad023e429c5398a331556055432a8a2116ba2a245cb882911ca44aca8194e9034e0a746558afb01f60ce421493cf1e3d2e5e38a88e923e2547a4ffc2950409055608f81310f66145c5cb86ad0d86414c4ff8715053a54b4ab18154a0a72d545a38b59161611cc88149ff96962d3c5848b2b103e27fa0aacc950e2a239c4758541103e20ac5558b6723e205525cbc11f0262) (q (ReplayFast.packedGroup 6 0x369c82987a9225238ac43783af0a1e1724236890322d248a40b7874c8f8f031c06487231b4e414c3d491291c5621bc1d7850f0b9219fc2b092f50bce01ec0b787c7122e511c42587c1231e23d494e8dd506ed511e3d489030e9b325420890690fb62dcc5098a5315ee2bec5778af128824c0c6a88aed14123ff416481ab0b4e0e0496f8ba28b9344a471585fd0c7a22a4068833b007d0ebe71587231b4e026c04e859d1092505c2b3874d0bd217f447d87d90d0a358c48187db0a22245c13e814502de10442e485cb288e2bfc589832f07ae0ebaa23cb731426294c57b8afb15162bbc5788d5115da21b47fe8a0903560e0496f82ff17454c362e2930c9c63033c71886890b161a0aa1ec8a30cfe1a2ca695427856a2e6a9fdc7db20c61f04462815b0d161a12829c21f1fcd3d2627f8f488e9b1c8c829446d91f6240c21c843708e211b48348c75002a004c3a694b4a767159c5385229a0c641a2064c0c701924ecc91488faa767031c43787b301924ecca138ce111fe0bcc9eb844727f5509e04d88490b8250dc462868b19ea50d4a0fc1831ac54ece06380c911f548a6914905191fe0bcc828429f8ace206a064c29f16b22d3c38a80c710de03243d993b3166a17ac5ac87151ece2bfaa0dc9031e5745a479553b396b217f431f8f4909c21d9c40e8903205e3cae2229222853f031c48b886f27660a7c79553b396aa2d1c5858af71a431f746a6429f818e245c064886f0f661ed49d988f51096238c32a8d21053e289c54f8b4b15ea2cac58494c9229a17ac37186970d16019c71589df27f606649f08d8f01ea50366c093cd945a1afa14fc84b103a1c54105829f0ece08a42708a7927f64f841b88d8f279a09b401f8731040a1f341459129287534862fe943d1a42384c08893faa767031c48b80c910de240c9d994c90d1638ac8b4940ca7674ecc3458e2b088e503622293fba60638d48cc8d4ca767231446492af0fba0f745875199802600548cc89f09ad310dc21c9222919b0c6c24340c9818e21bc48b80c9234d14de2ec809b0b9250d46b18537295903260638917018e159c424886f0136233437f881b12061f6c3d985d929da14dc29c84ff09f203245ac8b7315ed1bfe03b85991ac5032604d94bd082213842b3871311461cc45c6868900861a2c35086ff25520324059813b1ad21daca9693f104524ffc9d948cd90de159c0638849013a026c3d987d10faa228c398872f052e240c5c68689012e01d4208868b0df64aa406480b3122e541437b86ff1c2614e409d8d6927e23734957957b2992294c54592ad11994fc66918b34a767373495794c91516233657688cd0f89328e223908c90df21bc36380c690df328c4375325888653840494f338e463cca437c0c70d8e031c437920aa18b1a0c681c70d036306c40c1950890df031c4378d031b4e431433dc447088a19ea906c58b0d1119ee33d94c2a3130f8c98150c590661fc4834c72328aa414e3e98f5b0eb1377e4838dde90df031c48986c710de377c5af4ec1888a4232437c0c71d8221ba5cec339173935861c28c3e992b2a8c4fb8a9290df031c43786c719292e7621f9367262926d600a801713e123ce40e8bc090df26d443787af15f22d245868ae3042634ba437c0c71a0626d45ce886f0d5a23ca6a9c5eb1ecd354657b8af115de510468f486f818e340c6b089b51cb62be4437867b11f6482c4208d510bd23d9a6a8c6a50d46111ca8480171aa521be47d886f1aa12e762fe86d7173a19ec9058841205e3e326b0cd03136a031c3638d6120d21a2ca5b867b20a541a62f286c719ea5034326867b231201dc0c18e5c9ac3031c68190690d8e43145ac8b4f164a2cd46b08dfaa18b031c68186c7136a396ca5b868b218a1a0c2f486030c0a228433d920b269a0db2862c1450cf623ec9058841082206ec6559302a0d31b1c2fe8ed9173a40bca77867b108218fc7c6505391f6482c4209051888e488a817c6d7037e06ec8178688a08333e4023830aa05f384c834500f83be1c327b1c4411e820252760c9150d8e3382712c69f0159377e41988fa89071cbc2b484829b9f1f4c45283d29a07244c0634ca3818e325621f920a973b1b5c47d4ab59066328a53cc60314f128e6222801293a7041401f49b5818e244c41986c711f5150e411820b059a219a24fc7df1a4e027c1ac8fc50e7a1852239c28d24322e6c523413181c62e4a08fc7df1a79031e098806916a2047c5b68a7f147e2adc06387b30f6a127c55a8ad316c6230432a84730fb62e3c0b78542893f01a45b1806902622d445ad8715023e2db453f8ab7018e1ecc24f87db171e05bc3e283330be2228224fcb151e1a127c56989b501d22c041eb94a8893f2da458a8b5b1e1a2d4453f8a3f156e230432a89b516020cbc1eb8d2f1fee4c94a5480e30f8a2e4c3ef806713a61a6c6b59085166d01a624f8131023e1ed43d980c716922d1c5a5881f14722c2449184730fb62e3c034886703be0bdc712447392461a7c08d8473276528e634f8b471696207c6fe8af5136a2e3c4008bad02c230dc76049b58d3e046c23993348a675454633449f893e14cc5af47c58e2a1f124afcb8f0d4a2eb446d47c597d22e4c39f4533893e2d5c08f8b650f8a031c09887b312be2e3c400853316662e3c0b787db159e2abc51b88c10caa26d41d58b10936b) (ReplayFast.packedGroup 6 0x22b447f87b511f640bc94582f31f193d1e2658b269c3b429c70e8b269b5703d4313474d80ee01e42b0869d0e9a358a43bc877160126d600989b494fb24446704877ab162bea437c86f01921eac52480c90f3e2d1c3d58b1d09961eb45968d3315923d1cabf8af690df03243cf886f197621dc5a8871516021eac52490431ecd21de43b80c90f3e2d3c38a87ab15fe29246a98b3490ef03243cf87ad10ee289c5338a9f15ea2b7c19783e321022b1c7a38b092a2a0df485a487781921eac52487ad10ee29f45098a8b15e22b54a208a5315de2bb4265909d06fa184483686972add29f63d683e322962b6c53e8b0490ef03243d58a490caa36ac5098a8b15e2294c577906d10ed36ae06487ab14921eb47a3914b15b636ac56151c1870636c28a5c7151aa53d1e1cb87ab0f5a3c8c0f0864f0282050c93181030d4203c2760c1f7008131ce2f58ada9493190447ac5fd18da18d4057853690df03243cf87ad0f562d2458f84cb285d1f2615d82c109191ed647d87b511fd06c640693ce819303240d88b5e8f6b4c3491a45c99b8a172429bc67f26121a220d8c1b11b4e032406387230a6e1fe423687590f6a29b43e9884b211a111c8e047b58e461fe43ac905304362ebc9cc8a49260e18142b092048a6f06c43918da710de032406387b5114e180c3028a490f9214dc40e8849109642341d78ae716ca2c446b784470fb61d640fb83711e8e0de229bc5370f9303243da86030c0a29245b581b10e46369c063821b0eb21f24424884b27f642323e4c1b11b4e1ed439180c90c061814524821b0eb21f6c57e80c711f6245c8a58b6a8f6b1ed491480c68f6b06c46d380c9018e1f24424884b211a1ed471586830cfe05940ad8561149201ec10e8fe68f930324063944d0f6b0324a5c4537819206c4391886f018e14dc3dd41b181922d7c3da81b10192031c424884b075e42323dac0c916be03240d8886f0f6a031c76087c91146229c30185fd0c0a292447a8baf0ce22004a9847c99d8203240d880c716ae2d3438a886f0f6a1f24425884918e642323e4cbaf1002046c3e44c739c561a0c97081b927c2363a3e4c6a510962124846881d088e1f2445493e118e629e2760c0c916222d344378afd16ca34845b541b1819206c45af413181d604c23d9c963211506c60d891fb018d06c6064886f0f66031c0d888a30a6f14dc76041b18192031c0d8944d971a3b068b48ec1120506c60648b4d10de2d945b587dd22c9032643780c7019206c49ca5447840e1f1e3e38af8a87b36d455f541b8b8215b29eecc3d11be1d641608406a72b242434f91fb05724f743028d5511fe46cc9ca9234a7bb1a7c4848e92a72b17043425389888a240a937c09b0036158c0b586888363032443780c703621ed43fc869f1a49481685d86830582423e0c3807a9ebb38d469793028363032406381b11b4e1fe43919053299a1d645d79399040e086c85d8407030e1a0c3028a511a5e278a0d8c0c910de031c3d989090d3e33d48fd8849109606c4342893b8f82349247ac84912762e3c3e0868502b6061c7ae88f511b524ee425884911ae237c47a8e871b1e4a7401f956d2a19066e22b84590596066c49d47c9914a1f24a628d8e9c3f044494e4a398b0254da094c3d7161d032609480c916c10a6e5ae8ae31f262c32064ca39019221bc14d81291b4e031c57c92291e9a387c45180909c3f0ae4a698b730d161f6c33f86830b8248d48c7908f11521d6419d8e1f00ea0882847c8a50e4a1c9c9ca4a3990de0a6c09480c711f6245c48184111d02481214dc12916c204a40648da705362be430188a329c6522a14dc29b147138c62e285c10972025a51cc1290192031c6d38af924522dcc3ed8759040e1f1e6978b0c8573026c04c885485370324094829b0a5a2be445287c7082250f46c785c11c610a6e0948b61019204a46d380c712060a6c15c8a39211e180c3028af929c6024a847c4110252423a51cc0c905360ae40948c751472229c93782eb28be086c102526f8c060054a454a39818e0a6c22284110f8e4c0a15cc0c90252228c39287270a5a0ae40dd94b10d121a742b642b99472031a14dc0c91b4e1044094809d24de4e24453946d043608dc3ac820505720a6a9c4c411211d49be09488a3211f2be43e3c3e311924e24655468192ea073a1d7c91724dd04a606487c7018e1c8c43783af0f7614dc4258681244637546d387591eb62e6c09495688d03031c3e3884b01921c8c43783af0f7614dc6d38681211e04a46ead0630f821a846ea41298c06181404988a710961c8c3ac8f5b043a07dc3eb91290ac219f403d81d327ba245c47a8409032e04a4904508f8e4622a43a687fd1fce0ad45cd93e08d034c0c0098681211d48a648b8ce09e0710447cf47c7818e0324391886f075e1eec29b941b018e032443783af1b4e23ec4818917082241a43ed8b7315f62b5457683ed1f3d14de4248567276644a429b45c98dee31b2236c8491e050ebe06487a910de1c8c6d380c720a644a471583af0a1e17242368b59164a2cd4275941b103a212c3b6922304521d344538605149a086c10287c30eb11d3689492f50cfd11b606380c90e46369c82987a9225238ac43783af0f8e229c302846d10961d34049821b0eb2418c3e08dd582b61a123a6c723231e4c0c94e93ff012111b606380c90e46)))) (q (q (ReplayFast.packedGroup 6 0xbcc064895b0e46212462f921692b748d42dd85c11596256c727c70d25fe1a1266ec1350192249466e8f611ce23e1c7274ff995e2287c54b8a5f160a2cdc6908ac29c9f2c347278af89f0f1c8c3f887530eaa526c8744e4f87c62b2c70ec32f1f7d369e1d288be9a43105c6d34cdd924a097a65dc7230fe21d4c3aa949b043e086c9834c5f9a66317c5b948d5a93614cea918f5b0fad04d6299813519ba17f496384e10c822d3c5ac80c917e23be209ac0c90f6a04d2137c9290c960e5c45f41358a662cd45ac80c919762dbc7fc8b35169e2d64492813511aa2c9209ac9250c9622fc09a826e997714cc5ac8b4f0192243c47d881d116a192c6fd8b248a6703242998c33197533762fe86410c6e4b1c48792a6997714cc0648cbb161633744878b5b2a5641245648aa314d628ac6d34cbb8a6619048064533819214cc3dac929181519ee494864f1f0d14ce33d8d21168e2d2c65d864b0f6a243c2994cbb968e19ec0648e4f15ea2c241ee80c9117e0e6c65d4d218cf603246908af710ee2bc448788fb103a37ec577864b15ee3a4c43b4d218cf6348489c867b0f6a243c70e47b58cf6387426c87b511f544e633d91391a432d546908b0aa273192c806c67b01924034727c90f1c9e22ea898d449214e410a749c90f116919ee74983970cf543668028aee9a2f2b845649005163919ee49280c90cf6337632088b48cf73a4c49280c907360e7433d8af515aa2af4802825f15dd19ee74983e3073619ec65dca8122be2b7a33dc925019222d4749864b073a0dec68b892509b232ec33d4135924a179466e8707026a460a137c9250bca1c3c383818f2252078c04d809904de431644c88970fee216a806c0c9116940161c1802a9f13470456d4703864209e413d81f7263a089424882c30e053a4e06492789a2f0cbc1f18c051a2e395e5828abf188a2c0a68bc32f1a2e2b4c5258a83082e42d2727c39b285d369e1bf90b491ab1c542658dfb22721cfc40e88d49ac72264173885a982b192460a486f9606403455f428b8b32164444c40c981920a2c43789050d3e355469282c52676220c2039395030e241472788d70f821a1267ac0e9159521be064828b10de246c34f8d550362235c3fc8c3d1493061c0c68e5d0d0a16d438648839aaa1a7c8028c1d17a6164cab98d6290df0324145886f11062174064828b0f6e246c34f864b1aaa33d460190d911ad220e064828b110621be3d8839b12361a7c524886e91070a2c4418af716aa33b4abf48838192220c6d387ab27f5369e52480c89107032444187ab25562bea441c28b01921edc48c88830d3e4cec46b4a7d964e410c5e1486f997a440c749428b851621bc06484d9121e23ec72b890f11f60bcc2238e3690df21bc1458b5b15ee032453e8b470f4e07ca53ec28b16b22bdc437954916a90a2e064828b1f121e9c6d3890f14fa32f48628aff15d24144589832f07ae44c2862d0c515f24c1657183e3065e44c68408acaa18b243c47d84d9088e2f6c17988491fce29e49a691890026485c197908113cd414647d884920a13f9e47f88fb24e64c127c4cf8901920a2c3d28a489f13032414587a710de523c43780c90516369c7c487a727f653947f38a1315162c045298ad515da207c8f7837d1ade1f943f1956e9fcf1e9c0f98b6315d62c54391837d01213e2606487a50f4e24a465e9131072e369ca7285eb1f124cbc56a8abd01d20e0c840835907aa2be410390c51fce418c0ef944d891612442188324a65f0f8c8cec1f329b53e261978b0115de207c2758f88a2632bec8988ae4a18b1c8c3ac932f1d5e29b43eb87d30ace216421890c72ace0dc27c4c32d1eeb23a4208874d9eea189a145c28b019221bc53e874d09b2243c20888fb0f6a1ec47c48b4f15d241446bc8849286d3e267c48b4b15ea2b7c87c8b089f134314aa48ad51f122bb2862cafb213b2b947a58b0e8f6b207484e8447088a1ed45a4884927ae4d3400989f08f6b20743da954915e237ec5774e13a33a4e423dacb311bf62c823a6c0c90bfa1d347098645021e044431a84ff09f64a9c94e9519115e1114863474d8bfa1ed4064436b9fae322a145c0c9289a1ec4437828b286e0dac2fe92c709c21d345a78ef9a79e322a3a6cb7310ed0dae3a68f8c851751344378ef906d60a2c894474d96c6524c5a4829d214e50ac645436b819251343d88ef90e9a137c1b54ef99c5603243d8886f1df2522c8628f8d1c3b52a470e85338a662d42a54c877255751245a587151ecd43161cd8929197a440c3a68683282e179c86280992555522e71585fd0cfe22a405787310c7a4e9c01f544d90de50be9fd948f10ee07ccac38b50a7f755645b4436b86d61a2c437943701924fec3d88a49118a3e329fdcb63293a07cc43b53cf96ce207c5b753099696207c5a852e18136553284ecb4f164a37ec59a436b819242743d8868b10de0dac524954b1f1b2d9c5a78b2516de323c59a4ef986760cf4ac6428b9146229c30286032b1a08dc145954e86d7032484e839b0f6221bc8948a490d4224a418d88b9197a1bd437c805322064fb424784911f1a10cc8f88511147a08a41b58ef911522074801526fa7e22b4284ec0c9213a21bc3458397205d452e5a7941517d1427643787b70192192c45c89290d1640beaa5948e9f1b29e49378512915b005423547b591ea) (ReplayFast.packedGroup 6 0xd8c0568e5a9f9b3f345a8474d8d8e1ab43a68b5b2a5623aa3a6c6ad0d8e1c543a688f1174a2cdc898cd9b164d23c647891310f3e32eca8d5131aa2a23aa478cb5116c61e7c65d474d8e2a1ab436387130d8a1b243a68ba511e140363258a81873622fa478cb3716de2d443d28dcb20191d3632587150e2624943d588bf0e9a23c454087db0fe229545b04a818c9624943d588bf0bca335444c8755002a0aec132822091e31c545a78b09153e299c5138d2115011d369d68b5116c611de3f88cd4880f101c5968d5315ed101e62086c70d8a1b24356847715e24c0c203930328822bc45fa8aef09d649ac196839708621d32203cb0111e21a7c48d88d711b60b14203818d22e61f6c48d8b010c9644c43888afb0b96207c43248f191e245ce6cd8aee91e323c47c4cdb315f523c65768aff19aa1f6c5c3447798821b1c3568f890d3e246c46b88db11e2340460e859322e6192c3888477117123c68ce8f67208617aca248b05082e207c478519d92361a7c46d88d7058a101c0c687f3226245ce5978d9b163d44c632591729f13310436386ad285e3e2459a8d9b17ea2c92803c1430f56401a7c4c6c90d8a1b1c356942f1f1244c48ce8d5316561e9ca72519d925219ec8ce83a1117e1bb432580531aa64e4418a848f18ea09e28cec3e3065e4672898c32f226222827c4d42f065e050c7c4926b126a2caa803c64b0bca00440288b98828724a433d81e10746193c45e87ad1e46050c0a08103253a03c418c8431200d3e261f1832f28661eb46a98f89158550ce39a83e3065e354c9c88ac32866014c3818f88a867192c66a80110fb635e456d470387421c0c008542f9aa62cdc7dc8b04a8072c547df8ad299ab24943d585e519a94fbe5848fbf158d4fb6a6e8d011cb522f61d1865111794f963d58c0aa71f348c5695363886a3d0a99dc72328a927ee0098017002a27ea98ed217261749cc5654e6f8f6239ba902c9191ce1420e1eb832f1f7e3d2c55d4ef7857a22521b1c9190f3e0d8c45a4ce7976a1f12620c13501922d5c620930b19ce2d9457e86550e2a2d343158b6b16be1c4c599922916da529c1f18aaf146e0cbc53b91ef1dee231c28a920f0fc63df2673c715169a2d7c3f8892b15fa19543158b6b07c60cbc5998ce7159e3c6465d4d998636087c7994ce781d234cc6cc835a9107220c6734c41826a2d5c0648c410d3e4c2c38a8b4d16be0bd43fc8e13217638ac6928e87292e481410d9082988304d49858b6b162204d45ab8b5f0e2a1c4c57e8a77155e28dc6208b650dc61c7438d8715229a0f5c1978d190d2e4cba620c135169a2bf406487f1263a31045b64efb8c9a179477d532f9a4e253c498897f01c60d5c1ad837d042d4c763f889131066240444787d120d21794a4d530b826a2bf497fc32f24d62cca97bc41529094bc60758612a5df1f8410a8be887cf45341f345b9831216e2177c7f905dd4afe94e92bea3d747ac1125091888a424263ec1c318f94b562f69362818b0ccc0624fd790ba3f5a683c33d25e129864918a611a0e3072969c843121e23ec36387290da223f40e18c750f12382417587d928aa163497c449f8fc2127a62ec5b118b9458e05491628e0724ac38152cd82d24b4a92fc0a724bd26be01d89aea27701d489d45b983be16e295fcdf127fd47ae52c91ea80ab238c02a4bd5867e2f52955c0992a8128f600b8a3ca123213c8485279a53a4e3a63ec09918f9496e49392bea3031b7c8c0422f8e3a08ba8ccc017233148d637992cc9bab1b246ea4b83a8da2e0a910c6032af147ee19f944ea39700749f251c18dae4c2a8cdc92b25a903162f880c49ec7212c7b143af8da60eba7ebc75d1fad460e4059432a2f30cbca9a43bd877a38aa89cc39327d9187e321861ea20b1c9c97750b1870a42c2315c9230c5540ee123903a9e6f1cc479b51038d8e47ea874c6cd27dd433e04e92f697f3248c5fc504d878655aa317c62f24413fe625491ca9f770b147dd4f33873e466a712c0a5014e117a709c7f9209908be411822f0ed1369e41192530ed129264108b7e92b71fc47994135819204d44ad8a491a02246c34f8d5511ae3a1c5c78187031a22d4342870d0c96159c2f34ced8e461fe43a988d591aa1d52524c135123629225d7c8a30c062f82194c6450c6e0ca431a4a49826a1a7c6aa88d7058a220c7438a49080d256e09a89191c4a04d467689190d3e355446b8e87192206340c3870d0bba39721b1c919207e200c1b188d70e4a2ebc16082bd1cd2500c44c48d389962bba1b1c1b11006331209ac95b026a032432088bb0bfa18dc1b1810f11a5256e4ad80c90f6914ee33d87230fe232ec79987530c9617948bc9385124e0044190853b1131256e4ad8b1315fe032419783d71fce3efc5684cbb99763e1a66ec64f1b4d27e62e8886a92b7032466e895b1fce3fe44fc8abd14262a2c57b8a5315da2c0457d837f216a3464907906d08321a5c92d4c5f87da0d5a4fcc95b01923f9c7fc8cdd13f22c2c58a854103e60e6c88188bb116e192c37b8b0319622c3438990ce93f3256c06481351fce3fe466e8e130e4643947f3900d03e60e6c88188bb116e22a437b833b1c56317c4fc500d98be2b4a7f3c64f2209384e5b194931bf9256e48781350192337445a84d911f60bcc223864f1fce256c7094fe79fce2be24adc44711f6)) (q (ReplayFast.packedGroup 6 0x1b14364866f0cd50c4618894fc8cdf24a48528429072e1bb4247932505c63d0a335c06d0d8a2944337869f225219ac19c94ef22d919ae528912900da1b9c350866f0cd61b9494754198e460a3483187d6a51f0ce466188b918de45b4079836701b25082718c64f23761edc45a4a5180da1ab452894189a2f345c5a34e2f86720e6c8b98c7506e5294619c8e3100da1b14698926729de294471787311bde5632933c91b297938c603681b11c62499a7c6c56d22da55120d8c91b0362236a718c72314a301b436486c5067238648728d310cf22942036d1311c624a3ca1b8f8d22ca4a3c036892929d61edc60554eb80da4a3ca7583a1177e321470d8682a9d724a433d864f23761edaa58d5670ea6163403d54ad87460784327813ca51f01b421494eb00da10a40368e3110a236a419c8397025a4a3c9928c850c06024c0fd93f89c6301b489894ad29621a748949339243254bc216842b147a55a445187311c6155a62089573053d54be89492191d6214f471854b1a26252b403689291b5238aca58958c853b0a74596550595922b348538ac6a96310a41cb8c0b154a1edaa56d4ad00d952867158da90e46564ca5886849c63563439785691c561a7426f881b14f238c4289406da26201b47c695692a5e21445b1956b0c061814ac694a10c0a07d433e86732a0907d619c83d3051e07ec87781f52649541630185110c0a0ce434281612ada54142eb807b05120f2c1ea945caad754bc5b194a11c3254bc036821922620ce47c695792b1a080c0ff83d306f255ac9925579a86e12dc8b2867eaa5f0ce4898806d1a62529445186052b1a0a54a97841129de159c3ec9573903a23a45ad8b37164e37ec5a84c4198822c2aa97c6052b1a228ca518eb102c219f4a629592a94b0ce469890dd2b1a05a4a7086890ace53ba036d4a5082201b42ea54a5a94a53ae89494e10a7a04b2a52c06d294a53ac03688512ad24a3e3018511114e36a4a9781610cfa0f24ab695050bae01ec26b8289043a0f2c162928eaadb229ca94916b2ad70e7470d43c98c0651b41e4552f914e36a4342916d07a6567414781f903f600548778baf264a16d4089812b1ffd53ae6d4806d2843365ca108e18825b365c19c8e190e4a04b2036c72300da1a8489490632a5e119c14694eb1b2e159c33a85691b9e538404a885880db1c8c6d48e2b00da55ac0b0867d20c6564aab5c06d1c5636a4ab491310d0a159c5284c09a49a1162528c8a72ad610441dd8c090066293452889cf148e52d41bd90b4aad7528c1e4c03f22d501b67158da90e46505c34193611b2e31bc1e487fd00d955a68988f88aacf1d5c16187529f1b3e345ac554f8a7e059ca7094a3012514fe04c809b0a7d55361d28f169f13059c04c8339087a43bc1e9916d29c20f3408391292b1e3e24682954580ee103a898c91b0d3e35548988d9f08024ccc2c98bd30e1a1c1cabb864f03c5550621788feaa6f10fc47f553584263f22a99c0e906b554c617887d89b930d040b4801301b253ec0c88dc8aa3f28bc5378aa7174554765138a67153e2e8aa86c043007e18f2753c3a1124e3a9aa5cc10b073a52e47cd550988923d0aa81c317047609e2a80cb5920be2d3a60ac7ad1829365e3938d96a9f755141e854f79132223c173832290df21bc58450dd867e437295ecdf1064d3a861cd8ea09d4b0e6c75251e98d124af43414ceb99d618f22a5c54b095a47a294bc33908764a5aa77c43b087a28f2a74c2c1044d538e14a8eaf20de1f4c992856705e62162a6dc2c3044d53362fe8635015e19faa64c2e704f15316162840e99a7042c66954bd92be44c2a5ccc7506e952d601f804106e9412632485fd2092042c07d86d51b5e18e29f2c92727c952c60b09062a95b1c8c2148339072e34c48728c8506e200fc75c950107f6418a951cb1325462d9aa55c8051d3552a603b8075102d522e3ac811b0ea939d66f8929d1ce9513e8b68298a8670c1c575542f98de2d729f6c39b1e2d4c9619c8370a5ff31bc5864bd989da2f624a4c04d1292133a94ac79f08ed48d60b083d2a4671b748f2c44311fd06c60d89332a33b181470c51738672357a6cecd9d21c944c68f288d6a23b110c88e4f639ec60d040b49232a23b059ca5180990dba4c9429fc5690a7d3d8e42582931ec61cbc2b487d8a1df0ce41b9929506f1401e47588e7082220747a04d318e5e34c27e6c13106a91946328911c9f1315a414a8092853b0a745954a758c9629d2620d543161111de39190ee80d33104356836316ae2bf436486c50d8e42345b6806908ee4bfc38a8b4d16be14ec6d98b648a7724ac18c87f1106e224223bc36318821b1c57e86ad2955101e1cc93d486c7310435686c90d8a1b1c203836315ee2c04981871515ea2be423b8f890f3e14ea23bcaf515f22c0423b8f8891e31a7c48d87f911ad11de23b88f086c71c4c36386c50d921ab41b193ed1f9a2d6c5ac83e3200e44c45aa81f3118e1f6c3ee8b532b222d1ca4d87a70ea544c671b892906320e5c49a84311cb648d42475007a00e2d6a7e6c7151f9a401c8989173125230e40f95131926a2cac6cd8b1aa00f24a4325900703e6402e1d087b1117d3f3638a8929166e2d44898874d8c96402a1b1c6c70d5a1d3434f891b11ae0d8c7e68ba516b53f3638a8fcd22e61fe46d98b5ca2e71c546d98b4a86c7) (q (ReplayFast.packedGroup 6 0x1a749b0406d80da1904852806d0d8604d408986c30bfa4b1c98880af0d12249432080fb209236bc9af85dd0e1d044e03686c3026a44c42fe86410c6e4b1c089812d09fe13ec19488510432010c19f88a9040607fc9fc929d08760cfc33683cb07a60af499443298bfa5292096c06d0d8604d408985fd258e1384194812d0822527c1b5412d80da1b0c09a91310bfa4b1c0898641299a1a2c1949437015e1a240b48363118a04b21b5cb5b06d62d421b1c33901f60e6c55284b329690ca603686c3026a17f489894a5022717f43618d97065217f436192c70c821dca036c8ab06c6044c5fa806c84c30b841e541f5aa0a2b42089c06d0c96044c4928c64836f06d4387411382261044036864b087a10ec75084ad036e14b451e86c504c210f421d8a3d0672104469894a50ace07d4451860528da0d94ac9829529b60812296c06d0c963a84089843b087a10443d285d506721c8c69890e50a5a1f6c3fe91290dce19cc9d646e78d8a159ca504673802a38d4a9d801f1ca235ba296c7230eaa564c5368fda895b01b43258ea1022610ec21e84111b9632f41ce891b147a1b140fa8261a86e527c5ad8b69162a2bac7eb8d6e83eb52942b388a328da2f74a71881d0fb623a467d41b1aa862c2a096d14b16b1044e096806d0c963a840d8809904c206dc2568b63292607d46ce811283eb12b4a1b8099013a192c750833924420de470c822903e912b604c809d06720a4c69883d302d255b486e8094836f192c48d869f11b6100499985df036d098619c8cbd073a246c1b88373218e08a4081958d28be34c470c943716c6524c0fad00316162d546b78ae08363192c7508339036207d464e8a3d0d8a1764a70811321de0de40b0935f04923ae4207870903fe14f470c41f5923644c4a5e86c50d92518c37380150e6638620d8c64b1d420ce465e839d12360dc41b98c9d04923ae408181f503fe0f540b094c51d5e5612096c06d0c961e940d8852d17ae014445a812d013a02642568b990df61bbc6d48260825b14b403681b1193a04b4a7086c5002504b60d88c9d0c9604b408990ef24424d7c33986790bb21c2264ec6c91f112f5e0368b838c963a8253ec7250e4e025a335ce770cd51c0ea5494c48cd72e0c26880968a5b372c0364511a25215b433542618a5a1c0c19f828f07960f4c1308161298a1d52256c09d0e460a4c25682f10a221c0c40cc341193914462888eb08e073e9c2688094895b0a4c3918c9b068212b2288c33f04c247ea256c2930e463d043ec8fa7095202520d8c69f0361098653692350e9101b6455836304c210a403641438bba1b1444b831f08de44a4386406d80da0984256809d0132050c288466b851e0f14ace86868a230e5c3378c8529c2044a26fcec5102512de492831f22521c3424088b6895b01b41308925126a0a1c19c8397197a32141b88e1b252111f636286c928d10a1e49287ad0e06337402942618a2201b4492826105da0bcc17884b684c3144421d82610a220274289806d095a249423e86e9116a0a1c2568f8700da249465e9431117111f61308511013a144c0369285095a249423e8287013202749428925067232f437382191e4e0de417482e307960f4c53e8894850f0a4c14384df29e6373c0b48e4e88fb225c44782e10626137c8c28819298a16342cb83cb08fa2294453833f240d137e3fa8d3709be05848088e4e896f0ce465e8379050b386c1e942618a2210ec5eb8511013a144c03684ad29c20a14a298e4f00da4a1425694e10a22026404e8f87124a0ce465e94ef022648841bc8e1904821ccc25b82610cfd0a1604c89250cd644a41428313112a3eec5d34bd78a222f5c0364e4f9e8229e404a4bd781324a144928339197a10eca70811306f20ba417183cb07a6224453ec161298914460369285095a3e1ca10933d0a2221e440e8f8d0822249465e8f8928d21704727868b11d229f45a8451180da12b47c39421267a4a144928339197a3e24a3485dd17ae225419182bd00ea0acc2884bd78bba4a147c48925197a0ce489d918517ae5314288c1e307a23ffc33a86732a8e386425985109f1b01b47c39421267a2494a70949510f23e3433591290a7a0ce465e8e1902260de40ff8248a92b01b42568f8728425252335c66b0c9e1c1a5ebcedd17ae007400a85112a8d44ee89d8d36a92b4a14a708925067232f47c4928f28d2044c2ee83790cd622541248fbb1d71508635686c50d924e444fd8d9b1c6d4cf60369285095a3e1c99e89251f12508420894690bba4e7c40e8835292953be5a794eb964a2ba48028ad0a8d3485ca9d89b5200a27eaa10cf8906722494a70811306f243bc1248df102c23ae42ee94c5081e0af444c533d80da249465e528f86460acc15e83ca9f1b026caa7885a9f0f01b47a1c9251ce13b2616182249b9344a499e4a5181320274176918f07a60f2c13a81610e91233e00e8fa68cd71c349af81e30d06063476444ad80da1e7c9428925197a3a9445a88b71f0e12b436286c90dca530c21d86e7025a19ac4678dc88dcf18bc910466b86723864096872502d23e346f744ad80da24947528cbd0f3e4a147c4866b013a17749cf85c11c9e1a7435091291026226415d8e6917c612b426b466b80da4a147c4879f124a3a947c38cbd0cd610ec1dd94688cd753840968113244101b6455836300da) (ReplayFast.packedGroup 6 0x14746754f898d1652da79ccc3d00f6237c16087549d7b0c7413d82c31125393e1f18b5899e3122cab8848e91133a5467846d78dae027428593a7111137be395872d0125046e3a5811a9bcb373c6f1cb8716e62bb26e7caff290a2c4a6e4d3390795342e27e85448a6f14dc2b691e900ee4aa2659c23d0f0d31f62578f2497ab0ceca0e488991124ad24cdc23f064d1dc63b88374911322246ce899a9793386c1bc4baf86fa2aea528c32f15f127f60098017007920662088eb4833707a405b819a90231ff43aa47f7a57a463ca6446db8db631ea3bbc84724e90a7e422829e8e931434296467997c23e9c110807909ad19ce11f839b23ba3a62337c4d9095e14b2288c8470fb101060218041012a38bc3c3872910ad0ca619480f0888337c4021906b13f9050e220934281e301b407881430e561cb4394851102ce070c23f454b848e1e1a097c7211146140c322854b0c7222ec09780508a2301b40a187290e5a1cac452851108520e5cac494b502d212da288c06d02861ca439588a501e21b147658169002653ec0b480130cde10ec788881922da1442337c91b0d3e4ccc5e98dee8cdb1e4c727447f8132024c1a084b68513342c00a414381e21b240a180f10d8a19ba0a1c0f100da050c3c9853d0512342c00a81c303823a5a144c06d01e2050c3c9853d051220c47e886c91e4e11fc98f428980da03c40a18c7d0f2614f479382891c5e004c135881885131e4c29e8017107a0b1c4928289112d14f62e185c70efd050e078806d0286467429e801d067e507475486790e9202640e194a310ae19cc8d0866c8a7b01b429e919d1c32180c93387768a7b050c078806d1c32229c30185fd0cf214f43a4809903860f4ca5181fb10ae468a3a4c015051e0f4c79382f30f321b9e2868f388a7b38640a180f100da517c7c3879b0f1a1b24a3180131c6a3824911953b003e20748cc8d6e89b723243ee9404896f513c1e9447f908e0a4c3ec88190ad2010a163c2e705c61e02144c6e90dde22d2135c2e905da1e020a1c0f100da498470c824528d903c603680f111461cac39687290e4209ac3c98925116a192c32782891d4e050c6f28095012651a20a1c0971076050ca704289924a1e4c45b87290e5a1cac4518289124a1e4c04e809710761774a70939f06ca0d9c8b9426b80da03c439488a304d60a266f28eca84d744c403680f10e521c84396872b012e36a4345947a81e301b4078826b0f26249441d85dd09b2225c44782bf22521c3438386850c9e12dc9af426b80da03c413591310dce00743a487f7058e1e3423f88110852118452893390511118629e9128858f24a419f801d00da12b445b88b503ee07ec3258baf09b620445e4846108d20b1c1e8912902c2294403d4bc9895a07dc26c8bd52252373a528c55919651fde03680f10fee1e34135913116c250dc523cb8716190a2619f83cb079a0a240b0867d196601ea3fbc6e700da319407847499ffe1b9a399cb4b159a2b948028b208e07132c1098ad88dcf03c4a368e188a7f4e3c59b426b9fb6159c42293b328da44a433f40f180da03c43c9892504d614fc00e8d0b002a059c8f485fd116a192c2868d568a7f01b407887931f0e3862135c9250f2620c47e8811328f237242fe870282270a343fb87d281e301b40788113003a14fc2fe826b125230ec399878d0f3214343a490e329d21b9a3a4c33f003a006404c842d10ae19b2399c7730e0722d4325850c84d714fc2fe8113067e0074078806d04d61e6428687030dce438c04c816710ae569c1e846e7867e07dc0fc86e70f111c0e1ea806d04d644c4078878d2b0909ae089833f01e201b4135870321c602640b3885707a207ec3c04703867e07dc0fc87810dcf3abc1e5426b8a7e01b42fe8113003a03c43b9850d0c9622ec89886e7003a1dcc286801904d653a487180991bc509ae19f823925e6215c1738f3b1d5e09ac52846e78c9644c438187550ea608743a4852922520634384453f9ffe044e078806d1f123862078c06d01e20eec08943c98a521c22089d54f0e6503c603680f10c06181475e8a47103a2aa4301860501260f22078c06d0dce1e643c6879b2262044ca3c80750a7e40440788bc92006211c9d194ad28d140466d4921900263eec03950039792207442392231c6a005ca9d91991ade007a5e4cebd0ad2206a373d13100da3e1c089947917923c9ca7086e71c5e1ff42b48017108e206a5e4c06d1f0e14fe29f8bc9012537960b48de51b513c4603b8f109fb7159c7ed4fff867e50740364fdb908a2f727c6c28907a137969068de49f13180c30287769f0f180c3028e2e9e4f14b463a8bdb0f013b06a7d92cc9d5f0bcc42b4e4f924e302a717c04100861e126e7c4ad1d724ce42cd85bb0b6e1dfa6cec5c10b7a356267dc017002a543266ecdad163d327604e809b0c06222433f4c65848a12b25ebcb2715d62b4c8028b508dcf5384aa78073002e005402186e68ee71e143bf82f110ad1cce7a0884700291b9e9de95268ce71e0412181fb28524c7a336c7892a4e07eca1445d587363c4a296c785231e1dfa09ac7210a1a04d45f044d98b8216f43bf44ad8f0217143c2436b89aa4cca09acec10f0901b603686c7065204d21b1c443088239d2194c43f09b10866096929d1c5d07fe49287ad19b906c60d89404825b0e6c94b411380f2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x45343718e250d1638ac5ef81990292287c1f3896b12c60d5c1aa80e32b42054c8494149a29a17ac624814897bf45349aa8013002a4e444d685eb029305241f34bc78d8e461436b8e37165a17ac1978199154628ac1ee88a11a9a45348d986e30fba2e844a7897512fe411c6b9911b03da085c0e7824b2ae923d632a86c712120a6c21391850dae2d6459a922322d22f1c44e88f4978f242453d8ab313f2104c17f882c91eb20745ec8381103223d24fcd169103a111c0cc85eb0d8e238c32a8bfd0ed21d9c6e9822909c23604a0980f5226123d640e8a7b14762acc38a871d07ae0d548f48305055e219a40cd1f902ca2192213d1850dae284c5298a8b15fe2bc4a208af72606109c0cc9169103a2f1c1c091f7103222748d98bfd19622e846ad89c913f120665ec8bc723ee4c0c0cc8a8b14a6284c47191b31142349c38e89d51262503405a8c5e884f2a2c50988e30822240c40e884b260606645e391b30dc6349c5d0898313aa2724213808905fe47344fc46d79d6e1114704429b8d8e3d8c9eb41a38d8e31b4556863f0dee38ac287414993aa258c4b588a10e361c744989093034641d40a493cc82cb160c2c28d6a818b2d7c363922902ca031414d8e670d8e23ec7c485bb0b82026c3639435283e1c32062c165018a14de36e94c288c31b1c91486dd1c690a6e0b286c72a6d059673380c50d8e244c14d85fd0a6e05142308af902ca3f6c67d930d1d56104465541658bfa1b1c36b8cfb283a06e40b28aad1d2e4f1a230c5370bfa1b1c0b3846119f51f1e3638f4911e9118636390d48537245c4898e67018a1b1c471865508c228bc5538b5d15f22cbc5868e8128ba2f7c5a986e323660f9c8a6894f174225ac4ea897f139234142ce91cd0ba21f1c571829b10323e7a3e3c735161a2be432a824b0f8e568410b4d0590aa45a4a614bdf9226245c5868e8128ba34149ac838b17be2b8a682caf9145e245c586891316ba2a9c74086c70caa231c89087dd0fc61b8c1f3894f12d6258c4bf87c71a0a568442682171e06240a682ce81161a2be4a6187c70332568419783571fd6424a53ec2fd12ad19ae2d38e8910c9118673384611a0a2d4c597891316ba245c5868aa714de28bc2ce88c10d8e238c32a86e3224246cc6938ba113aa272421f8bc129c220748b187db286e29f48e68b1f0ba20a6c3d4866aa39b366c8098ffca2c71b8c8b193a71b3606ac7fe51b38fc647328b1d16310c9404e0d586be9a0b118442686c71781118648980c50d8e118442a938f298511860628e6729862304363844329c237bc0b38917178a38642308f111a09399e7338b6124660314363901323664e548e994c2a36748cc0628e750d8e23fc34f91030b8250d41df8d54a02748cc34f80c50d8e1b6c80980131aaa46cc3428bd31cb948ce36388ff0d3e06eca1f8bd31a09404e36386db11fe1a7c062923320264d1286ac43f178217042e290d51b8947a61eb8ff7265d469e363890308222bfc9b090f915d135b6363910305e623fa062c6c7018a111447f4b9fa9a23b6237fc84f11f503160628b5e8a6f17f43638683223a1bdc31a40c5818a17f448489171226026404e86c7088a4e2497582f11a0e1bfc29b92b5259a39642ae90d5155a397495494a90d8e03248d394470eb51bfe4898b5d121203143639389103a0bb45d483d505e235fc5b09085122e2c345e38acb161a1b8c5538a2f06f6231c3ee87e3129e25fc1d3860d01d2493a062c909122e244c37f80c500d22d845ae8a2f14de2a9c57c8b0d165e3a045a985eb1a320cbc1c08f67118e161434c835722421c6c38e8b9e818b1b1c9c482f105da207422286ff122e244c19c8ba91afe0de41e983d506f603d40a292ab165e0b242f5862718922d4c6c080c5154e35b457181a1227e448a733c90916c11bfe36393568dbb1b74733429f8e523adc70484470ace3bf437f829ea38312bc286416b802647a495a801302d615b2403c80711251b5e04d85fd0a161b5c2ac91c0a8531c843c5877ea84312ec30c541d8bfa06fc0dd911d155933ee0098cfa9f9b3f3430849a982a607a41db43e7a29a26a41f34e099d6e210c39484471c11504e715904514f14f5e21f925d2a9e39d29eac153076d4f162f488a0a77b0e0458653b3856a0a629d3d0db1892219c43291f91ab54e3e221890288d7111c9a693d708d52f7e83d823f26c24f2c5ef5361847e3dca9aac03b006e49c452f5345a8264f1299ecb2309962d32974c72125d114de04e853723460252994c7f10e464aea988cbe3043e01ea2f0c5e11ab62e841ec8456a5e70f645d052cd8c0612bc95a52bd8e424d12948c78d0e4214b2835cdf120d6530a220c013002a110293ac0371be5499e1bd93d51e9948d6244848f26720b140c6840ca4433eec2464e6d9cda185290cc32d06f132ce3ce8cb2a41b2c8468a8b4a9113236c44488d6a40f049454151fb846e0de288ed11d0d11468e222824106760de28d0c399009e540a8ced0d7150d46164259388a2e72d3c6458b58a2971ea49aa513b888a4f62898d3e106f144762de84af23d13f6e15c8fda9e1f0e7c787416b80ee1574049816aa1df2d9c1f18afa9c9f393c57b50e38e5a1e0286ec0510a914126395872d012940463ce8272a00710dc42589009fff44748464fdb8376240a7e8cb47163632c45954ceb89c2) (ReplayFast.packedGroup 6 0x7c4e789ad088238dc73a89e3065e0df47a589b50e9a32f44fd9217008e361c0d788a08ec3053497b41af86fa0f5c38d87611d4e38547d5814d0396105435980f9035d3a9e27586af22a12f9e8528015002e004c021864f0c962f9c7c493ad1d4e4a443cd94689f132f9c459936297cf4a746f88be7121a005c00a8013275a0104753c8ed2722005400b8013121a007c71b806d1eda35c63588db28883005c2204be7872e10d41bb48ed8c82005400b801300864a7431d86cd002e004c00a8f2f275a243400f8e5100864a7431d86ad22d61044476490d802e0054009890d124e24d44f88c0b1d4e1eac3c9953b13f638dc5cec21320bd2436492890d249e0e6c5f3921701d238d41bf8b9d272235c4a9d89fb231626d4617c79f183d2e7600a801700262434927839b17ce485c021803d185e3e245ce9468985f348c0368f6d002a005c009868b0d1e49745264b9d8c9645ea486ce3517ce485c1bf8017002a004c4868b9d13c634a45268c2f2722348c345925d815a530a5f3c39d17ce493e00b8015002652d419c9508a2f71eac8bd523399fe1f428e6c075051a4c3a782c9211e09469e3fe92e4a2c72934898c3ab2985442694289e29e5723ec47e86d11e55318e35686cd1bd5296631f8c62940329645008270a20b04240828289007d36e631981c10a591dce2818db9221216ec3b94e2f8fe22cf21b2c89f070e0d5a1afc36506be104469783d7065e081c1d8835704fa036ca65872d0409341e83d8509047e1e4439084ad26c2341c717833b1d2e441470f51038e0e1c3c86ac18f03c5402e494864b2015374e7dd81950e5e1d642ca84a929e201ea55acab516792a1654d80c5156d02e62f69245118a1844158817d0b06349c03389b713da435405c83491ba6228205cc00701722a1286ac5ed0c22160c26587ea8b53001c05b92d5215216a42a9507587b64bca828d2f90fa1411e991929ca08731f46f784d9257137be3968def2092025c98f50139146180c7c382451f093ffe82180c513f93fae3478b3c9fb7490430a8f8d964a132c5a74cf38d1e2c4a163c2c719e53e26a14883b25213d8e36786410c6d2a3611d8a8c9e932bec57a8c8d15ed3d1e19f8f8c81631f7c058480191b620046104f03a2a62faa0c5c10b03153bd60fb8f849d5708fc5fd4e89840e0d72740c4e509d22e02733c49509e114e629c8f229c43246c704c8d911ae0ffc6104ddf9142445c1ae833312620fac6934dd3a34a1faa6b6c79b116d353e3948d4d8f3619ca682c4d90ad9328e80f9530985725044df85eb1b02188c6f9800709e52f7e821861497a309e413b831b04492f1e3908c8320f610cc5ed4bbd89fa13442a44b9380f630f474d4b8d914a229c25c4aad818a031a54cd271127527f62f685eb1651257e04e8099062a09e463a848692770a7459b45fb8bf6228206ec3870666037247ac7210f1e1d4a3e3c5bb0b8e1c3a36ec0b902fa2e5236dc32305c20b941e546d78bda2d12363c3a52455172631b810919f514de1cd922b00d911b65c9861488d71c843c684ad2579118661592a7258d109e3478d22853f2dcc57941fd83fa229c45284ad0f02211c3e090d300290a6e42488430a1d068ea13939882933d1c5a840c984262d22062c0c50d8e243c03686db0dfe4b4c29b40c58d8e03140648149109211ac8818afd16d623ec48b846d1621052606481490d8e031447d88ff1096328a0a4c0c90292031436386d7034601a20a4c0c9018a3d8c7ff40c9818a1b1c0a4927d018a052406486c724e61b7447d88331159032606281490d8e388414d80c924e6118214dc6c70bfa3b645cf8cfb037e06ec14f40c981920a6c2e486c71c42195493986dd084e2f7c71b45c98d8e414214fcc6d155a1a2431f80ae81931b1c6ef8d6d11fe172445680c9075638d2064c44b0d8e440c34f8d6d108638ac47f8411053e03242e49303002600544fe836d07ae0e04306931d1eba3e7c22b82072a760bdc54c45c98d3e440c49d943e853f257c5de88e082930314489891712120524235829f15f62d9c2368b0e853f03140a4856708d617242ce891711c6195414f87c7160a2bb45478a1711ea2c2c1f389d5239a2c0c2ec94ed09c249c4809910a91eb529c77e45c98d8e17f42e447c7818a052414f87c708db353462187db0d1611b44518b8c8f8f03140a4846b12260a7c5c387db255e1c8c236429f922e11ac2b3890912262c4c14f88f50f8e1bdc6e248f588d624245e38aff065e23d25e3c909122e27e61c08b1291eb2424489891708d61b1c92e8b13053e2d6459a80c915fe104453d83d71f7e0d541ab90f9105a48f4568820701c62ba417b892f073209ec139804f0452353c592429f88d6212404e86c7234e0a7a235c56710921b1c5ee946d28f21a24ac18ef48293242448b8913018a1b1c14d86d7230a068c0a48b3115f62d9c5558a7316aa2c3c23583dd12062074456838111ea22743b4925313f123d61ee8a3314e62aac463926b0e2a1c6c38e8c430d2e0d5415791e8915b005c4564149818a068c363918512120a6c36b891711ea2c4c5828aed151e295c50b8b0b1c6a45a440e83e717b22f4452b8a8f11c619541f185150291068e36391850dae17f40d1811119f523d636380c512120a6c48b8655084e23d45e38bdf865e0e049aa83dd0d8e461447186551886)) (q (ReplayFast.packedGroup 6 0x1d7c93540338eba0db40d78013002a005c9d68c6711d623a463086dd17ce4e4492889e1018e20ac4e780330d762dfc456803d135a332c4fd85e5173219349359271242e1c7438d80f71265332e1b693ad035e423400f953b13e238d4474882b18c2005c00a80130066273c4758c670dba2f9c9c886bb12a225e44ab89ad149a0e2c8fb8e05039e349c180845c97cf0db49d6882b0d5a005c0098015003e54ec02189cf00664a7431d8cfb0c7e190c2f485fd13f6485c4508f6d008e1d7c35b8f148dbb0db49d680170026005400f953b11d220ac47586ad18c2319c02189cf00664a7436e876517ce4e4431d8cfb0c7e190c2fe89fb242e3db435b8a4c97cf005400b8013035e007ca9d89f106da4eb447486dd0eca227c44e882b103a319c4568c6111d61d7402189cf007a26b401992510d7649c44f08b7f12a202f4063898f12d23eac07e8a4d13f617942a4939f0976247c6b584a524461a5c2aa4a4d808e3c5236ec89d003e54ec1b693ad0ed6005c009801518c223ac4e789ad00661b749c884ed0d76279a36ec1af211a227400f953b13e238d41c5836d275a1dac44f832d002e004c00a88eb0d5a319c4568043139e26b4019929d1be218ec67d83790c7e190c2fe844913f6485c9428f6d09ca011c9bf9223248249149d481eb14121b724f8d4c3002a005c0098be7149a332c4f183fd06da4eb44f88c671e0a22b24f8d4c3035e423400f953b0026005c00a8be7149a0e1494e8df1082248644f84ccb835e423400f953b0026005c00a8be7149a0e1419794c313e32fe44f887152a692f9e1b693ad17ce110694e8df108812f9e0d7908d0a2a007ca9d8385002e005400989cf0066278c8c4805521363c7c4744b91992e20a42d6876c93cf22741988333126e3eac6fa882b0ed111062148e4486db03147b685ed002e0054009844113e21c541b688a0888339d422049b58ff21c8c8754441802a005c0098441149a06bc846801f2a7603147b685ed0e6a273c4d6803313c6298471a838b1eba26d41b68f99041212ec45086110e361a348f449b5802a005c00981af211a11045268a61018a3db42f68f5d06da081c45087130eb21fe4a614441818a3db43478e75002e004c00a9594803f007c9d680c51eda17b40d7908d13ce010471a824b002e005400980331cea278c1c0836d07ae22847ae8357247a110407189b4947b007c9d680c51eda17b40d7908d13ce010471a8017002a004c01e929d1cea278c1c0836d07ae1834309921701b60e649a4813893cf007c9d68e75035e0104208801f275a38d4846929d002e00546f8801313c60ddc1cc836d07ae4ff2400c8011c1126d64978e36803f010471a8017002a004c94e8df100e2007a2cbc5851a4e0abc4a542758be61ac47a88ded0c45007e00b8015002600cc4d689cf035e42340208e35003e11e4911401f808238d494e8017002a37c4009801f00e3104420b8e4513c5007e00a8013002e01c400f80431be23834a61906718ce38da038c0411c6a005c00a80130b2e01c440e82748b2f105c8844071923e005c0d7908d008238d4471807129861fcc1c085971eda494447593910d5a33ec45192328b2f247c34f80c711c222441ea928684eb38d400b8015002637f48844071802a005c00980431be233fa020c01700e209d49c88013002a54342f495190c86485c2cb89fb008222b419089e70f46415c4f84071808222b41908071136a1e8c4f3407184ea4e443618f6d0b2e27ec0388643242e23b626587838bda45f2038c2752722165c4fd8017002a004c01e929d19be3cbc90b85e920ad010613a93910b2e27ec00b8015002621740388e370f06238c72880410f2227c461b885d002e005400992792a1a215c2f485fd07563db426591d724451e0e03888ed1c6d01c694e8df100e2207c00b801500262f9a2cbc015002e004c021803d253a37c431f863b1dce1ab48748bfb1c6e13746d9801e89bb17943d7854c84eb4a746f8827500e301c49d64275802e00540099163147a145c4718015002e004c021803d1be2230466582750f3a1e1c40e88e70d761ae43c18857064224ac2f28a311132165c26e4783802e005400989f10086273c0198df10f06007c8cc8dd110ca219c2be85d118962e4213ac03d2b1a0c8449585e50f5e09d486282249997530c6658ea720da38da753ca3d199638dc3d4851711c6005c00a8013139e26b44f382f706420c6c00f8859103e46cc4358eeb10ce174403d87e5139205bc5d04ccb802a005c009804320f528f600a80170026010c51e9131244641ec00a80170026010c6f88ccb19ff1e0ca614ccba332231c26091888f071e5c3c14a3d93f638dc51e808d1ed92f9e47484112ac128f647181af018e38dc00b80150026530c1d589e705ee0c8400f8859147a207c775872310ce135c66549e7802e0054009803d1be224361c9827890032eb440048ed88824eb20d7c1af275a2f9c71a80150026005c486801f253a37c4728874d9bfa278c19c860795520de20d7c8ed2722005c00a8013018a243c7b681af0c9e192c3039217084e293467f874d002a005c00989fb11da4e44a6189e7188a27c24f3c7a70ff23884676474da8d2530c3918bff0ff222a47f887d6835f243c00b8015002606bca3a89e6835f23b49c880c51eda17cc4878be71c6a00540098017121a) (ReplayFast.packedGroup 6 0xfa892cb2d0d622cea734d12516711bd648c88d711b2065445a86a700f60af437a889884cb24643cf8803228622dc46b88d9032a0af423a807b0b2a1644734826529ed1d363a688d6a287200c3cf8919113222d437a88d6a1ff0bc417188909b7319143cc850321fe171c6dc5131a0ea450c4995083a62601dc0c792d09a6307844958490941f1e84a5547119cd633822c7c2bf18410f1e2cc8fbb078d040e7a6837b070e163c4918ae91256245c57581f315aa1c4455d833903c209841ea83f926720fec741936906e2040c507816d15c644a419c837104523e6c56d88ab1a62175c36294170e1236a471588a30c9a07dc9a0824517c22b848988ade9a630ce46989528941f0f4c0fd82e9049212dc3948e332105098619c848704c20acc1e5426186720984192458f957607842c78711091e122c38882bd19a24db450788fd15d5283e38881f3264a2b52388c43508522bac0f98ad48b1f2aec0f0858f1cf24d2450780130bba1c440858adb25ae01e403a831f0d56124424780c51f7610445758e0d202d4b5e73c8ae922522b7496b8ec709154b5e208843524a22baa73cce7918411c4655d81e10b1e1a2c5748711091610a46e68ad48e232aec0f09349141e004c2ee858f1f761c44208843508c62bac70694508e23065455d81e10e22123a507cabb0b1e078421981072712122c24781950e230af496b458f83c24d242c78711002610cc083848b091e0af4507864d1e4604e40c892d7a6d21032507c1e1248e4dd2388cae903c2283c54385dd0e221c3432186ad0d8a1b4456d8c7315ba2bac34786630cc22324462925113e215e40d291268b1f07849a493891cf2004c2ee870d0b7e171c2c7848b1be20ff4404938e9cf3100c96b458f9cf22384231858ea71f4dac571538983c210cc6f886a71012235a9a4c31927d50d461a8861499c333841d79348a6c710d46f383af11fa1b441738012a6af07843268710a69f1c7445081ef0ed53a1674284490e12026c2f353498da2004a9a2c3ab1691398694592731cc2004a3ffc7ff25ed4c7e3208e92a63b134c03d49c18e422702987d2331c314c363fc8b7d215d4c0e46c88db101e3082294c52928014bce36892f29b2f350c6cb4f8b8e461fc47c552f78e461fe45ff88d7032a01ec1608dd3223d1ffe3ff88d717a616544da52f38da6004a1a0c341012531fe286937b18fd40460e0801286bf0cbc1bd93c506bd3b2611f87971d324d940df91dd27424e043968787021e040c764937b00a63af411282769d9308fc3cb87872646004c18b9503202214d47648892a5d70e649e452e5803a1cb47c24a95932e2a5296acee316c54b3639187530eaa14cc53692b99ff217043e948cf852a1c8c3a9925d1ff241ba3c2c4ad0f0a3e14a3988cea56b20d441b8012a1a74bd486952a7a3620d6404f835d06660fac8c84ddf86fa084c38a8d790e8646c41ac8583098a227c6ef529d923632f2948d2331b25127e07483870fc24a4430a8c9f113e127a948c0e9070e027c39e80dd06ba06048c8527d904253e443252798c8a48cc31b44c39266130c5d0525d9146493e3e985c10fad3c2e4228f0aa473228c2ff85fd0fa61f642c6856aa46718042ff8092a4470fb44a552198726321290bc43b247147a604d809d089139be48d8e6e97172e2c9b251d79bf62ce28ccc34b0c2d46264568b62a2f70e6c6b651638dc2004a8abc7f316790f1e1e683c7031201ea6d4ce2b1b52024a898d0a7285632220d8c3ed036144260368b1521d727745a24e4180ee3c4472083cca1d3288446388c915121fa49a74c238c06308a86ac2952b314316415841d11d1403e495900e8fab4be43ea4fad8e363eb23fbc32701321fda84dc72b0a12423631a86cb1b7318e46dc8634a1074e8c3e880730ab6004a835c53d0a593cbe394858d25f23cba82fc8451fe3211c0094f998d1e2ca27c4c42d00253d769e38789012a31d272fc781095a215a04bc6050c06024a04ac1c31cbd024e0498097012a004a797c7c10efd3c7e2c387d09e0b1fd42f1888e9de34ce4216848c9dcf0784773449f8302127a773c64d1e1d3b8e11f8797182d3a9e3278bf29d471a3c5a24e758d1e2d02728c83d1076004a722c70d0e161794329400d801a18f271bc6b1168538d68508ea316fd37c64918c1d091537b62808f3099ff15f47254c178e52305a67dcac315b62c5c8028b2a99bf239c5b64ccb85660c9226ec64d009e1372662d0d50e0d31460eb870897cf2c540628b06973f4d84683823f20f62f6c0df83750a124f824fdc0c505d651543ec87fb25f127c647382dd11d5278e1cf8c5093c3004c368927c939f382461e86a90802236a4d6cd871de2148a456c7230ff2235c3a9874d8b2a331236ec39b15c51106430845e86db1904701416b888e004a063c8db0d523b8a038c3d721064fba021cb0722ae2b7201ec3070712094a019cf8509621e1200bc6cd173d004e00f93ad002a005c0098043006641ac71b401f806638dc00a80170026010c94e8df1003e1d3440e90672985007e00f84411c69007e0d7801f2a76005c00a801313c6015400b8013002a00cc71b804311d223ac40e86ad24f24e4435889e12a4e00cc71b8017002a228c394816a8067005c00a8013253a37c41b693ad13e238d4038836d275a319c47588e918c21b745f393910066))) (q (q (ReplayFast.packedGroup 6 0x8923b8c64b17e51bfe32585368dcf24a461d41358d3e099403680c501e204d448d864f180222e41d18888826b246c09a4603873648aa23ec23f0f0d04d609a806d08fa1c84872447d84ca031423e80f1111111f609a860504ca01b406280f129ba52bc48e8e9511b630745e986871f664aa445483970ee2302a09ac26500da031407886ff1d9604d4a6e94af123a30ec74a88db1f6653a44548603012620543cc88a90c063aa4441847d0d8a3cec3734815981a04d60368ecb018a03c440a878d026a30f479c8e8711bd04d603688150f1a3b2c37f885718ca01b437f881510ae0074036878d1b8a246c016813490af1e347658f870d0e061c48d903e902b099406280f11236222237fd27704ca01b4062858d0dfe1e3440a82c5243d1bfe37f8c7d1bde3412407c5091e491bfe2e0885728360264824866e8c631b746b6462f91fe31ec37f84438886004a067c339087e54dc47e85c70572215498a82ed17520f4c20080cf02d9180648d89ce831708d491988a7073a062c6698f2283171924300839d031518b655e8aef15aa401457a42358c82429432093a90bfa18042ff9233036218bc36786cb046a307c1b688bb073618c211ac1b10d961b3c009862f2466229c31682351abd18b60d886cb0d9e18bc32093a90bfa18042ff92330b2218b4132879f124a45ac1dd8edf1eee4e249c9802b278a310a316c1b10d961b3c320862d0f6e203c48c462d83621b2c367862f0c5a18042ff92331146549c9d58e9692334ea431785fd0c0217fc919863192320eec8b5436798822c4a0d8c641275248cc45181b10eba09140f183670f261e343188e410776142c7858e3d12362b8c5b08e85157e2c0c8028fc29d0b0fb4a2e46318f2648cc1228641114e3a5c1b88631022222bc6ac9083198b1f1c2dd8cc49c831e4c91982450c82229c8f48d4d115e0dd431881111ab20bcc0094d4da10628060da931286cf06c40f19233048a19049d485fd1146307c1b68d57095a1e04318881d1d2e3c9c9df82f31d5e06d4208836711d22f5a1b3d48f259a1f6c3fd91651d09078e45388a31a9906c632093a900a648cc45388a303c6249448d8367073608dc9f68a01040a081c0d89501164906c60fa80e9221231040d8837f06b907d60fa8ad286cf17f49d4891906ce2afc5668ac915a62aec40f830710ce1f6c7208aca86cf17f49d48919205e2d9c5898b2515d20d9c1078c8086cf17f49d485910bd224648178b43164a03a45898ae9008e4194309868d16b22dbc5b3881f156628ec69388e927522dbc5598a7b1626104420c841b1ede4ea42fe86010bfe48cc45388a30a1e18ec08883672a5139062fe86010bfe48cc45388a31c8140be2fe85e901d240bc5838cf30c2540be2fe92330c0217fc45388a31a321a3c9fb8b3f168a2b7440f8d6f0fb62cf4720c29520de1f4c92e80af0ad621641798e410c752ebe3f291bc923340bc2c8c591175e2afa2c8c38306fe2b5a1b3c01306f60d9c8179477051e45c20f1c6410bfe22e41cd93b91c7a18ec0888591210609942f493a90c8222e41cd88b50bfe4ee431d81111c7a1644841879f00260dec2fe9233114e228c0f18075044e3ceca3b92391dbe4e247bb9393278a24629c9cae9200a2d3a7bbcf771579078e0f192630e1e178c3555083a626420c0f145918c8222e41bd93a90bfa229c2c887070e1617749af939311b60f34817d48f1dbe40bc3478ac5278b1a3c5118a6315362d146908af28b23190445a93a90bfa229c9e281e30e1e17742c887b7101e1aaa9e2c68b0d52063c0c481950e1e0f342ee902ea773143c2db809b22054ea691993a9121e190436688fb269a171471ece3d0c754b6e36f92da9dbf3b7c55f5239a4664d2c91c53a98c0217fc9d086e10dbe18bc8b553a1921e23fa9c7c8491096004a88fd34d0a163562488c9112759203e88f880f187a2034132891b1842236c0c693b90e15447e45185ff123649dc46c86a718420b0488f537592361ffa5fdc23917f5482e39482eb219a47042884f77958e2aec7a58f7698d3415c55d4919963e1be65e18b488deb1be473c426584ca0e5c37a891918d2236446b86a7183931a64048885183a1246634849084cb099437a89191cd64dd49058bcd02d54dd613289191cd64bca9b3c1c126cd099637a87ab26ea1eb4132928527114dd637a87ab0f5a099448c93751f7a4e3c56f8b09158e0df494293a900554e3e48c93751f7a1bd43c987ad271e2b848028ac8a71f1bd49d087ad12324dd47de84cb173a45f455d5375a6ea1bd43d587930f5a099448c93c5271e2d445758b5b029236229e2cb3915ba401465e8ac4a71f4a1437a879327421eac3d6826512324e3c3588cbd1a3e345a9d4c32f00e14e869ba86f50f564ea413293a10f5a4e7c44d821317d54eb63208c02a75317b458c53a18bda2ce29cfc5ed15b94e565a88b01162a4e467a58aeaa71f2cac5788b051e962b6a9c4cb1b15de2b647a58b02a6eb1bd43c9806ca40b17cc59e402b95ea2b540158aee8deb246401786f4a3a7026c04c885aa38f474c8e38e6b02d51bd648c88b50c9e246445b837b240a1bd43f9826528214db61978ad4a6d32c1c20b8af281b303640494cd79ca2335c00951c7a38e4bcc8f352d791fa070c47d52d1957e2b5c8028b02a2872bdc73e8aee821b0cbc580403f821a) (ReplayFast.packedGroup 6 0x48a45894573928227342b9462396b22fdc2f98ab314f620744118eb51e56250435692f318c6245c37586ef139a347c31191a3162613842b98e4b15d21ea489d8545067a31e22b9c5d10ae615f43304db98ff22cd400a8b4316b236a45b587f116ce418c6dc8d7116de375648b8dd49bd70e5409e4dd5a4e633826dcc1dd02de1f6c5898115166a17cc5b38b59156629ec51d873517ee35c45b78db91b02366c6f5862301ea19342768b7b15d24a8c725882323f217446ea89c9035206746f74b7b809e2dea6f7cba1060a0e0422e4dd59b0217cc5bf8df31362421c30a86130d1a133a6dccbf70be62acc53d8a3b0d5a1acc9d3881d10463ad45e08b7f08222bfc19a8627269e37cc003814f016a44c43468612866b13b43af88a1066a0cdc4994da9802a1fe43f887db0b72328c6d48db909dd371632593ec9b733a944948d39170e2c1a6d4c5b9121e3a92651c5b90c824fb2611c1f315e51afe4738ba5293116e63fc86bf0ffa418c3fd87f10fb616e45ac93cf291e308c95145b98b7200543ed8b87194533be20d8d5a994729d41cb8d39160d308e1cb892903be4ce4a264bcf98ca2b3253cc64f214916e63ed87f120c6005447787fb0e4634e459f8add167629e440f861b1b660a7c6b786ad1c32365c5838679085216e4a354a799652062c70c829e91df1fe400a86bf0fb623bc5a249e1802a2d143fc87db11df34e45b748538bda2c1a33cc67909563e9a09fc0db01ea04fa40ccd43179d1fde68f8b188e930564a5146bf921e181629c8557a4e6111c4f04539921e144647f88fd10964bca277cb6716de2cd45ac8d71168511ae5b793cf11d10f9687290df01250f265b98b0086071ddc63e4291895a1fda121cf1d154a024a0d7d12921a5046e2be8864802b046c06280150ff21fc42ab906302de1f6c0d7803904860a4459a8a1f166e2a5c5968af1103e239c2d391b3229a3df447442918fb61fc43fc906302de03142ab8015023606bc01c82430caa17ac624829116022dbc5428b5b236645341f38ba113aa27241e485a70d7e06ac3138ffd06050f268858d9b09de0c0e3b288ee852331242f5803918aa0a4457b8b59154640848d9914d1f623df474742918bd631546248039103e319c6d990db1032219443381ad05b2255c6fa89c71a4e261c2e8830309d64d3c11842439466090a0d7c11b018a00543fc87f10aae418c0b787db035e28cc539824395562d9c5b48b5515f6231c46283e50d2e349c8628b311b6e07f67be8e8f12ad046e3fe912920c617f46e286c302361a0c2b4815f82be024a0d7c1af002a1fe45ac85570fb6393c46341af818a1fe42ab906302de1f6c0d78a1315162bfc580881f11ce231c8d988670eda23a41548c4b21d906be3ed87f10ff219540628b7316de29ec55993cf10ca239c2d3876d11d2408420f896112ae47e427588dc8307086caaa415b8c6e18f431f850e82371c8c19d8ea8802b046c0ad85670f82060c00a85fd21bd005600a82430521060e0ad87c10ace046c00e87fd25ea17f412292bc82b7046c3fc87f1018a056c3fe91290aae418c3fd87231b8a06bc0fe87d9203e0a4404d86c50d0a214c0c187890f023dcc99b84e10b6e14e4386870929ca24b4329927101ea3952148c01d257907f608d88451baa00520d7c2910a21046e3f880c50ffa44a42ab8723035e024c715856928c61ab43618ca3108e046c27093612216539208dca7902361e1a0d7c72321c9056e3fe91290aae418c3fc872302b6006c302815f0d06505c36186c900da1e343a488a9005a032c49486f30812065a0adc7fd22521c8c0ad80931c5615a4a31806d0f1a09ac288415b87921ff4894855720c61c8c0ad806d0f1a07f4454867d035e21149ae84ac87931ff489490630e462f3c2fe806d0f1a308c34285670f82410c7058f8308d6192c0fb801519de074c1e44c238d921b1433b81af835e4d2c288446b803a090c23545578aae418c0b087fd22521b243628013184615a41a092169847308ca2f86869847528c9d58bdc8aaf418c0b08557294643540ca86850ace0eea2abd06302c2308c1a087fd1b52155c0498fbb0326181476045579b5251b42b38689031205a403d8557012536de2f58c549b3f1a5c1f6956f12ae0be44b98597039d0d0619f83409abf237c3ad83d51d11342e2688d0a99930784326870898fb004c4228cda8b3318fc66742bf88520ff46cf88d90b32122c244818f057e01ea63cc4d101253196327929d214a2c3c078806d167e27745b34c439afe10fc48788ff11fa1b4c368918e98831a3c62140f181e22d2c61dc78d1fcd1b1e1d2864f1e2d03c607884cb220e2c82078cbd1166217ac65e861101e2246c5b340f198762da43478b3f0c9e03c4363955898774b4c5ae4105820a4e02606cecb0ede041431c4bd1873a042c5e888a7199248ca5e8c39d0c923ebc5bb850b17a2070c60688a529712f4678e8bd0981b19245bb850b1f5e070ca5c8bdb06760cf47ae453d9e4e12b429e836f27192f469e386331d2d24660e18f26825f1e64281812f1aae48cc42b48bba5ca2f42441ce510f0d20563cd839b1029089613c827725ca0c7411246ff8dfe0e94036864f2455215e6dc8c788dff01b437f85fd0f360e6c6db8bd500a620567bd88151a1d1bfe036879b0dfe014c1cd823f1ef6343c97288158576)) (q (ReplayFast.packedGroup 6 0x2fc649493ac8ca31e7c5f846498c923ecc0368af315ee19441cb8bf516022bbc0468af10c82306c57f862d050e21da328c64900da3ecc5808af715e61944577808d15e2190462b887715fe246c70191c3117119463288c5784ca404c57f46518c962af443b8aff1d42246c2c892b715f2031c0748c568c9319443248fb315ee4a7457f8877124a330a328cfb316022bdc0368af315e20234577839d0ca221dc7c34fb39f6640bc3258e3aa05f40bc57f806d15e6404e347954a9f673ecc8098aff205f155c57c501395ea4abc8a14ff3921e38c27d9caf500da2bcc1328aff0d1e2bbc265912e9f0f4a7457f4f839f06246c7524f8392361ffe3ff8af89eef03bc6374f6f80a620527afc20d1b72445a7aec1e1072a123a795ca391ead3c9e577905715793c7611f833d06f13b2e2d882d112ad08463f082111b593b06345912e8b5317b433186610b520544043855280830c842f287af1d3a22643f988031016324467e900f03be171c7f9848d05e60102757cc93100630747f188e11d53087c6104e958d9e042452c4e8f8d323a1607386129cab4f6c7204a9582f62a52720ca212b3d38f63f083e9042a4572705c41b1d1d37ce413841911d137be3c88bc71c5102e605c92409bc30ccc07183589b73226c44f8fc88aaf2424288c5570a2136be97988fe898741643a0873f041a130a3b7c76f1b5d35a60e093a29a03190c7d745198a321842482c90511f931767fb8c5c819f03140674071889601c2677c71524f911ce0628472801b48cc0064cd386fe488a63cc5fd202528f619d8cd288ff058c23f49fb9bc20d024a5c5ff213523ce19c921691e323c409a433da7a603ba0aecd01026903be19d80ee81270574049415782ae024a0b1c1630125043e087809281db03b4049416982d2024a06ac0d50125032e065809281af035c04940d181a2024a066c0cd012503be19e809281a7034c04940b38166024a00dc01b01dd05b600d816c803300640b646e196ce2ba45898c811649188e562924515a1167e3478adc8aeb33cc5834573a0c64972229c37f076b03a41eb945a866b18ec31c86e10dbe48e2154c7f91b520aa45898b59066a252c00a8b430bda1fc430d8b67156629ec3ed83b50d1a15ec63186111c9621b44328b2509762ba417f881d279e208440f87a908a61b342b985750b3e06644a089df0d81167e3918a3d247227ec31a45758bb213fc2a245738bda1a3430885750cc1114e2b993ce876b1fe43f88b671b522d64154833512962c4c00a906302de1f6c63c83b510ce114c20885738d9a3ad2229c7f90fe22d9c6d487db0552219c40e83350ff22dac58986cd178220b457f43b58fb61fc43fc906302de00545898b6718f22acc53d8a3b060a254c693899508a620744108d5b076a1ab40d681a71782373a1dac7f9103a00545a185ed14f628ec36683b509c21d7c31a923303ca15cc2f6814d1a82127433443b58ff21fc45b38eb508222c4c18282ff002a2d0c9a7827f11e62bfc0a68623076915ce5e08afe88a71fe43f88b67156629ec51d906302de2c4c39a87db16d600545a18305129e167c6ad88650b96019c4e689c50bda114c35681a70ba215cc0ee87090d16184467786668ae71fe43f88b67060a0bfc568838d0ae5114e3fc87f116ce2acc53d8a3b20c605bc58987350fb62dac00a8b43060a253c2cf88650b96019c4e689c518f217b42e886cd1ad21a2c38481c703ba2b441c684529ad317b4308866119df12f42a9459f90ca26cc2f685cd0b4e167c2d087670e3a1c6c33484cf126e02dc30a4c7996ce2d0c5598a7b14762dbc9e7846b144a33bc433494b8ff22c4c3f88b67002a2d0c5598a7b1476418c0b787db12962dbc9e7846b144a2194433841b0af6356a4a5c63f0ff21fc45b38b13002a2d0c5598a7b1476418c0b787db164a318c63c86cd129531e640e884b1092219443380130b9a06646ad494b8ff22dac00a8b430fe22d9c5928c630bda2c4c5598a7b1476418c0b787db1206190c568838d1296219443385cd1ab6072c229c0e908a645f24a5c7f916262dac568838d082231e40e5894b08b131e63fc87f116ce20842088b13156629ec51d906302de356c4a5845698c717b48ad494b8ff210fc311cb1307ae2bfa2b9c7f915a2186c5598a7b1476418c0b79167034206ac7af42a98ff21fc46d48b6b066a2d648318573122e11ac3f887f9279e2dbc00a906316ce2d0c5598a7b147605bc3ed862315a236cc35b86b510ca219c6258b7f0af62e8415382a9070e252a2bdc5ed0d1a15ec308462388221fc43fc93cf16de418c0ef8b670fb6190c6d986ad10ca219c2e582f70e123eec92b457383be2d9c5ac857316de4f3c23584110fb636cc356886510ce172c17b92210e1915ce838928b1ad10cd63fc87f116ce2d6400a8b43166a418c6b88b6f0be62acc53d8a3b02de1f6c5fb85730c4a189c35686b324522c4c9d3881d10462f045bf833515fd15ce3fc8b351b722b4407b80f91b522dac00a8b4316b22fdc83187f116ce05bc3ed857308224c8421a843f16262bfc1c685f3156629ec51d93a710462dfc2f0833500ca1a349a7905c8ae71fe459a8db915a203dc07c80f5002a2d0c5ac8bf70be61fc45b38ab314f628ec3ed8d7116de188c432886717b2318c5bf89330e3a32c43b386210ae5318e16482ff25e6) (q (ReplayFast.packedGroup 6 0x1dfc57182450a0e1dec07783d086bf2c345af838105ee0274452872d0e560d7c2a58ae286bf1cac39688a511463c8441d823f0f0e170c1af80f5272e473c88e8b3c86bf08fc1bc84112461045e79087db163e1e541af880f165e045c04d809d107641246f685010bb6356479288932286244c4608b63161a22947bc8ae31c16152e3bd83d186460af4159928f07a210440b492511679045e58f81171e4213f43ca872b0a5a203c597854b1596179432689190a8a12ec72c8d6b0d161a3cabb8b3c92333c8427e8795101e2cbc2f2864d0a8a12ec6b589190d1654e22a5cf2109fa203c597835f022a014451884bb1a65045e7908b1f0f2a045c7168e510a96004a716ce2d11820d7c7bc8ae3169230fc57c4e2d9e421e546ab843d08fd24660cc880f165e23041af8f7915c63c843bd8b63107245a23bdd4b70b0a230c5868af91f72105c35c808f0817115c17d912e822f03bc58f840b06be2b8c79087950fb6045c2f28e2d16be1dec1ca89191d2e0de4123877d0026224c19182b3057a459c0b183cea2cf2c341f68b491ff7306457c49199e4219342f287950fb6246472ece5125c6004a48ccb0d07da075c0e1921b0e111dee79080ef0c9a1794205879506e60dd4876877b18ea24640eb843d0e121a2caa54e2d924a3fea08bcb1f1e4217941af8acb09c203bc4078b2f11823de43ca87db1c5a223c449892b12260bdc5868b630bd6189c8858e8f01f21ae46dd912f0832117422b8117242538b62058f21103a20e43be860716c5102e4078b2f08161384a6c440b901e0d7c79087951aae38b4083803f00a23c9441c8b6301ea2cbc7908a31081612ec6b591cf0d1650ec59e4e2d9e421e546ab835f0fb6394479887871e4a091c76d801300a241242ed8549112624ac19180791c59203e79087950a06355c72e8111101d397679087950a06355c919863f0c710d7e79087db047e0cf48b3835f165e0444755850306f2228c04a435f9e420d7c41c8b63103a1f6c8b381991cba0e4c5868399159634642c288e911ce104420c86b91e3a44bc07a8bb686bf1f6c79091671cba0e4c586839b16be0cf411f80310e261cb4395803f06f210f41af8af8a2cf08fc99187950026394418b91b89cbb08fc991833d0f2a3a649b281bf002639441729503196614d444941b38672059c8b684b722523a5cabb8e5d020e06cc2c386530e1145966588b528df32cf434785ed0df1456e4488eff10b5450e4958e5124f6450a407ce51101e043a8a1ce5100260c64448513b8a12142c0888289021d41ae5bc863897170e645c5410596f218e431a8109020a41aa5bcc8a316f248ca882c5090a1644125c5c10b17164d94898c50901dd44be5a487e92a3d441e8698b48a1cb193492350d38fd22a9c7208b5299331aec64c4f7995c643941bd9437070a2d7c4938f7916c2434c872943715c60e145af8927117a2c7c7b2806d167a27f434786f8a1db10c42198012a1cb2b8c1be8b0ca1a72b2c1c18ae2a1370c7c03d505da5e62402824c7950bb6223a0b6c16d037200620b6d397037205b2821cd391679346e48b8d1aa07f4b74817d50725e53f7e69380b1042a1d127d9cc97105248da72aca891ca93e3e51290e89f0f47741b8457d80ca16142be84c31fba4c9a7c1c4cb11361d0c68a8213042a08347e289431a4e16142bf86190a4e03a40244f6fa49a074273fc7911559353e3218b76998720a46094c57872a34c24d6c6b7083623aa324c1e11256278a316c73b1cfd0f966ae8611176a464a1b6c1a911d500b648d802c80570db448d83e500550db657f802b06da192c852954a8057315c57d864915de00ac5e88abd0c82180c56a862d0f1a30cc3ff8aec8c5b192401586410c0618b2148c4111a0d00ae577944106da00ac5e18af480570a4465e8abd135a2bfc7528a6100550a4662b8afb06da1924494891b15da2bfc6e88af50f1a1c847f38abd00a6330c1cd823f0522320a661caef06da192462b8afb1ba22bd43c687ff15a900ae0158aec935b315c57d836d0c92374457a878d1816552a1f2c02d0c91068e00a83e503461d52339d54b15fd18b662b862c86771e6c33989ad1fce0cec7b74c6d8c9e380a62bcc5717e6192262bc64f06da2af43208d2315e10f9639483e4989f07dc11049ad867a353a3ffc389008e1c844d68f8f19010db6324836d0f261e343cd87990c5b2bec57a862d14f22bb45c48f8686db19243ff8af10c820db44a58aff0d1e2bcc6368649021e044439682450f024e8c57c47ff8ffe1ed457647ff989e193c55e8c5719862bfc48d88b7073600ae48d837f0ffe00aa661cabd06fe17ac3248a131516294c347869715e603145808c79216a330c62a956499872e1c3ed82a127d22bd457c872127320f92627cc571c062bfc347869715e603145808cc31fce380c5768aff14262a2c5298abd06fe313c45a4cc38c9219ec49488bf18020e843164c578c92315c57689290059315e324864b1c062bfc3478af3018a2c0460d8af10d2e284c5458a531fce2af41bf802d189f249457d90b5241e47bcab24c1b8a06313a324c64900da2bcc60d87a518ae1a3c57f891b115a2be262bcc5717ea306a017c925005d306e0368af30c92306c3478f8315fd306e60d8c5795da19247c18d1915fd306e57b8aef17e22bc4275806d15e63b3c6cd8fdf1601) (ReplayFast.packedGroup 6 0x2b2c49588ab0fb6039c25185fb017f239c05f85da8bf722ac3ed81ad0d6e23a42edcb3d103a2ab444744a3812a396c264952d145e441a073c16f00f6039c74785eb24822cbc59e863f11010d7e04a88c11ef2396c5b184c91f6654b457181bb15963c8449588ab089628bc23f87db0a2e011c3dc835f05ee0c7c18c8f3d04b2079c11684a3111e207447388e919621d9c0d6912f00ae3a044b08cb9066e17ea251c2af0b96178c2ee8fe500f6004c39e816f033254721afc1bb1596025472d8b6309923ecc790892b08fe1f6c448915b103a0b2447388e9035a176c89741b386be076425181b28a63179496c44a388223c841908b63125622ac26480951cb628bc3ed952d11d223ac40e8b49154e4a94a288aad0bba2cf400986b708561d1c7c741b386be07647908321037624ac0d985e50bba014c0098aa71692128c04a8e5b16c613247d9952d115628bc790866d155a2cf487486650a6119b619087db21fe2432332cb63099228bc874841f15f20e4c94b45ab8d2a3b52264c09516a506ce7908321125622ac04a87db11322ab43d781b289470f54abe435f9e420c84495835f08ab0e4c247435f88223c841908b630fb623a440e94510bba43b20ddc1bb0d5a3c843ed835f167a06cc2f2864d207e2d8c05fc5ed0d1e11fc47388eb13e242a433081a50b5602fc897435f8d5a3c8449588ab012a1f6c0628aad0d921b145b18013063236fc44841bb83c23c8449588ab012a1f6c78c81b3018a2ab40dd831f22b622441798f5c837706cc0628b63012a28bc79091290e1a1c2c2f1864300f62cbc9aa8b4902de17ac6db8c9921a506ce37c8b1e82e7132c45e83a30bda07fc7918da52391045e4898e7325e623ea064c1d9125621fc2f18ef0817f015c34a88c902e6199433184a30b56154c537905a812b025459781bb16c613245af80bf0bd6326205fc0c90fb63c8408b8517036602541af845515c6112c59781bb16c611fc33680bf0a2a44ba05fc8ab09ce1ae463080bf00aa10844b389a68cdb11fc02385db225e139c63885248bb70fd407288c902f63392064c8c10fb63c8408b8517036602541af84551ef22b8c0dd80c916c513261af866d1e410326064955a88ab1e5c018832108fa1cac746435f812a2cbc46081bb16c6045c23f8b0d06be2b8c7bc8e0b08aa01fc17d841908ba023c47484c905b609645178047129911566db8e0b08fe115489783f1119111fe3f38b4888ab382c2c28db708171b8c89743d18d1e35721afc1bb012a2cbc0d981170a2e3c843ed8797006211f4452872b1d1a14341af839b1d9106ee04a8b2f03663c840628b3d0376104421a8447088a10fc009859d07a211f42e1922e87a32c342f988c115c63de41e886b30c4a52dc0ce88c308b106ee7908913186902560d980950a1203bc0dd840b16c6240c84891808817025428480ef037611540888379047e2b8c74b923308163d8c02a847f15f1115620581bb012a1424077850b09c2045c790903b00260de41b882c901ea44ec085837b0f261e5c5658b5f15c6011c9508525024a42542bf8c7108a9102e0dd80950a1203bc28584e1022e3c84205903b00260de41b882c901ea44ec085837b0f261e5c5658b5f15c6011c950852518c223ac092857f19f211560bb912e881706ec0888e9724663d8c04a850901de06ec0888379047e2b8c74b80b32466045c47586ad0816058c374440b96be025428480ef037604441bc823f15c6045c1b9837b18c208a40cc83d11d06176c56543d1961a52dc04788c30b0a102a0ddc0950a163c844608411274a2c3422a8013088e10f45b181bb0f2e2b8c7bc877b05f652dc46184568377025428584550026111c5b181bb03860444208850901de045c1e8823f048a2b8c91980b30dd3036406d81110332186c6808f6315962d7c95080ff12ce490463088eb13b21af21e8c0950a16115400981bb038614240d9878111461cb41e84455812a4e9420881b31e421f6c04c82c9048e111421d82e516c61154374877b9e421e5c4608f79161a023ca5b8c6111861614604912e8dd3142c3c0913b1cba224445187010c6d11562229422812b1f6c79081b31ab248cc22a80950a973564087836f0e561e2204ac0950c7a18e436590b705ca004a22ac1b31ab248cc22a863d0a96140636586cf0025115679081b308fa2b8c08b88c11ef235649198d4f15961404586804701ea044408781250e561e2486682290026096494684550ac6181e9228b3c88fb1e5c23e45018366356408b8f211182140407a810b021e2b2c39580310f122b8c7bc822906d20dbc0238259024a0bdc0e3892b091d14060d98d5924663c843ed863d0a0218e22edc0c926fd152e12391c52199140636786cb0dd2548400941b39e4220ec72881b3165e044436785010c7a152c91990ed1d2d14060d98b2f0a1203bc280454b9e4239440d98b2f0d9e0444614863d167a48cc74b868f087a52da280cf2110722d8c72881b3165e044440e877d0c0d06ce79081b31ca2045c492917b0a2e3c8c28081070c9e0e740eb814083673c8441c8b630c36394441e883b103a045c28b88e92406239c2088b3d0d5a06cc57c854b2a1e1e5c11f92eb0726014c45d454b80aa2b8a280cae3159640145a443d1a996447406d924116790d7e5868b5f07023c8441d809d16c6382c1af8031095a))))) (q (q (q (ReplayFast.packedGroup 6 0x34474987a7113a2b8c5868acb028600ac1eb90808257208c5244017802e0a14068890f025620e4427884d09924bcc009809b140104ae14280d1121e3a4c09588ff05e606d441f8879036e004a0dac90f01a222e47498017050a3fcc3db83a11a9a026c662412b921e034445c8e93002e0a1497988412385005e14281b525e6212c00b8b2f050a06d4979884b109e03140a1812b00550ae672d88a0836b4e8421f890f01a23dc400b80c50c0a00ac597812b865e11fa00bc28501a2243c36688b908c2005c04d85d90b321f1c09589112205005e23086cd121e005c93c934d11fd005e230931f0f32243c0688285036a0ae400b801285730ae40df853888c3243c366818b08c106d63668841107e21e4009870f036a3b6223fce5b097d0a1623f8285121e034406286051cb63a4c45c8c03197a0e6c251844512021b3459784bfa40a2282251d2f320ba111c00991030bba17643db447f82860cbc015440b91f6398c9794285a5a60a14068890f17e6300c2218b6108162d72221d3d125ae398c009440b97122c32142c90f0c0a2d220a1c90f087e310ca9b88fd1db20e74369828481a3050c068890f088a111c9798c7b0025050e3208143121e1814597414382860344325864f121e10d4302844525e6102c13288fb103a110c75288890d1611fc72d916488ff348c560444381a21114979890f11f620743028435028600ac325864f08862c7c2c88cb1113a1c6c5378aa7145e2b2c5718b0d008e0f5c70a8d3320ca348c2c090772071110e32581430056034420584350c9e2c2c68b83d70a61102e068890f0c0a10d40a1802b018a2d845868c411679050e21f80d18c82193c487853901a2050c47e840b11fe0ae4142d2f30da20bb419c82852629034629c864b0c9e243c062802b01a22304264844308fe2b249fb8e4f070612fc7528ae088ff2c7c9828ea508fd110e6948aca81a314e45b084430992128c29c86410c96193c487890511fe4bcc36886e50dda0b9c17888db11ae0b1428988ff0d5a217448282b911c63ffc0628ddb11123a1c40c8ea50ade088406888b30aaa35dc98a4555914a1d5c25d8d331595034645b837106ee1d2c5c680d08a630cbc3278ac914c23efc58544c9921e0d7a251c53916ba00ac29c864b0c9e243c13284a316c22d4c58f8acb08fe1e7c45b837b1a5111fe23f8b48897f132446544a3921e30d2242c0e9158911fe0478e7c888714e482a440b921e12146d7435fa68636ba0a1c90f0c5e050c979422583e600aa0b9c79b190502fe1cd823f044902e622188fe811f023c0b98b5e812b1a3c05c408f811e2d8c062835e811f02fc58688ab0992025472d808f155a3ecc59e89ad1772128a047c08f163e3c842f280bf161a132404a8e5b0fb623042058f7908fe3ecc251841b249a23a422e881d201111fe05f86e31619102e205824b017e2c3404a8e5b09923ecca968d91145e11fc790885d07da34647128479083644bc4ab80611529102e05f93bc83771a2c38440bd8d9e461a047c0bd03762d8c05f8b0d0816106c47586b7167a023c8428aca811f06ec5b1817316be02fc586840b08362d243f4838d011e14c2205c4c9017e2c340dd8b631b22025472d8cc308fe102a05ec1bb16c6176c04a80bf161a132472d8a2f08fe2cbc2759025114241b44fb934f0bf62d2470589591d9e2dfc05e898f1266155425f84a48377176c04a817316be02fc58684c91cb611fc79080c5167a244c2fa8b2f09d622844fb8cb117fa17ec4ac8d1f0376207405e86b3120244bc93a841107e207341c684588beb3c844899317002e4b6c0b545db8bea2d8c06285da8bf71dac16d87668beb025472d84c9017e2c342fa85e908fe330c6c885fb11920ac41f8912f083623ac29886ad1a022b2a2fdc17316be132404a8e5b017e2c342fa8cc30cae2cf44618d912a5a186c8428acb071a17ec71289610ccb106c60445f5812a05cc5af80bf161a132472d8a2f1e42217459784eb0be617d42fb8b3d018a27dca968cb10ed62d8c16d8b491986382c3f48fab1c8237d478a83f1128e2324024838d1ca9195e05f8b0d08fe1a5432b89f111d6106c89745fb817e2c3446180951c4a396c264952d145e3c8442e8cc3169223ac3f4841b0a6239540e6817f19c5176e2f68b3c8a63132404a817316be396c05f8b0d071a330ca968a2f08fe3c8442e8aa716922e847208a891332106c0e588eb208211720b9c17306bf2cf405f828793ba2c320b9c09500d902fe05f8b5f012a01b459e868f1e4205cc5b194d3124e1214979954082e7238c05f8b5f1e4205cc1af900b050d05ce05f8b5f169202540368b3d0d1e3c8445e8173163d0d7e57180bf16be2d2404a8f21124e1f6c5658051200a2c7c3d585e519aa192c92d888f1e8a216a073c6df22c502fe79087db01ce0d7c2f2902f0fb63c8404a892b06be179407386ad115602fc5b1435f81ce3c8458f81bb06be0c8407386ad163e06ec5b188eb0822239c40e835f1e4224ac3ed94510de211520ddc6ad099203143668b3d1c0e2cba073cf2101ce24ac38841b392560c8429840e79e4224ac455844b0992025472d87db16c606cc571952d1f660d7c58f85e501ce0c7c80b8899103a2ab447388e90ed22cf42fd822d0946015c34a914f1971039e79081b306be2c7c2f280951cb62d8c2648fb30376) (ReplayFast.packedGroup 6 0xcbc1ab835b06f61df4541864f221e547410986ff150d1df61f1832f07063efc5438a8f0bea1bfa19dc72906751ce63478a9b07c60cbc3068a830e7217ac8428a968e731df4543832f07c61a3c5b987db11562a6c34588a10f6e038c1ad82070e722a7c73f8fcf0eb51ede19788a116e62a6c03f807d00ae1edc4b7899102a6412c8bc47b7865e228454387db1486280c02c897f0f5634bc54787b7126e1c7488b8aa715462a7c24180ef1bdd1ede24987170e3603bc54f8def15451eae39c8a9c8efb1a3c5428b73115601fc03e805707c60cbc1c2805506ae519465580e30c16054c450897117de412a24cc49920451dee18c892b03c234c42478fbb275d1dce919903c8ee301cc009476f81222bac1c28b6c8e9f1e2c556474b8f2e2ab23a3c7532ace205a388c71925111be64c08216823f047c50246ed913e0cc48c886108cf3042c1bc8e97048e19e4009467dab12519c1b946798c8648cc05e4671927639a489286b1214e2d0a239d203165d0f260e987a50f69074e3d281d307921c8c33c840990ae140c6ab923287930f240e98dcb00a21bb4036847283a70f240e98409065211ce5b0826384c62c32204c2250121074e6e583c90f4a1c8c239806d065200540d18409291623d4904809714da087429984d50fa601ec33e8671108e065c0e98c7c88e7024411283c90e46372c3d28e190672350c2398fa70fb636a483184bb09a2024c4798c7d087a0f341ea88c72aa111ce39184728ddb1e9439087728dbf177c26a854e8da738e456d46798e461e942dc806d08e71d543a98a6d09aa134433644278e46384c3fc8a6d0ea64ae43eb43c98f4a284210cc3a10fa502460488b690792249410c8651197a2f5a1e4c0910c82193c59b8ad3079201b45a28b6904ca109c5b743c98432193c320809116d224943c98bd70e422dd43c2824506c219e4454409196c60f245a888ef01220074369892910ba2d8c1e48b5126ea1c8c10c847306520cfc14a906f0fa619b4a4d85c11e22155494c885888e72d8c1e48b510e460864239878d11aa1552239cb6307922d449ba8b6f0da624a4884409196c60f245a888ef16c60f245a8872326ea1b4c36f809116de24a458a8473291643aa239c74f1fcd02461e48b5116c64dd45b786d312522c54575837d0e462ecc3ac82c1056a11cc048802a88e701d42398d7a8dbf2b4c5b183c916a24dd45b786d312522c541f686df0dd30ca4372d24516891b7e5b183c916a24dd45b786d312522c54575837d1a5200aa36ec977039d1b4e5b183c916a24dd45b786d30c8230040368b450d1e429468c8b148da7086465e8b6307922d449ba86dd162a2c9c5698aeb0da61e343ff46d38da62dba36ecb37197a2b4c5b183c916a24dd45b78c0b0f1a01b42138b4487932d8c57583c916de15cc1d5802b1e962c521e4c7dd07920ca469d8b4484bf0764778421984322d6c36e825f124a246c36f425f84322d6c36e825f0f562fd436f8b630ae64e5236fcaeb16d22d448cb8b6e8dbb1e9412f8219123624a48848b6e8da701b487542198c9608643698c0084331dc432587991c0630c410c46d392522c545b187290c961e647018b6f1b96278456987550da3081c669466d8fa61f5c2e0856a8caf27342e8456f805e097c3d28799005619b41bd8f690c96195c2b7466da13a2d2a32bd46116122b5c109832f287918161e5843d0876004a2fac929187103e607c80f7170107f60fe85f482e73dec0b9823f0736343c45283710576492a0fec60503fa3f9a302cacb0c0a2d8432b868f167a0ca401587471c3a2c34336943716e519b64948c392905195e3028b612aa624a40fe8c0a8c0b07f463686048c53138476746059236524c0fe88b7005a181412586dc8c0b0deca4189cf282107f60fe8629123a1812314c5f529261e6c3c6879915c62d2458f9005159618141d18be48c0b2c342fa94930f1a1e643cd81fd15c60df494e941083fb18143c68657018a2d24a1b86290f362d745b08b63104e2094194802b03fa2b2c53c8a5483fb0ca40158b1f099603145b18ae3154e28bc537804703fa2cbc2fe86c318d64b1a0fecdd10d2e1a641f3914d03f9195e302878d0c5f50dc8218b608c531e64302d4930beb005c5b145dba79e2d622b9c91b100115be5858b551d422b84183929d123616445a980c710020f54a9584568aab1e347c0453990621f4a298c4c50e85144e1f9914722a513265b38b211d222d5426090ef0992138431444c9847e41ec473881d20ce517225fd0ed0026233411d91f089471e746874325886a0e540f08f5d09160af41928cd11cc511fe48b926d1b5d11863ce8c82874b13ac58143a184d64b3c449428580f220346f440b9a5e602e2131c3ed0c0d08665b78b1516a22e245b441b78ae621620dacb6f16a22d6c0a48e488363228c6064143a53a062c0da81430c8202f468086cb0431050e0d880171fce06d43cd818b02862d3c5ac8ef909c2353a0a1c02b03623f9c0da879b074a19048dd818b017a042c6a78d01028602bc36582630ede0ddc5ed91df16e506d67f381b117a21eda0d8cfe70c825534791818b197a22bc0858143998e18da068c695129d005e4878cbd01a238ec487860502861b3400b80d11d261e944878651036202f496390830b6e440a0a1cb2f036a031459e85f302863d9c01541b5802e)) (q (ReplayFast.packedGroup 6 0x424c0a689330f422c8c02390a11f56216ca3282cb04b109ee3a7874b0f9e2d32035ca77004e084c83b8b4d0f163eb45ab406992561774034827b0022026c021802705aa1ce41f18b7311921f6c2c282af00d62d0434a8b5f19424ad4109889506422b9a13dc01116e609ec035c7db0e9e2ab477e808e80d3177404d892b0086081c00883e3075201a45b988c90fb61a2c77f888f063e20d42e385c10b8a023c807875b00f6134c26a8f0904f61a142fe806b272e18f213dc3e311820cbc306862280d317744958043040e00441f188c1065e0ea456780e921020d5c573837b064209ec139889900a608fc3ed888911960dbc73a859900d10a9609c813d0c9a3c8a0d7c1e102fe34c200fc32121da123c44481d90366007c029950282ff177477f88971e023eec4384043865e0f8c1ad802505aa1ce45b988c90b0a05fc021873519420cbc1f1835b119205fc5b98e53120a004415290a3076e069405b868f2a66054c4b7899d035e2db420b841c835f0cbc1f1835b119205fc5b982a5076e02dc85181a50d1e054c4b695330542010c1d18e5306f6241439c88c1070a34bc08187a309062b4c5658623157e256c5df853b035e007a241c41111820ea43248b150aea543c52b940b1dc64284582906d2a55107602a839087cf043c06c4043865e0f8c1ad88c90c160cbc4508b73011e0f8c1ad88c902fe16141d180251ca60b5448280110e72010c5a68a6716a232841c282a52146040c77183b7168e02dc38e871b127224f44b88995248a1072021c3e3119205fc5b98585004a1ce4197912b222e24fc4a98971132a424c347804287470cbc1f1835b004a0b5439c8a7316e623242c2817f07ce2d2c1d18d270c16038c2fa43e785aa0f8c729801116ca0e1c5668d2f161e0cbc1ad890511920ea49fd80db06f6078430f860b16620f9c3268ef287cf0f8c008890511820b5448783a927f60cbc450871316e61f6ca45821b012e39fc3a98b691642526c1f384c91a3e03d45aa904f047e068c72f43e787c623243458d4685ab1ce40088483146e241442e83e712c625ac28a8b6d1c7e0f8c4648b73065e000c16a835b0c16038c02188a1083a0eca241ce3f09050b560138b730fba0f8c4648585241e1ce4197893f12a609f44b88981132a228410b82d5018623ba241c483004e2dcc3ee83e3119216149078739065e14541f3895312d6258c4c082d500860d5c1c28217000a23be0f49346808714541f188c916e60cbc30580e31142054c0d2804289070f8c48288c90d162dcc2c287db241e1ce41978e5306b60dec1c2802502fe040c49f8953129e25c44ca860b01c622840218411083a29fc5b18b45090603bc74c926516b5107620e841f20964f52021d4651956010c825467b87c6232434a8b730b0a1ce4197867b11dd241639c83e311820cbc06288d516e623242c28905121a30145f6835721720abc49f895312e226542ba82d5016e246492281529233021420a8911a1165192487d245167d0b561f1832f076645e416a908a921b0f8c46488c1070215d2482c01107c623240628e7491df09f445043af8d9a245c80183ae91ab245c46a8ce0875f245c94583af002523561f180c50c0e245c9394437922e0dec1c28387020648a49798437062a123c0f0930a917b06542dd870c9177244c459c8330815222624493f5246922063478b3890ff1c54595485b94ee28dc5c048579ffe228240bc7a325491eae3d183210df30e4c13d467b8cba17e40f491788beb469445043a3a2561f945a5427d855e4e743d540118746031413e801116a217d4aa48b688beb3d0c048427d87460314008827d07c60cbc048864f0bea500a1d1c01107c6005c372427d80224fb400b809081e324d45834043810a054a008c043002201b40789549072e24a419783e3116e1e4c3cd8bcf21022b92078c043002201b41cb80f10f261e6c0f940f192522dd41f1832f0cf622fc563864b2a66420402982071ef62b7a021c01100da010c1f1832f04fa55245878793124a0e8c45f837b06ae30fc0748ad701e22afa1d1c64b0c82193c72b427d80da1d741f183a916123f0c3908b730fb62c342aa8755040e14cc729949b06f629d2008c043118200442ba8dcc8023004471f892904fa0e8c33d8b750f262ce4aa48b3e84fb0f8c1978ac5090a42041ab8add06f635b2008c04307c60cbc0088e3f16722c1c4948a79158a42047528adc80230f8c00892451675004602183e3065e429c38a88a113fa214c2f68b3f04fa4e7c320801084fb084c7e3835a80872e1c20b87db28ca09f437c88170e6a023c22583e3065e3efc922804300da2066394853880870f8c460804303fe188a40bc6f910ba346420b8cab02ea2e1c2c2832f21461ce440b8c051941205e37c844b07c60cbc40b81ff27de2494752481786fa112c2c88adf0c9e194237ccd19082e32ac0ba8b870b0a519419790a30e720f8c37c8025016e254c693899512d631043058153010a412c45046f986ae0d6c1be837f004e07a45e7895317121be2407c017156d1f9e4c890928f6f43ec555477d870a0e1c5438a83064210d47ae47399b9a1a3c54d8a850e722abc036877d01b603a4541864f0f6e2a7c328954d03e51ede32780f1150e30fc7a5837b151e4724a2c8c3081e307fcaa480f08efb01b4040807f00fa016c02b805907c6) (ReplayFast.packedGroup 6 0x1f0c8c7875b02c6056498e42ef8e521dfc177906301260564283801285df1d6c3e884a70b1205a497c429783f6204414b42c39dda05b212ac223010201fc03e805b00ae01647f0951d058608a410980a701460952161c309182d088e394824b010201fc03e805b00ae016453682ef2a3a088c11381f70586120c29c8aaa8907000c55983090e52029c05487dd0905132654783ed06fa117a20ec7f110310bbe1258a6d06121074177847715550bbe1258a6d083a081c1848729014e02a41778aaf0aaa3e943ed84838f022074434441d840e1d4440c82ef155e1ca4125841d018a1f5c1e4949a883b1ca43e987d7108a3fe2177c3852061000e1258309083a2a7c39487f90ea6384c2138a6d0caa3bf43e987d7150a20c442385890006004c545869f0d9227ec1779406883b0c2420e8aaf09060dec06844838e6a435a20ec7352a250c26125841d0612120c55783ab123632f42c84483870a1072184cab3083a0c241c28aae8613016402d807d00fe020402b83092a3a029c05487930f6d0ade15b8c20883b0c2486b43b782224e8a1d1c7290a121e2431a8d690c710c26184878b15561e345578729014e028c1c282590452456486d43918e521e249d1837486b71384151430989c21e3c54982a3814602a4292427b91d2239c0d6827b05462dfc54d9203152d0a8e531920314bd09ee35c86b5165109ce6258308837f043445041b590ce19ac53e41a5a27e08ac64485af09e105d60218b00828f082c5ad413d824606740934091863601ea007c00f0c9602448058b151cde2dbc1f685370dc9003e00780910f4e04f47f38ad2827b051c4948b15001e04f45b783ed06fe1ba46948b00828f003c7528090827b02443d3891b2311034648d88b6801f0244007833b16c5003e0a38b370c82003c5b4813d01a1051e0a48091028e07fc6998ad2828f2c9c03686d716a22da409e8e3120ae2b4a09ec91b0369034606888b8801f003c04840d187360242061c63f1835010e008890501862db406883e3065e1dbc1ab804315d63f2c6b0802705aa1ce45b9911111910346482801101862db412580d1027a3c341ad413d920a0b540618b69064203440088b6d00861ce4197892b027a0dec1c38ad30c9243b420881af28ca32ac3a581e905462d140a78146827b241416a80c316d2010c10383e3065e0d5c0d2817516a201a448282d501862da40ba8b510f460f8c0218207065e0d5c0d28b2701b624ac19080d10496009c39c81e1073e19240d78273082231d4a3281bf03d20a8c09e82170c8626047ff8a0912a505d648280c307c6010c00882d516d20cbc1ab827b016e24ac19080d10e720854106814702ea2b4c1cf8649035e43b20bac32f0e720044482804301860b545b480d1041a0f8c1ab827b016e08540a38207034a0c8408a8174834b0c843d78f3303490dbe8d68b5a84f70f8c1978357120a0b540618b690766104432481a581d22b4a0bac0530df1051e1258a7f004e1d2c3d187af0f2e2d145a88b2716b624bc7d68d491729034648282d501862da40088b6d07c60cbc464817521720ecc1c38f0d0822192456940c381a2092c28a80c281a306941f1801f11923d340a383a28187007c5b983e31192161402182af004e1ce4197893f04fa25c4450827b083e105c52b80d1018600144d4427b87c623240219465195607a413d41a58022007c5b983e31192161402182af004e0b5439c832f1622105ca328cab03d205d44a989eb034a228413dc65d0185069615792928107190c89e401f85aa01ac00f8043004e1ce41f18b7311920abc2c28083034a51940f4911316e60f8c464858500860abc0138739129e004453b832f04fa19ec06188a0834b010c0138b7307c623242c282af0e72007c0358083127e267c008811508960cbc02a827d072209ea0a9c60b1141020e00882d516ca0f8c460832f075205bc0ba90b907660dec49581e1082233c2035c01f07c60cbc464806b010605d485c81470766040c20886488187010c5b982af07c623242c28739004e254c4ca893f12e20cbc84980c302a602140d289108107010c0138b7307c623242c282af0e7224fc4b88d2700d6007c197892b03c2051c13e835b1142040c4f1841128ca32ac0f480c30cba054c0418fc480d72dcc1f188c90b0a007c021802705aa1ce41978a730006034459f851504fa22848429448803f0b5400883e3065e007c5b2860d159901a602987aa803f00441f1832f06de007c8408ace803f00441b7806b00d223041d48ae712560e4c00f436f80d601a41f188c1075223240a3836f074742e41ad436f92560dec00f810286b70cbc39c8043004e0f8c4648b730b0a09f413dc8a10c160d5a0a3c04316e60abc1f188c90b0a009c16a873904f501ae021802705aa1ce41f1806b16e623242c282af028e09ee6b08385217232820a3c0112966292c55d80d10e962b12068c04316e60abc1f188c90b0a009c39c867b01a101ae021802700221ce41f1832f14ee2b3c13d8b4100d62b9c3d187af0f2e2d345918b57042a08347d68715114235242fc81470fcd01ae008804304f62d0439c83e3065e084c1c18b4d1da638543d0878b00d62c8c5ab8693119615fc2bc835b09d21ad441485b286b70044021827b065e0f8c1098b4d16821ce41c18e15041e009c53b82090f162d5c7d689371322))) (q (q (ReplayFast.packedGroup 6 0xc9e49287231b524a5444785dd1ff21f42186c037007649c2184c0390076458217ac017001d0b9e8f4844905e6482a151c295051a058c0ac855f00f5095604d860483f70de41b98399143906be59f8265168105ce97c881a822f38dc59a408180fe15d45c4888080ff136c462407d8eae129c5f0406b81ce4f8a02dc6971ead016600180232266013202bc003004600d45d1400380d62abc08b800300da2a6a001c07d00fe0164040805700b6045c7d881af152e01ac5578017156e1ac4001864b1b362a4a001c06b155e005c55b817300d62abc0018a870f5a120a0b9c06b155e005c55b81fb156601f403f80590102015c02d81171f62000c543839b27da22fca8e892502e507ee0358aaf022e01b454d8265155606bc54b807d00fe0164040805700b6045c7d8806b155e005c6b88ab6835f01ac5578003150e0e6c0d7806b155e01f403f80590102015c02d81171f62000c5438017123624943208ab715662aac78b90a72a3906be0358c77155d05ce8538aaa822f000c543806b155e1e6c1cd8603047e35b432789290c9624940298d65064e0b9c0b940b9914648cc0fb87548067228c01940ab9226045c739883f017102a619080a8808306cc0208809183902a61cf9194814b024c03d40a3873e3fb2035c06b01462aaa035c06b151e06bc71283d7151609549428ab2814701ac54781af04aa2acc05481fa80d706bc05180a5061201ac54b80ab00062a1c0928a9305462a8c1ad907a854713ac151412583c20e4c32687a91dce013c7798d99020e1b7c03d81910326257c00985d91e8a3322035c07d00fe0164040805700b602ac0018a8707262e7c7d8812515660bd4186833924fe2a2c0358ab6861b000c54381af014602941b9931b09910bd60558003150e104421a90ed156e319c55587a3064224ac77f87f1154d049603e807f00b2020402b805b0a6e02ae040807f00fa016c02b805901560ce4545804309d102ae02c805b00fa01fc04080572a3a0bd455b81af00062a1c05180a5061a10a48768a8b00862acc49180ab15464edc07a81251506042c0f08a97239e2a6c34f86c5193a1c3476d85bb0b6e3562055c4291516010c55989230822000c543839318ce2aac19080ab1012324460e8f068157000c54381b301550c360d7830d090702a4555430d80062a1c05180a50c920c268688a8285eb000c5438917151a4bccaa08de71516010c55940a98152436a0d7c1af070e2a0a14bc7a3192506be0018a8707022a3c0f081af1556436c40e80a9156e245c21a913920b902a640e8003150e028c054881f154e2a8c11f87290f12320c270879d216508ae19e8dee835f0dec1c08a8f1156000c543808100fe01f402d805700b20c8449586491a621df4208842921da0f5455b8a8b035e0cbc3d187970e9654747d88a9b0e2a3d9c1d9865f11d507ee55b8557154d02ae54984cb0619000e14b8aaf070a0a5c55780030b65029e19c932c8007029c18482f5156602940fd845d151e0e540018a97231a010c545400381560c2400181fb11d61ab405280a708ba2a3c30d822a83f701f403f80590102015c02d80031f62029c05180ab06120bd4559825903f61d94114841111ca09542418a8f152e0e546ee837683f7000c055830905ea2acc47386ad0a72186c0fd8a8304aa2a3c115c92b1e3232520fdc07d00fe0164040805700b6000c7d88297155e02ac18482f5156614e45ec88e7014e028c12c822b2062217452180a5140607ec09280b50c4224c43b389e50e2a1fac1a988c68a7302ac18482f5156623a420880a7014609641148a97090614e45414483a7be120a29cc2970b122aba184c53901550bd612580a701460964818919d040e247c14b8aaf015601f403f80590102015c02d80031f620bd49428a9b151615e454b83090b672a0c2c4c0e903f50c2640180ab11c6000c321810b06120c349f990188af317cc76787631ecd0c2640185e50f42333c7d18e131ac502ae1848ab301562aac55b8555920e471a264c0f5240d0c260558aab156e0a5c55780a701460e140218259151608a421f833906f20954547891526ce5502055cab7052e2abc05380a909922acc18480ab00862a7c1148a8b154e1c8c21f833910d621b41bc881d0fb61f4c3e88bc1052616fc80844c9956e0a5c55780a912121324547838b1c4a0f5472688d88993016402d807d00fe020402b84c8852f0a5c40745399556000c03e807f00b2020402b805b22ea3ec229bcbf92a3d13a62648ab2852f01f403f80590102015c02d80031f620a5c559826522ea2aaa264c3ab2a3d0a5e14b8aab00fa01fc02c808100ae016c0018fb1014e02a4435881f101d120e12a8a8e861301f403f80590102015c02d8003232e3ec214bc297151e249c00180a527ca2a4c64a8f6515060bbe0748ce4852f0df412ac3ed1c49000e040807f00fa016c02b80590006547a111c7c9044107ee05180a5071e049a001c0031566029c040807f00fa016c02b80a900b2095455581fb21f654720fdc22300062acc184872903f60f54719875483f707ec12a8aab04460c2439480a701520a5c3aa881d0fb621a2055c0a7014602aa14bc22306121ca43aa80151e5e1f620fdc00315660c2439480a7014a0a5c3c081fb09910a5e11183090e523bba0fdc729061209ac11181fb052e0a349da82ef108a) (ReplayFast.packedGroup 6 0x2e1c90787e323de1f3a502c017001e03c45838ea514461e7c7b08ac5183e203c01580f1160e2e1c68c86e30b0a217439a8a23167a24dc7c582a11b2e0882078c01711560e5c53a80f1140a2cea078cb19168230e4007844b14222ca427580f1072e2cfc40f8a31196e029a518cc23001d28469d68b40940b368c5a04a038af2261c1184a018e423bd43aa49fb90122382370c6e115a127de03389b693eb070c96049f381de043c94f49e78876431a4f2d2f31205278e39488450fb12786122803286d320749b040d981de0da406c480780ea201c15d8be293b31384a1449a991662d820b5c44502d5237629e88dc934f3334728899fa586004a4cec0ef06e926467cf8ade92df42ec59e4961903e257e625886692b720749b0949292af02741c990ed1959254e04c8339087a12da4a8c08f1189253e21e916c828f051c5a8494d93a618da4a0c5b70af11fde3fb8b3a927f17d44b8487f90fe2cb249ecdd1168d24e62d984828ce32d2c1328b4e803f007c6d941b58a7a120a00fc93b0d6219c459f4003803e000c0da485b8006216a13ec00304f924de0018ca0823f000c00f811e8ddb000c00f86ec926b007c0018f828afb007c001857c812b007c001809481f3007c00180f89267000c7ef4931803e000c91343e58006007c1f2412b803e000c095492f8006007c6cf44c38006007c26149278006007c765491d803e000c65c49198006007c7204915800641d224fc01f0006127a058c0030161244600f800319cd243e001801f1c692436001801f20ed23f600f80031bbd23ee00f80031d0123be001801f254d232e001801f13cd22de001801f13e911e6001801f08f109d6001801f04e922c600f80031855222600f8003232111b6001801f08d9165e00185969103007c0018a4c8bc3007c2f048718006007c7e64869803e4e9a41fc00324e920d600f8003265d20a600f8f6a9037000c7da481980064dca408c01f0006356a407c01f000634823f5c01f1a8104c6001801f02611f9e00192828f8b000c00f87c48f9f007c001956e8f6f000c00f89608f57007c00195648efb000c00f8f148ef7000c00f8d3c884b007c00184248edf000c00f89f28ec7000c00f90b48ea3007c8d2474f803e000c7a845f9803e17e23a5c003224d1ce600f925e8df3007c79f46e98006448a372c01f1f891b5e00190fc8d2b007c82c467b8006007c83c465d8006007c62e46238006007c7be400b803e002a2fac01f127116fe00f89328b6f007c49b45b3803e24c22c4c01f00062dfa2bcc01f000637d229ec003003e255a29cc01f0006250229bc01f00062542045c01f0006022a29ac003127d13ce001895280cf000c03344e98006253a264c0031741120e0018d26888f000c7d54409803e24ba1adc1d7124a193c0a088bf10f207043874323912a4ebc191430d8c9a4372181c79d0e520c0a171cf0b1fe101ae0f0864700d6491a170c16d0c710a6e1708cca84af26fc27941058d1e2cfa07dc01d260d01ae2f292dd0ef6140201dc1e121c9007e1718a77003e120a01cc393173d00de19087971d5d007e00f8a4f01f629ac9aa810514b60d6c5338791171500d67418e5126f9007e9aa82e314ee0e1412580fb14d600e401a8257040e400401b8a4b003e295c6c38a7321c229ec4ee908514c5007e8cf8a53007629fc07d8a6b003e07cc8708a7a807700ec1868a5f05c629dc07d88f714d500ee1868a5f01f629ac01a803b0d9a11fc52d806b0f221022035c0fb14d60c3452f86cd08fe1324284806b114648cc11c8781053629ba035c0fb14d6132428486cd08fe296c0358447149501ae36686430c6e01ac4e9884f047a438a223c0c514c617b407d8a6b01d218542658a670e42341c223853c899303ec53586cd08fe296c0628a630bda2de431a8643149603a430a84cb20f6299a23fc5030f3a2de45c241058f3a140c3238104889310d423f42e385c64d52204d06114cd0d6e01a803b20c10b8e07d8a6b006a00ec1718a6706b64054204435b924a246c4948a7314f60d6c52b4409a0c2296a1adc2e31712299a171c0fb14d61c843c682e30812062c1ad88b1017a252c846853d207603bc3c08379274629ba1adc0fb14d6190460042e381f629ac320910e81f70c3452f82e301f61d7401c803b2a5a1c4c38a8a6f14ce328c3b6881d089229fc40f835a889323f447d945501cd0c2673580e685c729dc1718a7f061a297c07d8e6114dd0b8e1868a5f09060b8c224923309b6293c791830907161c7c52b444989060c3452f84490d963402224c449149e0e141844449861a297c241810b0c86340405e86ad0026316420342e3861a297c241864705c60c242248a4f14ce136c9198d010d5a132226dc3991479132607d88e714de207440f8a730bca1e848bf42e386f60c3452f810b01f6166417181d70d9e050438785350c750b8e1868a5f021603ec00984c924ce4f7c1718f5c899343b41c08a56861303ec01c8035007609641848c890eda0bdc5398a6f14ce20743f88891112a1e8452d85cb0a49120e5258387006f00d401b9176889300e401d8c8881f703ec53f80c514c6112452b89dd121229ea224c0fb122e29fa07dc0fb14ae0c244958a7281f70c24539891f14de00ec01c8c8914ce1c8c1868a5f14f60fb40218a5301f64914531435b985e29ca1a7c34f1191)) (q (ReplayFast.packedGroup 6 0x3c015826500e201b419d81f280db005c0078417253a01b405f89fd24a22c5c82b8ac280e3246c32088b9253a0cbc1cd8070825f31a456c4117803e15cc0168b1f002e007c48d8329017e180471087db0ae609940fe80c3253a003c08b8671025e35bc56f412f873635b445c8b471ae233da08bc91b1c421f6c2b986011596401468a8e5b0c622b8a061c01f1236030c2b98b0d06520ff411a40c3803e00b4061811714c24d1400f411787564a7456583ab163e005c0ae88ed017d030e015929d12362afc06188f100da04d46aa83d501d20cbc19d859106ad030e94e8b03161a2afc48d80c71d0e4bdc4299057161100b600f864b1c061ec40618ae3003e0994061864b1c061ec43d2802d002e003c5a98b49290635e43ed8e208187192c5228e030f62246c45c8017001e15cc2b7401f803e00bc00f81170c8a3a8408b801f025e007c00b81a3169e50545b38ae9022e030c05f85ed0c8a28ec5ac911721e64bbc81984c5072e23f48528b12822f045c00b8b6f03460ca437f8224822f045c5fa801e822f005c5b78117166a2c4c00b80bf16de007c0d18fb9240623ac57f881d0bb607f42088339200e1e64394839d258613f40b98cdb1e2217560b183cc873b207466081fc842313343468d6a83ff26b44f88588803f08440ff839d04222d8400b85d503462dbc5b3833b003e2d621cec2110dc230540a1421183462d3ca0a8211164a1b841ce81a30c9e249445f87932a0108460d18b4f164a2ba400b85d5017e17b47c68a3b16ce40cc3a18ebb04221c641cb861483ff07fc370c0170baa02fc2f681a31f1a45f456845d583462d3c37f8ae9065200ac2ea8f4b1625175649481a30dfe32f4a77426f84de073a2dcc6950b1113be29c89cc864f1d443a1426f8a6e25e20e9c5d100ce27320d1c3270e421e340e9826f065231e40d1426f84de2cd400b93210b7213bc5b381d3164a0c9c3c68b13002e2dbc20895110baa3f9c57487ff15a113be1938ea7124a074c13787210f1a3a943c28fa509765542193c26f002e01b45b78117002e2dbc5b0826f00da239c277881d0f3e0c9a2dcd01d002e074c5928b5904de16e45b781171b362cd22dcd01d00d909be617826e8347068c5b0426f96ce074c59281430c822b44137878d18662c4c9f687ff15d109be32093ed03a6050c5688b2515d2011c1c180e92196074c320814315a2005c03680bf0bda03a47e793f303a6050c5b085b90eb22fc410386e08187030c03641d38f4a09bc3d2801714ea192c1cd81d3116912a639284a90ea51b6e4c6858887c7061c0b6439781c603ac49c438991e6004a1add2e710be3452191c393067a08fc9d842f587323b6c1ba42bb820e2dea13bc277057609e2161c3991de50af63718d19125e2e1a0f1ce0b0dc617ac62a8d1908f22e1c20c892e835f031c59e40f1802e02fe0f1800f017e2b744558a23057a06bc5a180f1160e4da41be876281e3078c01588ab057a06bc5a183e3065e02fc56e80f1167236c41c18a7915890af642e81e3001e02fc61141e3817e03c459c81e316862cf4161835b160e2e2459f8925170e1f6c15e843d08764ad400985dd1dee0c8a15ec1e316860d6c5838b3d017e2b740788b3917122cfc4928b870fb60b0c15e82f5167600bc5ce8b18857b0ce415e928f081e061c479435b85860f540788b3903c62d0c1ad8b3f0fba231a1adc2c307f64ce44948b3d017e0e241cb847506b63c1479b879306320924053435b817e28547918b1915ba03c459c92b506b6401456243978fea178c4949451256a07646ed4389a6721fd4216842b08c64ad412fd4510bba178c12f801285870b0c49280bf15ba2cf40f18b43046a2c1c1be83ed170e1f6c1c48411087a10ec95a80130bba4a1c44a43898672249475883cb079a0a3414986db05ea09241bc81b9256a311c00942f58f2620c444842c383c62d0c0788b39167e2e245838929046b0e5c642842905864ed20f1c573167904b6412858881a3078c5ea8814817f04b43cd80bf07360342096c8ab017e06bc0788b3b046a005c701864b0c82003c0968b18846b2cec11a80bf123651d211ac7b1163222ac05f81af01e2005c320800f025b2ca440f91d6817f08d459d86e7160e02fc59f80f116722e245a140bf846a2cec3cd80f103fe04b4320864b00a602fa096c12d046b005c0078b4301e22ce48538b3f0f5a249411a8b290c822a0211ac017001e2d0c0788b39214e2cfc49287ad046a403458c4235802e003c5a180f11672429c59f81ff188a2b12096c603167503c6078812d12522c1a096c2f501e204b44928b3e825b04b41c4881f140904b611a812d15ba0c1c5a1886b1ade44642bf88ae940b30ec59d48af846a2d0c51188e918e21eaa407c4c90df10e26562812d15ba03c422588e3101e074c58c8047124a2cfc59d881f11d210446fe802b071232046c3820704524c944578d6f270e2cf20e9c92503a5266e6f981b4901f03c44718925167e1e340968add158a0f243ff8b188d8f1c8470c412d8d8e371458c87a7046a2d0c22580f114462b14029848506fe24941cd8b3f236e2ca44fe8c5f101e0cb4015812d13362cec40f84eb1ee908d648d80f19d4a03c45a19375167903c67528017001e28141e480f11f7a08d46118ab9167903c67528017140a2ca40078add167e03c45838a2306fa) (q (ReplayFast.packedGroup 6 0xabc30a83c90696038c4b281eb24d6243425086452215192e34c86970c1e0d5c1988333118e0abc1e4848312ca16cc24a824d0c8b189c0d580fc8c8314545118b2913fa4f9c6dd8d5d09d20d2445084990c631c742db46098d2e35ac2c18baa8c07370433543dd87ba03c45a08023119118065ad80c5167516c659c80c516a10fde29a8937134223141fb41b598aa36ec0da433f867e27fa2d7d2330c79169672892e88b231e3c39085032466044408784d10cde12e22b9c21b0f224b222b7c8311125146e04593c289bf1c5464485fb14050fc626684c511fa4bbc1cb40b7a5b639cc00980e723c900060038001016d0fbe2c1893687931a3c51186970991054e0788b4100461a6434b8a231182230c3f28153079213249fb8985075e0d548a983311b4e08c43b443c982a61a6451186970fca13244a287dd16723fac39180f11682008c56e879120f60f24669835d09c22c64024860f0a450f260788b4114463aac6418b291086078c5a241538d32288c34b87e509d225fc3ee80f11682008c13e82170662054c62f43af90c204ac0cfc457033e117a1a3ccb510c907ae34c86971446228413e88c680b303c45a080e90c2a12ec1c386130d321a5c0218af31446483c264897503d636d4669835d073a227458383d5097a131424a8b1916720d1c02c91ec868f10a4460811504960d1c9fb878f0e423e9c3ab8d571d2e29b42818e1b079d0d1e3b3881f1fd6375475141eb81e22d0407486130d32288c34b920f09d225fc30a84bb1182081c0f58009097a131424a84990936085c58c8b39068e008c4638b071fd61f6c6ea875b168a1e3c70793f683d703a430986990d2e0e1c90784e9136625fc264897509060ebc1ab8e1503d616ca1d7c0e9070e184c34c86970c2a0fb41a388a10c5a07b41d784ce873b0e1c0748db501ba0d7419885b307e6120a09ec0e901e22d041c380690c26185425e86991412288c1ce813d113a07b488d835707e61324274897512fe0ebe10b83a199ca2554950413d8d3203c45a08387144622840f58347066616cc2cb88c680d3288c0788b4101d20e7459c8387113e17bc2f88ed306b204f459f8069098e0e8448687a315b90e8610384bb1c5e1d6a09ec0e901e22d041c3889f06b2081c1b283f31da617c42f7889b14460e7459c91b300d2243426484e90976182456e85b7118a079c3ed875b0f222cec3b587690a3604f4095406981e22d041c380e91182288c30a8619113e27f42f785f106ca1a5c34c911b06b2230c1f98575121a2b7403481050d2e1a6451184c913322b74460857500862bcc7f583af168a09cc433881f09824fda034c0e901e22d041c38359040e288c1ce8b390a2e0454034439d899618546be86991269099631f826486771c8420e88310741008e1c5830700460f241f7839d08ae4b7c22e88c307ba13246b78e4b12ea272440e85a50ba20cec926819d03423a8c3478d8115e62ca43668bc0873b0e2c18383ef0792008c345839d22323e4c6b784830992172c46189751392117c0e3819f039e137c4738ea30d1e0fc42d085cd22162c6459486cd0c7e1c221f8c3f10a79137e4e486f90b460fc616c82870ba10fbe1f89098873b0e2c1e4830700460e740cf83ed08bd0f263f18cfe8047008c013825a873b0b74208868f073a14f48908482873b23042d88821104a16bc9fb8ea322163fac75b86cd16510cee18381cf06760b6c143439b89921a0219dc85f0b4a231c29e83ef09050ca60e7845e850f0e3c7f742658a061e546ab894b2466043c31c42359096039a112c31f1de107f699990bb1d52384a0edc39f03b5068e26d92328317460c6104173913618443098499098e0e5c38e8b5282bb0c848ec41519c2e48ec5f4414392561e8c19084df254905068958482826b27c448e40d1935a289429e40c399ea490205fc4d9238102061828bae80ff480c598402f83ae041c0a04017802617743659072802300bc46080bf00fe004407885ed002e030c56340178022005c4928e7100fe03c4347802f1b9a3464922802b07aa08d49684017802e003c068808106520892040c0f10d1e034403f80bf005e1ccc0408dd11252300c5638d2319ed020646080810e65045e2f68fda81a300bc03f8053017e005c00788c10dfe034407895050bda030e0748fda80ff02fc01788c1002e003c3278cbd124a31940a1807f0dfe180c078829d0d1e35c449e407f997a2494632864f214a02fc00b800f00fe089205fc017017e1e3408b879f002203c40078135179e054432790a513ba030a0a8cac31ae22b2209ad1db01e1045e05f87a70f3e0044078802f1182062c5f881430b22277476f833925fd02fe00880f1005e02fc0c58c1f0f6a005c32093ed001e07cc015833918de0a1a05fc7b51fce02fa061cb051ae22c2a05fc01101e21a3c4ee8abf1a462c12008c329002200aa017c0170c9600bc3288ea1079100be0178017017e00ac0078b8303e502fe5fa802f065203c4347921d00ff0ca4078868f00fd02de4fb84ce80e34244073406d80e201b44814071909a213c9bb816b00263a5c9cd92331f3a44c431e406d82d6447c28592330a9618f2016c0b702e2054200fc117003e00b400b800f0056246c1328ea503e500b60618117003e00b401583d7065e112c94e93ef0056005c007826500da07f46fe406d802e) (ReplayFast.packedGroup 6 0x6b438a8dfb151209c67d987b6830b061459e426986420a5a0c2c735125621740a1881d0896288c5fc88330e464ad45a18b4503b2239c356804315e610b4064870d0d1623241ea83f507e60fdc2468eb10ae221ec18f866b0ea9050e14f8185167e09a45a182710536050c59e87f10e46010c5798eb1194e1f4453680a5079a0d045be8758854717943d0888e85372cf41348b43053e061459f8b390536010c579827104f624ac1518ca705660a4c14685dd0bc6118a159cca71d622ce4078888f112a0bdc1908add0f72084c129872904521f4405283cd068212bc3c442a3853e061459f829b163209c449587db1a6e077c246832115ba084c6d6429b84e2061459f8269168609ec495829f0bca3a7456e821300862bcc59e8eb105360a8c24682f704a60acc3ed87411fba231418ac89d0c590ace1148eb1194e0ce49da80a50fa21cbc9cb83788547061459f8e9d0bca24ac14f81df03b234dc0098895202e4124240807b0492156c79a88a506e10a6e49583191e521e34a28427184d22d0c0c28b3f04e2178c99c867084e30f5413887db04d2231c5a1427187aa061459f8269168609ec495829f111e2254190847b06322b7482e8b4511921a2c38688c70d5a140459482711d3e2ce2138c8eb14461e843c58b1916761fdc748912d192e13ac44d85f70352111c3b5426984d218ac59c4269853e061459f818b125609c414d82690de2221c246429b84e2061459f892b08dd09c60c28b3f125603c45a083d507fa307457985e3101222541908c1915b9062e495818b183a1a9c2f188090e1a11ec44a418b9256062c1348c91110e3b12134c5e31256466ca21888d1115062e495818b11c2403c6484185967a06141d58b42830b1ccc5a28515241e2cf4138829f05aa2bcc7a0829b0fb61f7459c87230fa21f4c14982b3027a23241ea80a5079a0d04254856516fa004c3ac81d9030a09b41348486814b0a4c14682a30026156c86780a4827b288c3f1848313aa260c4ae84c904f61a2c4618315011227c435686bd0bd6016409e8ac506aa378466483310b6603f47ec8b18862b112c92c858885670a4c14681990026156c86780a528d50a6e46388c50236207c59d869707aa03c45a0885d1446120c19c84c107962b7414d9257158a121402c90b10dc9046e51188e711d2046c4af84c90df22192138cb3d04e22d0c15982d515e6119414f8315118e0f5421c872908d2390c03d44698b263c7a21cc5cb04e22d0c159829f05aa2bcc232831510da0bdc46383d50872176458c9257158a01a60348058887310e400982931dd111965a285cb1676429c40f8b3910ca1f6c59e87230fa21f4c2da8587051a4bec99c846380f6004c21cc15927690c56394885d0fb61f743e88b390b6a161c7fc88f50bcd0ace1388b43122e23546ec8af284e3248c2e5885d053e09c42218b4518460ff419c8a610b1e0acc2468b3d03be3b8403d427188c60a7c1c980910bbe014c21c8393012201e418a823b14c247ac1384091924630746f8848903be024221cc92300f2164c2c3858f07fa10e2231c92310ba0a7c1ca81e11eba122c6f8936307fa100c2c98587168a2bcc0f9831508734dac59e429f88c62d0c14f8439167e177423886708873118c21c429f88c60a7c59f843996860b543cc429f88c62d0c21c94510fb60a7a231c463086a2d1423284688deb2e3c59e44659246104460e84650d4e30b4386446388c643b22c7c6a70b262382238c42b1f1111a649181ae88c7248c2eb8c1d035d10e623882e508c611a437a842f08722bcc00985dd167e163c16a8b428b1f163c46d46f5968a11a43cd8b3f0f4a0b9420886f48f370b943cd47a588d2172c23182e508e20acc3cdc5dd111a221c009919b085a19c45a142b396720bdc59f886d10d61f6c3ee881f167a2d0c59d88e10e521f4c1598c2088d3118c2388469167e1e6c59c81af16861f7414fc429053d163e2c788d88f371e6c3158b428f3711a459f879b085e1e7e16a8af28f3711a459f82e508222d1437acc6716761c8437a8c6726c22cea37acf1b167911a6172841108d21a0635692f311d62d12237c18b22ae2382234c46f08d211c4387870d0dea1a045a1479988522bca3c9cd3716791e360ef8d368a9735642a5800c8e67375459e46e789c21dac59d46e19e461c7a15dc1d5057510de3a0834d869a231a13dc0f116820e1c5628381160e0dec13d918d0ce10d3e2808d0084f70dec0788b4107022c1c1c28add070e2b1459486e1167e288c02194e7241e46cc1a78af3099210a47898b3b0dce231c21b87dd168a2ce46d9881f04f6049499592b08dff0b643b646e783c20f54461848b24ae245c17b91bd16890d3e1a78d5c8dc31924340c4290ce3010c579466f864234c205bcb45122602da335cd1904422c1c190892b1e523bc477f80128c970ce456e848501c60e6498d8f1316522cec40f84090ed2558c325465187960f4c200816c8c9f24242ab8dd9019e23fc42792f28337112c1d480431686066c9b48b450aae2cf2325c1e71405066e1eb80f116820e0422c832f06ae05dc91e8d2f0762066ca42464580c2073a2fac86b10ce0abc2bf84c8894317d44bc43c9a3ce2f340b5413d8d32081c1e48485158a016430a8e15167e12ec236813d1672231c58c87db0f421d6a1e4c1150d321a5c51188c70c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c3d48d5f090a193497e433b8e421d545c98221047e00ca15ec8df0fb625bc0d7c069023624245a29369160e106c20c8101165207ac20889fd14462ce471e860308ca16248f9844d099247e4436411b81e22d040348b07070201a458382bd168606bc19d8c2107fe046a19dc411019a0cec47f8b44867706bc19d82bd168601a45838101165210444fe8a230832106c9b4933126662ce42b88e3d08ca10e6912846f087211146ae8bb50dda21c2237d53d01d61cf4477446580d22c1c0808b291c7a27f4511860322ba14f42bc820d0426192c1ce41af857a06bc5a1433b857a2d0c0348b070202104406683d5089a0cec61084651202236440e8ee488cb10440348b4526d20ce41a3cee116790cee1ea82bd11b62d0a15ec069160e0fb4464810100d22c1c0a988c682032cfc15e810116890af615e8b3c8347068c68042bd80d22cfc2328b3906762cec1a3827b160e288c3718d19170e1a5c49b8b8705560fb42898d91033e3ecc15e433b8fe21c8c418878b1dc650a419d85e320a111a67ad8fe288cb01a4583834707da09ec5118d19118e1a6434b87e9090648947af84638dca22841998889088f055430a4347868e2d0a222c60f23621f9a21cc6110e8608543f3439d9aba46c430a8581098a120c2db83331fe90d1e1ce8b3e853f207c8f784eb19621db438e8a0283c714f4940877c82872ca451189fd0dc606d2066c143168a01a458380f11682033413d829f1652288c0f142098a724512066cb4300d22c1c0a18b45019a1ab47dc834682870334080c91311662cf2066c0cd168a4bcc0348b07167e0824080814312122d0c0218af306722cf41fb840397122ce21fbc2930e46326a0a1cb4524e62cf2066c0cd16761ab46d98b3e819b0fdc5a18b3f053e2ca410481010d5a100c45188a7019a442c6c084e101ea363c3bf40cd914e228c0348b070412050c078829f165204043568add060e3ee45798b3d1e82200437586f32216360427080f50f1208a46c3825306e6011410383a7042604ec59c930d0199100e0348b070d5a3ee4579940916790fde0348b07167e0a7c59486ad144623ac8f78dbb22421eaa159c8910dde224a14fc6cd168a01a4365850104121ab4475936905660a7c19c860507c70f8c1e942b38d9a2d1415980f1168601a45838b870fb6082428086ad11d64da419c86cb02024f641bc8373074e0ba412086430c0a48cc31c8f110faa2cf2159c2b3073b01a4583819b068f4a1457942b380d22c1c3668b450d5a0acc59f86cd168a140410486ad06720d1c1bc829f0ca10d1e1238db316750a7e1498b3c8413082422286ad00d22c1c5a2829f05673ee4579429f88760826208868083d701a4583814381e20e045a041019faa04045a2411b83362bca034c733168a050c7ea806882034bcc4258b3c816f17dc450406980d248a45a24069816e2cfc0a1829f1686046c3ee87e316722cf4159834700d20404104933903d602dc59f8143103a319c47388c9016e06b40f08143103a288c1ca918d04c21d2c594812505b24cac3b6420982020a7c5a1811b00d207840a180b7167e2cf415983470fca01dc46483d504120e549da82611d7e05b49b74209816e2cfc4648143068e190c5da864103d72cec4228185872a0ce433e413da84a19b2080c185053e2d0c08d806903c2050c05b8b3f167a2074159834707521f9434c88e911ce06b40f581012672121c17b8b970279040603b810083d70a7c5a1811b072a01a2080c0b7167e1f8c3f28a230d32120c461814304f62cf440e82b3068e23a447381ad073a0d5c305827b06ae038c06d835503c2050c51188a103d608242d9824b09261c6c1528b3b02da4e8ca518100873b050c05b8b3f0fca1f7459c8b3d0e460acc1d488e3065a04f42dd85870cfa5642034c0f1168202dc59f87dd0fc61f945118ac5090a016403485150bde0d9403388c3136e133c30c4347882211c4633884516750ace3cf8b3e853f06140788b4112460a7c0f08ac5056623841ea83fd29aa2bca159c923030a308420188d8853f248c0c280b7053e3824611429f9246050c40e829f1842100c18d8aa909190a7e49180b7167e050c40e870d0b960e4c43588e905ee4b120c2c7db02362d0c0c281df0de906163ed811b1686248c05b8b3f028620741a386a90de9046e05b8b3f02862074462920f118e0fd408d40b7828602dc439829b16860614345829f201e1e4a14fc1430d5a0a7c5a2884125e50a7e6df8142853721cc43a892b1012324460e86a903be1234386829785e6070c2e38012830b365405bc0b70d16061458c81b3052e061458c85e502862074a67864d207e1ab44738b44852f03c45a08add070a17945628051090a347430c889f13fa12ec6da863f0a9e084c3d08b38816f0a6c59d8185163217944959357052e2d0c0d98add00862bcc05b8ac5090a0a7a05bc185163217944958143103a18fca0780b6853f03c45a08385028620745118b2913fa2f646ae8a0d0d2e1a6407b890d07390a6e0c28b190bca24ac0a1881d107239445a281d9186e1c3214bc185163206cc56e85e512560a5c470935707aa0ff4562915f15e50a5e0c28b1903662b742f2892b0d163084201831f11321e8459c821301e22d041c28db91a3a315c5624185830a2ce40a1881d156a2d144738297167620c459e429791d2) (ReplayFast.packedGroup 6 0xf2a011c339018a10fc034816d05da008c1e683d517821ab45b086cd01ea031402c88c91e9e3e62011c069018a051419c843f02da0bb46ec8bc10d5a2d8402c88e301561b3448b92ab1ffe01c433181050b3e008c2ba416d896e0a6403a816c80d310fc19c80c500d20a3c2c34069a7f201a22c3d2f324522d84131c0c504c501a61e5806907a507ee08381fa8a330d042ea40a58fa602943e844f787ee2792254c9131351122602787af018a179432692f30e1e1c1c2a7818f0b2a1aaa205c839081501c60088b5e80db01c403644879e962b8a00fc0c500b10046008801e890b494402c424184821402207c1f927650b8614683cb079e22941a08467173612bc1704195832a103a19fc731067d12063988227067d11ee012802706b900ae0158afc801f003c5b644658fae1f4c2e08604889f0e046c2417d84264754607835502fa02c2222c731156102de3748333016d10e63e98295261d04ce07480fc81ff0fac5db931901fd036608580d924663a5c9df8d5881b3042c19c8faf0c7a14249df8f9b06f23a5c09980d902c640ea213c71709ed0f7644d91d0857b13fc009427b855e3fd424188190e2a083437288a083d70ccc2db41c98e5208fc78590ed1c5201bc077811127464eea0cdc7690eda1c6c27841539a6a24d20a1c53713b5046e16c891c820302d42df40f1a4660a5492e40cd832e3992034c187003101660788b4100d22c1c066811b03362bcc0a9805906722f0421f88f726ee34aa02cc15301e22d040348b070202066c579811b10ba033419c843f0c9e2d0c1f6814303462b14242836500b1054e0788b4100d22c1c080838103362bcc08d80cd168a07ac0a98b3b103e0af413d83dd038e2b14242955682a707240f5815301e22d040348b070702046c0668a2314b22e14281810b0bd248cc5628d1d22fa355c2c084450f1e2ce215ec1c9023607ac31f8b4502a601a4583810103362bcc0668a23103e09ec56282bd0ece138431a85e91a3a45f434585810e121f9c2e58fe8857b033408d8069160e04040cd8af303d62d1440f83dd113a0af463343dd8c7e0ce42cc863b0c6e1384919876d07762ec213dc63f0672340408592330b3218ec1dd84e1196e0de20e4c11b03d618fc0788b4100d22c1c080819b15e60ce45a283810c3603347fa889d1be609ec0e481cd12622b14208810b06f2296431d82290dcd09ee08080f1168201a45838381168a3fd46f9889d07d607ac08d861b019a116422f841b060e2b7423f8b3b04e236ca0f5c153020201a458380f11682288c58c806103d5054e0788b4100d22c1c08083811a32054c5c34061870201841f58ff501d60d7444f83310666185430984cb097a05ec2d9845f12fa0c1c10b41eb968603c45a08b1900d22c1c080819b15e60ce408d8b450702288c1a38b3904f60f741b8837901ea042c56283a7090a048468381cb1676100c15e81ea8807207c44e8331066637cc47d876687bb2d0c51180f1168201a4583810116320d1c59c827b02362d140cd8af3082210f421d8f6d167a1c8c6338f0b16750d1e1c08e3d035d0af60788b4100d22c1c1c0811b01ea042c5628485089e183213dc0f100d22c1c080819b15e60ce408d885d167a1fe463780b9268248ca0f5cb43163203c45a08069160e04040cd8af30672046c1c0885d144648f459e81af16721fe46379233052a233c92e9341077619441bc41af899624d48be86150c22038c2be87e6828703c45a0810100d22c1c56e8023167a0f74579811b019a288c59d8143168a2f049c78f9d1b1a10fc5d487c31d621f2c50e41438102207c8d986e311d2239c6f9880f1f2504f6926845c823f1d0468a923b03a5046e0a18b43023603c45a08b2913fa01a4583810114460e040cd8af323ee047c0d78b39027a273c353880d1212237c5a283d523fe116422b88110d76067431241af823e01a458380f116820e0408d8101165247dc0a189fd144638f43f3911707c9047e0348b0701e22d041c0811b02022ca48fb89fd144601942b891f9027a2ce481987df099a445c56e8865023e45f48d686150e7e207459d80e30e26320c2be879d163104f60348b0703362bcc0a18b4326660ce459e90bb0ff21c8c3548c21027a0a34a0c85650c09050e0d78101023609ec0348b0716524b7c5a28e0b1be6050a0d7cb3d0202046c13d8069160e2ca496f91f713fa0334511804315e62f049c781990c1201641cd93c0823704040348b07035e2d0c201873501e22ca40348b070202046c0f5833b10ba06bc4968b4313fa033402182bd15e6022417f82dd05b221ac4338bc123f22cf40a988431ad62cec5ec876d0a32133c76185d0867706a40d68d80857b0af40d78b430202046c42e80f100d224b402188e3160e2ca40f589fd02a6180c28d42bd835e2d0c0348d19160d06be034811b082224245a29369067206bc1a38c20835f01a408d8909168a4da4583841b083223040808b2903d627f451182bd07aa23441ff9333080215c419d8b39035e38f421c433b8ae223040808b2913fa109c3908d971c320cec3c88285097647bc308953d0b12268c34d44278e6a15c40788069160e040442e80cd1676207c5ec846504960c1c89f8f9308be172c0e3870908f6145c3dd8427167911ee0348b0714462c643268ac51a664c64414446582022b7414f8b1909aa)) (q (ReplayFast.packedGroup 6 0x17142f586bb157e19340178627161a03d41668b7b0e26077479a41e3870e2afc00a859f03862c2c7a6802f10ba12cc58a82d311363ecc2fd81e3068b1aec1b68e9085a7347c4ac922d03564acc0f142cd8ed617ec5018005107d00be270839109ba0e945824015870e2afc0e18b0b1e9a0054581802f09c213ac1c88b04805f0e1c55f8f4d005e02ee58282eb161900be1bd8f4d0b3e0e1c0e18b0b002a2c0c05d82c9161e2c340178d1f12b21ab40d59185053e2c5205dcb0f157e04fc5828b0d005e347c4ac82cd002602ec35c8bf717cd02ee0d58abf05a6250c0248525017632c43b6871d0452280c9e582d911d22c52166c0f50356167416989430092149429184bb017632c4645876d0e3a2c241148a0306ee0b3416c886711d21f6c58a88491afe41a205dc1ab0d5a207440f882310be2c54212883f1782110c05d8de485a703d44ae853d01fa208c19980bb0eda08a416982d906ee0ee44748aed087e2c52017c89b0be61d9c00f881f162900561c38abf1e9a070c1bd8345002a00bc582813f8a02068a017c64d009e00bc00983e1097613e4938813f0c2913e630d889b0af90f8630d85d91616151c2a785c509f23cb43d48b090e2a0f842bec89f07e10f865858b090e2a0f8458a8bc11ece2bb21f0cb0b16123234587434583862c2c7a68387157e13841c88b0509da19340278b0f0bd60d1438a875f0e3a2c243d483e10a9a12ec2e586110c2a21947f48585072d0d165878387157e3d341a284e107220fc21a2c1c316163d341c38abf09c20e4458285eb09da19341bd804f005e145c50b8333065e0cc41a1834500162bb43098615136e12ec2c084cf0a8e316c2ef85d90c5e2c349998013052618121f8d26b1609017e02f857c861f00a41f8427384e60c3a060c89f018109862148260814b1114052464f887e193a355c0752831195632a86aa8033195400c46878caa350a2b5c6550ad5016634380588d071a0c02c416982d201620afc15f00b1158e2b180588d4b1a9402c46758cea01620b0c16100b1059e0b380588cef19dc02c455d8aba0162351c6a300b11b6636c80588d931b2402c46c58d8a0162361c6c300b11a8635080588d3f1a7c02c469d8d3a01622b3c56700b11b5636a80588ab3156402c45698ad201622b0c56100b1025e04b80588bfb17f402c457d8b0215f22d4c68f0b51165e23d85968cf711ec33d41a580120692379c7210f0917d601385f48de3007450044c3a486130a130c39504c1018601488ee80bb017403040358f2a00d225fc393097d17fe1c08e3c8a8b1e8c988438f871e338a1cbc025072d0bd607782f4874717fc1d1430d861a151207ccc2701f10c9648b83248ddf207caaf46ed8e5231f2375c02712191b9e4918e788d9700a44444689805220a2342c4312595061687681848c9f4a1432743238f3a0c8a340c72b27750b8e39482e284fb009c13e46058672181233fc78f1a15060e39381828083248c020467d907637b2338c7291e1519b63c78bbc8cd71e445e346678f5e4682328c72722950c4603c83108c0f1ca43bb429787320a5a221c909088514a63968bfa894735cc0b64485a55a00aa1decf0d001d0b969ac807084f3129c29441038206165211dc4d107c100567a68387157e2c3417581c31ae60dec11d833915da005458a8557120a18ba11dcf4d070e2afc58682eb160a08ec02781c306f64de4786837108220b9413c860709090056582823b161e150493887671b6603d438a86b106ee2c2400a80588723136c9198d4e83870e1c55f8f4d06f60e440e18b028723013c326802f0945070e1bd8f4d070e2afc3288f0d052e2c1411f8391020e4bac0e19365087a03bc2089251161a0ef402c439186f63d343288f0d07222c32329ce5108f90e461bd8387157e0a5c28b8651047e194c57683391e264a5c9b28391257e3a2c84f850717ba3b6a329cb05047e0ea40218b1305ce3a641bb80ef01ea4e8c8e7906700b2138434f91fd1c55194611f8d7f15da010c58685571625128e11f804f09450a5e08584db24660a5a13bc04f0f3a09da325c67f00b119063428058896722ec58644a3867a1e749b282772a06411a14bc23f26ca0ddc45280ef0a124eec14b863c880f1a2402c43758f5e4684027802f0bca3bec48f80130b8a170c4478fa31d7a1c1c3f98cfc84ef08fc19e84a304ee492c74c42eb8216136c9198d011a9e140411d840706ea0bac17988a501de12bc3ec44898f5e4684489848888fb1e5c11f847d1ee6320c25988a51d9118be4fc857486eb042c1cc83748c5b1c94393810e802b005499d40118022216a041c011010518ae0088e448c4b004466f460f80224cf2305c0112859181e0088aac8bef0044ad645e780224c022eac0112921171e00894568b830044a3f45bb8022525a2dac0111bad167e0088fa080ab004402a43a780220e9a2cac01115cd164e0088a368b1f0044588458780222d922bac01116d512de0088b22881f004459943e38022194a174c011159d098e00887ba82db00445ab410580222d3206bc0110f7903063308667034e030205fc0bf0efd031601180c5015618ba034d4371a722d82011c43f0672008c1bc80691d722ea45e282e91dba103c08282490e4222a43ac84ab01ad04160118b612432098a034c3d516c203143034023887e0ce4062802307c6) (ReplayFast.packedGroup 6 0x1a5247bc69f11bd2346359819d1b010c5e390879126c2341c17983168de317b435a86230d223a120c1c18300e10efe9488d07048a084474b42058d861a7c2fe864a830708145ae8a2f16c62c3458f83bf1692060c2f68c63135a37cc459805d26a214dc2bc88112a3e25e41f4845f039e45f430683c5897a07aa1dfcb5d163e2c345b18a2f118201742ff834718c626b49a8899a83071b0c34f85fd03061a0c1df8161267d0f0e2e88f928307273c34f85fd0d4a237c3258683266610041e183c52936059c2ac855d1b26004c3c287270306098ca5846c78d6e00bc7c98df311b908461b8810b074d08160388b630422273c363869f040a2c345978c492926352c5ae953f293e37cc8f786ad08221a9446f93330ae22c7c5a9805d08061bc414f46c7932622cc36384e7165e17b490186b124a2326458f895b161a0b74896805d18c62b8c2bc81eb0de33e5ca8f46c7961e2c8459888a31c16318c6db92030d6210644ad81ff225a15e457281eb1f2e23da102c75d04222d745868b1f165e22cc02e8e0b1be647bc2c48579130e1b1c4788097003a07948e586f1048a08141198ae3257a0c1c40e85f504a51a9661e88d102c21a92480c58901c616fa478c6c7012e0ce434f89cf187a23440b083cd07761b146ce86408423230403888b316c62d2447889930bda0d2c44e8b2f04221ac46db8b0d03fe113c47bcff509910d2e4508b1f17d60d2c81a48f1916623c444e8c05161a2c7c5ae805d068d23c68df8b0d163e2fac2658027055e2cbca7f85eb0b0a23be23787e68f0b025c3c246c1840e384a2bfcaf72a5652147dc81450afd07ae19881ea8813104c88a400b83da102400585bf060e27b40958867005e1fba0a1c1430d811d3e1f580b089bf138426f449da22e02da003c007093a1d3a476c16107990f2631a86370a120f244e9455f8e5e157c3e848419082059c95a4277873209da46ccc8f02d923566fe88ab053e2bc2467d48716c50b9e08382e6919b2c1420b8af0917f10f40e248b9914622d69288c67165922ce1c08014915f03dc13a48ab96d2105c57d41cd88ae11640e581cc89cf4d445938b3709ce1abc76648a396d2494459848999b3a278a44acfb916192236597950f24a11ec62b187b086df0dbc5a84889962a0e2c575487b8e2a2084609487195d629b46d08f9290b706b4626485387aa4ccc22b84590ae207360e68810909f3a243ac484b99ea1852162c8d711b60b14325868317a6423a424c5670c9521060b086751e6e05a241ec92b0d3a4fd436c84708ceb15a439787d0880b1cb470841d583aa1012233c28d08ce11c433a94ba90771c846fb48398526212c3e940e781ce08d46de45c98c861722419c21b04720cfa3d6c6430a0248cc3d6894c90531c8c0f0880d08e220541fc88cc902b07843a5880f0ac24ce42b9807a901f548c8378013012e1b24325480d8ace1aac83787b89003022435e47ffa6721462096c82702591e9639488450f491fde356864a8fcb1f943e8423b83c2193411d47f58fa2044c3f2c56100f5172628085c88fab248c34f88e08f971a3c36c41db8642324449081da8e8b22ec038434d869a1d121a8c3511b5915ce0b090d5032e025c07680598ad2016211dc04f1de63c3c2b9951709fa08ea202c1090c8e3c3a0edc40503b51ef63908ccc8f7701ec0b086828f731d2c04b87b58ace1ec6362864a8f5b190c4a547a78ac2192a3d2c5670fa11e7e0b080588f370e1408142d596ba0b5457c4651881e0e1c56143d386720f4c0b3816900261944ad545d78e4241ec3c894730ea50eb634f83cf00b222a446f86c920990816390824524c200740778d9d1c321a1c34f864111be0f1499982050bae0eb23ccc6910c210f3e34f83ce8afb18fc2be45af9d2e16ba3c9c68b24021a7a31cd5890f25090631c83790c76090491947939c3e0dca2bec7a90afa48cc31c862d1d5a043a3c2c1690d050a3e4539233051e5574863810b0f091e3603c80750ca912c631d84b10a1d1e160c183a68eef1c843c589a68e971a74350807a8e7b15342e28b988e6708fc0374269925609a2398c69d0d42426c4958eff113211c444546f5a93652c2315c92b02ce1b240ec86830bfa18aa36cc5dd0d8a1c3236ac1670d921a961e688a70d051a8e794801282c7058c0e245a58bca37e22c5c7a312560c840ec8c931de112be25790f08aff1ab4341454f880e1a0c2c58d0484d70d04009828904d6153a2a2ca650db2269a1e7c0970c950c5e11f8e5e847b1e44390883d047a0c5c3c3889304f21d4a176c7a31132456c44882f305da0f3c1e58161114a34342a2457d8e4e39da2bdc3d507da237c2ba44f98d4a13e22a7c16907a514962fe8d9289f31a8c03d44b381d20dfc7fa8db5013e120c39e86e50c2912264909470890b1b6436a801288fb236446b86a3183910963ca837687c30e0c17443c98e5a53d21d2c37b0b3e11f42ca435f92120d7a1c8d10b16690dde2818d570ee50dd669d801e8613241c18483c886c748cc07883631d610db634785ed1acd0b4e3a987590f5229b2166c387090a010c56841e398ea16920e1c72d048a3e1a05dc5a323f215ec3db402f90ce15fc43540159e9a0e1c55f80bb1e9a070c5858387157e0054017859f06f6186c0f18b030f5e013c32685e517320dd42448b152216167455f84dd0b7a))) (q (q (ReplayFast.packedGroup 6 0x48cc397855128122c72397cf41246650245a34551931e25b420c841b0a7a105c20884cb06723b8412e85ed132606861e790352a7a00b405886691ea634520afc419082e106c208815f03422bd45788a1307122bba0d0c1a10aa2286c58d8b170bd6480c34f816f163a1c545fe8bd90ddf15e40f5926a8aa3068446083391dc230842a88b2b23de480c04589eb02de2d1c7e8829f09d622746b78e05034f3e5c3f7416f908e21140d3816e8aa3132c45788e70d5a073465283890f6e21ec5964389899617ac43141a19e82154458b920306720b94770872f03421ee40b486c90711154619c8ee111622cac8f792030a7a0b940d085510d5a1bba458c4cb115e30dc0d048af8bda264c1e788e72a7a1ad429e88110162219a431d1ef2a7a14f4429c0b110d1069e364801282bf207440f882511ca04b429e896d131e15440d38af515e2284c577944102bd15463898729194a2d1c5968b1d099634542f5953d0161069e20882e5034e2c6c58b8439879e22c44578d80834f17b419c8f4118c610e43e88551213e19a40d3802d206910e65c78bad079a0514049938b0cd1057e26590352a7a421c058843881bf03340c180df11d21c8c3fc881d103e1f443e9949b215e081c15a81f902be4c3c80d87e5907608820afc7f90e4620743e987d1293642bc15a8c2121760f540fc881f1f3e23ac356815f24a22cb441d8ada82bf1c8c3fc86750772025c0af868281bf037c47447c190d220443f0860583a621aa0e6c69f0e5205bc8e681a082df211c422801302ce19042b087c12669037e066818302de037c10081cd135a2434361869f0bfa2bd4213c683028a5212100c38b071a109c56f41cd819a04b40c1816f01be2c6c40f8b47144e186c4138825103a069c284850b04022bd44988c63122a26440e6842785d62b1a100ca2711d61ab406c8ac710a618141498295002610f428c40df8c36207c10089ad0d8617f41028569249a340407784271166117483f80de884f2eec58e40df904a207c09e89bb1372037a09ec86310c24b9c2138d1481bf250c09e84cb10c6218418385271a2a46d402480df0d2908064138825025a207c40e87e5070214f430d820114362bbc2f0c93102ef17b41e789150bc2116434881770c251f961c08539139a14f430d820114362c7439482e50bda23ac35680d915820f3c0e6862103023a12310c0b104fd0f3e2f68fd284ff1744408886c8403132c49885ed1326318ca9e84c9016248ec6d6416f83060334412881f103a05bc5138b1b168e2cac394925105ca1a7c7058af5025a3ee435681a709c2427c93883cf0c961f649ae80f50c4208049ff41a7968e430c833823f01ad05be0c180cd103e207413f816f1c162bc47dc81a7290905be4d6816f05ca1ca458e427f904e209440f881d118204b449283810fca263429e8c490bd649448fb80b1068e2bbc38885e100ca133413f861512061cfa492c3810a7a24943f2c7e5162d2496624925123ee0b9405887130e52345458e416f935a382c4608a1f165a1ca48e683b902de0d1a3f2c4cb0a7a287c49885ed18c654f449944398d2a34521dccb8f0fc90b968e6833903421b243628013052610ec64d425d8d86068634f89250ac215a4999807b0f0a058486a40cd8306097457d80cd0ff21c8c6fe881d0fa2526c0a8ccbf215d03361c088c10306097457d88ab164231846fe88eb1696033430d82db02a20684094c12908b10b6e6fe82d785a220b2066cb2118c237f45a584cb11d623045989449114647dc6b586bb206a1a7c17280db113a1c5410482d105ae117422b83b9038e0f540a280cc84bb060c16d84110836106419c83811dc2097421c87f90e46246c9018b31109f38641df828f81e248cc1478859088910e619c8b211696132c21c884f1253239c63885ad25cd213e30d8539139a213c476c7b711cd213e5a584cb067217b463185d325ce1384340810b0c860902340d17d159910e64608b31289248b46b592032a7a14dc4e8869b0ae24ccc476807a84bb104419c8ee11842230440e88e51e8210e43fc872307ee42ec3e883d52666526c4278eeb050a156c85780e904ba004c9758acc887320745908b4b09965234045820913d61c548d68d9b17d61f6c1578b310fda318c36186750f090b6e0c182db0ff21c8c48d88e91146207421c42db870223a45908b4b291a207446089290c3624340a8881d059220ac16882db0a022d5422b80d907aa2b341438ae5047e19c434080130c0a10f414a851892532c845a584cb11822cc445191f71ad61a7c172871511d62d5435689250ad2427c6ac8784924b2f741e7491b8e461fe4406869f11ee203c2b09332921b26b4483c6c30d3e17f410286830ac205849998e6482a3132c045820913d646b40a887ed18c624c2172cb4b164228cc5f5920d147248ec40d4183830601c45b18b0d163e2d7457c950f11d623a46f9949f18c20b944ad8ae307160c1c7cf845d02f20f64926951f0a6e131c05d89791fca073a310d1f70c4238142f042e580e22c345178b490996241c1728ae307160c1c09e890c85cb2cbc5a484cb11d220745868a2f047e0a5c172890d249a1174431886125ce345427094c0921b31846f989310b1217b4631953d0bc1241e2658c611be617ac705953d0c2a022c2c4853d01622654482cdad1a2a422c481c89d21ee) (ReplayFast.packedGroup 6 0x54f434590bb07aa0ef422c845709ce234440840858e461fe458a84bb215e20ec103888915d60c1c12d851f10e1015e0598b69164e2c5451f8b510292015c58080df082a104c0428b5b06de21ec29e813c810b015c06f80b302922d445b48b27147e060c04280d5079e17b481a953d021a24cc07187511cf502165808b15082610540a48b5116d228fc7ff953d010a0f3c49984e70a79037e0598057160205245a88b69164e2c5406f8b5b06de1c545f581011916082c27281e7147e1fac09ec05d01610406430882c81bf02cc02b8b0102922d445b48b15147e060c06f80d5079e17b4a9e810d105a0f5c697893305fe1ecc1d840df960205245a88b69162a28fc7ff953d010a0f3c4168761019b139c408408596a22da40668b2680af02cc0a48b69162a060c02b813d0e520214208810101be17b419c855119363d048be829324660d3c5694101810a05245a88b27162a28fc7ff8b3717be54f419d80cd079e0ef42ff8d331266038c27385350ea220444bc8beb039e0d4c22f408582922d445938101010904f65a88b69164e28fc5ad836f0e2a322c10587e10fbe2fac272805d0906079c37283972069040651f80df079e17b481a953d126645f4071875115a62fac175916e81bf1b0c0e6408582922d445938b15147e3ffc59b8bdf2a7a03341e783bd0bfe34cc49980e30a6a1d444bc8beb06a6116446881ce80af05245a88b27103a523402b841105ba3d04042923301be2d6c38a835b09c20ce46a78ee115a61e0c45840df903a2c5451f875d0e5220bc17289ef079e0174499408585ba28fc7ff8b372a7a0cec45b853d016246b202bcb2716a2523440e8149162a021406f8b5b06de208c38a87db0fc21f7c430885f06b6111429384e12466353c569838d02f211740e5805681bf186ca46881d162a28fc3ae872905ca0f3c2f690352a7a0ef449980e313721d4409e8beb06a6115a042c14916a22c9c59b80df164e2d447ff81492a7a2cdca468b15147e1d7406683cf0202021417f83bd0bfe34cc1cd845c820320bc4f7893281bf2d6c1b784eb10be4b9a066ca3f11820d1a059c183019a285c58180df020202cc6768aed02be239c0d0867918c607e413182eb157e1bc419783df0c1907e62088d0703e50686576841f161e40846768b03160a0684a95826304960a7a0d0caed0f2207ca0afcaed103a15049b081f28167060c0668b0301be040420887230ff2246c059920304ea2c12059c91b0bda0ea40808411161e209c1008b05193202ca080c7230ff223a440e85410fa21f4ca4d90af056a07e43f240df961e285c4608b090996037c0af8aed2042107c08088e704ba0a9c1e785ed0d6a54f429e81a10c450a9e5828aed083e40843db80d510f654aa12ed021099617ac8f78d6b2406243ca9e853d13461a6c05890aa8203107c58790210996285c2a0882511ca04b429e8101160a03541e785ed0f3224ca080c5eb225a360481a87110201057e58480df08222c3c26583a906723b8415388e712521ab40d6815f123a2c1416c88b1190e17b4585917d0aa20972153c33907521044587881d0a8220944138729123a0b9464d833b0bda0a4c582917d0a02097606c8abe834302c443382a71b59057e9018dfb039a2c2a06fcb0f0996285c06f88e918c223ac2a0882702be0f3c2f686b72a7a14f4499415f81aa2c1206fc4cb161e285c2f591ef24a240d4a9e88e911d632642a08827025a1ab429e898d039a02c44828aec819b060c06680df0822106c20b841902be06842b88ced14262bbc32288e704ba1d7413182eb157a0e3433c8c630d6a162402e840301d220442fa83588cf317f410285691eed0976473873511822bdc68380d515aa318c35a8d6f0a6e15e40458979130e27ac12e82b10fdd191639187f9103a207c3e887d315ee526c6838a6d215d15c60d0818302be1c8c3fc80df082209d619c884e84031c8c40e8f41261d06860c1815f0ff2037c20c84170836033446081a119da2bc457791ef0a6e15e40458979130e27ac100920311ee0f5412e875d11aa092c131425d8e6a2bdc3c88ad507160c1c6b78f95005e117c3f780470c89080639187f9103a207c3e887d315ee526c84f8789215e0ad480f41a18832105c20d8411123602cc90188e7162e287c19c86b518c63b8429b8589184225e485d83d51166017440885f5247e117a059c91b0e461fe4208881d103e20940968f410fa247344c7949b184242bc3a990bb04424ccc3c885710abe2cb4059827482bf037c20c8417083603340c1815f0c3606841008af515de132c39788af01aa2bda100c411083610640af83391dc222c4473820113261ad458d85790a7214f445783cf11662734262862103d63fd2100c3391dc222c430d88c104ba154465286790e5e080402e840318c64d440688483102216241f485f506a922c661086c30bfa0814341856110c7058403d472f899621ec45788ec8cf32d1c265805d115e0d1a12ec3391dc23d0412e88b12466264c631872f11ce4d44201805d0d5a547468083e927dd154642388450c72004c33c83a7022234aa0d0c183019a037c0af8419082e106c40f882511ca04b429e896d131e154457a8a1315de2bdc26580d50bda068206ac6c30d3e17f4102868321be2eec2b480d48aa3060c06680df0822106c0af881d103e209409688e51e82)) (q (ReplayFast.packedGroup 6 0x32cc280847e83072c3457c950f1bfa2254a4f881d0d5a05e62818b8502df3564919415f8cba37f20a2cdfd04ee2af2022cb6300ae035c31f8045028a01c45868ca516ba2d245a98c8d09c20ce40a48acb1a9e042c9198599077609020a4c7df0fc2127c259889f1a39051602b80d7008a145c5ae81450496524c72d861b16922d4c3a0820b041a150c39f8c8d19de13142788231131626fa022c63f0a0604f40a28071161a3d345ae8b4915c61f843ef8307042646bc12d8229008a052440e8f930b96151c25d87431c461c640a8c717072d05265a4878729821e243a181b119ea01820a2cb5d00e23d345868b4915c650e42ff91d5042640cc262889d0e320e5c1ac413d8a0618fc294879d1296043c83540d7965e2d8c02b80d700e222cc5868b5d169231242f587e10fbe11bc6db8df31c16547a08cc4c503d5035e03880d716c50406262833303d61b2c2bc833b23ed035e5978b0d16ba145c06b8b4881bf03a486540d781be17ac43388651a960bfc8fc80d681bf312445980d98bfe17ac41388251ebe382c09685790a7a0e7407580e30985035e30188dc81271ab48864059938e188202bc0570b1e003c2c3809302da207c02c80b281a73efc06c405980ae060c2c7800f00b2024c069840f0b0e05b440f87230ff223a4208828f1c31034e2c3816d103e35c448d80b39bfa00aa049c18300b2015c2c380930166035ca4d80d308220ce41df40d78e461fe43eb86ab20de308494883c12175034e48d89cf0e461fe48578753107626d4536924f0fa61dd406986a70dee0e8c2b540d38ff220ec2c7859506fa0c1c2bd84568127060c02c87230ff2015c007858f0126104420b802b1236502419c86871dc2308485d933301ae526c26987d101a621141bc85d70eea313c70940d790760a12049c40f001e024c059cced0f2216ea049d2511235016602b8587001e12dc2c785930306041402c80b30822106c20b841900560ce477088b1012605b440f85ed1eaa0cc419988fb191502ce02b8587001e02cc633816c8167016402b860f0b1e060c059802b01be035c2dd40df8d3e17f4361842681b30bac17440d78bda0bac8be82e88167060c02c805701271ca419c80b3012615440398445014a140491983cd01b24ccc20080f30abe0f9a059c43b0c162114285854b0ce1016602b81050b0e003c25b858f0306103c02c8411082e00ac05988d881ab22845038bea81671ca40428093240620743e8909f016602fa049c72906722e3c5d68eb1079a0f2c0ac80930f860a4c00985070efe02ce2da8f1301ad016602b84b7081e04142c3800f11b2015c207800f24a2015c0c1800f0c1e103c05985bb00b2003c20780b30e52037c45380ef21be15a41d6405981aa003c20780b30d3e2e3c0c380df114e016407740d5801e103c059858f01aa23da06fc40f1a660ba411f839926ca0b9c1b840d58d3e2e3c01583d70bd634cc17481dd0c2a036c0cb81450ba9017e02f8932819b278404b40b3a4a20216394869f039a05bc36486c5239a0ee4009840102c20a4ca7d87d90ad20d0202bc1830166015c06680d5010a037c08c814919da04f4080826282931c8c3fc891b266617b48be8ad302921d4c17582628293190c391949b09a61f44a91959120de274c28085c50c75046659380df08222c5408c8ced160204f43c885ed18c62bac30a953d077e34bc07180ef09261baa08cc7f9123601cc2f6850122fa2b4c32183c9114e0efa06ac0cd0306015c39a80b316d22c5451f88c1010a037c06a8b5b02322c0409e85ed0c2a0ef40868d2f0ec23d9c0718fad247a002a09ec7230d3e17f410286c30d06526c0c393dc82332c5406f83d51f3e2bac48d81018bda45f41758ad281ab037c1ea8f9f15d603543c88cec81bf1fe485d8ec111ed03563fc891b00e617b4308868b21760f547cf8c9f15d62b4c8e587910f590216066818300ae1c8c3fc80b316d22c9c58a84bb215e1d4c103808504c6086c9198d2f1c322c02066c05701662da45938b15147e060c7ff8b3701aa2d6c6cd8ffd09d606ac70280cd17be1844a9e85210a4602d408c868b0b9a42ec40883d52112250c4b98049039e0e2c22f40cd819a10440598b37164e2da40c1805701aa2d6c7fe80f50e461fe425d90af0ea6098c1369524819b02cc59b8b69164e060c02b80d516b613ac7028ffd1b3606ac7ff87230ff22c5451f80cd0976526c5ef86112a7a148429187d1016a046434585cd103a42ec4088cb117b20f5438e845b0b6e1b72066c0b3166e2da4593818300ae03545ad84eb1c0a3ff46cd81ab0e461fe458a8a3f215e1d4c103826320a60ef4610805d1a5e42ec58083d51236033422b40d5966e3ffc5938b150eba035419d80df19da2c043c8841311122bac18381010c2254f434590bb07aa117c09e814909ce14f42c488b712e617d464081ce829333b43c88aeb160228fc4608fcb0fcd04f62e7858510d9040606f8b01162a12ec0a840df966e2c9c06a833b1ffe2c5451f891b18c6037c5ef86112a7a1a2c85d83d5077a34cc07184e71022117c0e7897312ea25dc4ae853d05ba03f42fa8fd903d60d5206fcb37164e0cec3ae87f9162a12ec857883b040e222457584e7060e094c12d82d90a3e22dc43540d5962a03546768b010f2243e457540d5966e3ffc5938b15147e246c63180850c22) (q (ReplayFast.packedGroup 6 0x321a08cc5ed0d5a26f44c3861b09ea0462094cca526a237cc4d68579137a16244c783a90c36145c40f84f50bda04a40ff80630d22198c33081710aa6131430b41298bda32944c386ad023307bc0e6869515c237840d1873b22fa2b22080c05903062282070c0450022015c394833901ae2074554855081af140c6ac90cd246614045c24085961e0e045a58b0f16d2015c00880851156318457d861b1f7223a4356881d02f22d5406b924d0251035e38a88e9105628cc46089310b1217b44e1871111420cdc2df84c5235a385c1e787ec810b00440228057120e02142ce86b511ce23ac64b9007103a10445aa877303420ce41d38638810b02140228011120e17b45a5861b00ae145c47386ad0d6e23a42088419067215e44c389bd01ae2d5438a8c8b041622847338d890395035e2818b850aa205ba042c011008a015c28b890d010a2d5441585890af214f44b989bd121a241c2f68b4b1466186c1e7810115ca069406b953d0d22131430980e10b6d035e5a58a3301ae132408a8a69039e0be2080c9070bda0bac06bcb4b0e2a28cc34081191141021602b8011103a2d2c3ae81a10412035c572401180220ef4042801116a22da459b8fff162a011402b8101028a180c12e8f9315d6093c5ad871517f909762d085a32215093e0078b69162a28fc13b821b82922b4a0a2c04500222d44042810116022da459b8b15147e015c28b821b033210548fb824f15d60c0c5ad87150289093e6b7830704c5086e51f85171fee1f043ef886882032c54080805682ab0f6c8fa845e80b314f4120806500b10406580810116b61c5459b8145821a49aa080c81d0e5211849c8408580220ef40088b5116d22cdc7ff8b15008a015c0a2808516b6051c59b92ef0e2a3ffc5fe8a3f0a2e040417f925307d6095a042cb69162a28fc02b8517010a05541e7821b0f8216743578603145a442c3ed80f50b4201cc7c9801315d610f478e421b833202c4181943282ab021434880eb1ab9051659b8fff1b8205145ad88230e2a003c59b8fff1b8217fc080cb371ffe28fc9359117020205545ef4145903a1d74394808508c22bac18380b1116e035e109902881630cec468845c80230044058858f0056035c6fe40df8e521e7411f833d1f0d035e05880110b0e207c40e804502da1ca402b84610b7502c600880570162035c50b8b0f16122c1457685eb1b6e1c4447490211932104429e80df16161c5464586e9066e0fc206fc943002a07cc28b824b04ee3c7402680df157d035e06b951511d1035e06b824f028a31246fe8e0b240637cc8f7821b15ed060e0e580630785035e06b81459bfa2bc206bc5171bfa382c47388e915f6284c35c84190a7a250c4e3885300c617447c9886b15aa01342289065028902c6008804500ae02c45959309168e1ca45a5882715ea5454584881d1c163ee40968b471612289c06b89151f3e118456f40d7968e059405d886d08c243d2058c81d0022011402b80b115da1504394846103e502c600880d726a6312470586bf0d621ae40c1881f09461ae4413853d11ca47dc05880d8830717ac57d8b550e2220ac38a85891142263c19b86e90b7e131425290ad2359035e40e8011008a015c39480d71662060c1c5846115b5060e5788417104e209450f881d03061784096418395e2105c92684610da5035e6248e0b01ae2094413853d116617ac0c180d881af382c3ae8afb11560b5c3b7401181ae103c008825c84c71f8412b425d820a161c2c780450b26480c042823302d9095e01786048483162429e84c9016213348d642339a96480c6f991ef043716244c785790e2a17ac88b88a1016e07ac26290bf0949004606b840f0b0e011402b881d103e2094413816d002202120ffc827104a04b429e896d00b213343468577005a185a008c6b102da1ca42f581050b1e26b40ff84610b2a084c1be8593222e378434a8531002107361be8213222e08cc8d740d78752011406b8b09160a0734901808516161c541059563040317ac4748c990235073658785eb075215044128827010a4944099cc991239035e02288c101ae04cc0e68a27165622cc9018085168e07e65ec8d4b0bd636dc6f985890af207ac4508ff50e3a21a42df8de1176a161413d41cd8266035c02280570a2e07344598a1f11ce23a46f98f5f083607e4596887f04163ecc5018213061e30420fcc5ff0eba02142f693510b1214e42bc89bf09ea07bc44e86951fea378407184c90e761a3430b41ef8bda22840f584c5094a1d0c32c9198839b015c28b8c490399079e2b0859a839b352c2f58db71be614f42bc89c710a6018ca9e85d1098a219439b81eb1141072e0f7823082fb14f40be8a0315221d3c92a413381ae0ea402280570a2e207c412882702662cac5a385eb010a1ac488589ad24a2001e29c800704ad04ce4138825103e04cc5968a2b094617ac70580d90a7a060e23780b08267209c412881f103a0ea428b8729010a17b44d6812d131e04cc50f88b3222e118456d82131bc21a5429885be826726b492886b10871035e0228a3316962cc4a2488b301ae480c6a5808516aa1c543b38d910939035e5a58b311b8228cc88b8e0b01ae2d544158715016e14f429b8579114249c44b4839d066604ca06bc75d010a082420c88a2808b015c022818301ad06c62fe8b848307060c5b141a18a06) (ReplayFast.packedGroup 6 0x46c57a40c79ff62b8a01ec23f0f2e1a7c48f88d7007a1794439888700621e1c3958c7e80b3235c34f87f3123e4a143918bff11ae031c74380591841047e3f988310e521f4c063c91f015a0adc0634119903a0a8c58f40f18bfa02ce36182c480cb3a1c4fd40598582493c3eb8dd30ad5015e48f869f01590116401891f0f161c843a689c0807b247c34f88db11ae32440c686d90e1a1b2466b401982ce1b243414011a50a002602b8011007a002403280710ff21c8c02280190b7501163fc87230cf21ea40a18044801300f400880570a2e002402c8065016619e47a693fb0bda03c451f8b1516b62bac580810d060e0f5c1ab8f6701d6038c38e871b0cf616fc3b0812b005d03c6078881f18ce4d440f98aed15aa106406883071f26271c08f40f183e62bda059c05900125222032c63f0f1e252c077806480b3002401e801100ae1ea402c87f90e4619e4022ce130afa011429984fb09fe3a1c2b54059862e233a004c03d0022015c00487f90e46016400cc0b325c20064a2a8e1901e2216200cc14312361fe431f801921763ac461086a924660b8200cc7232666100426a82850032528a004c009002200f402b863f02320ce40328b630672186c28b949316ba2d4c63388e726a210440d6813d045208441bc413d83362c344df84190a710026008803d00ae18fc08c833900ca145c5b1824b0c36524c5ae8b0d16a6319c9a8841b083214e44df819b140600240f884f10ecd047619c931b087604fa08cc5fd0d863864316863680cb1e3c2818d572521011646f8ea90ea900f60088057007a019408e8119027a163c0078587008a00aa09ec8b300790476459807080cb00f4008805700ca050c2cf810280cb01c49de803d8022015c01e858f001e161c09e802b00e20464022d46102d900f600880570a2e011451f8b1516d22cdc09e8b01028e04645ad814517ee01945758307007a05540588d6f1f2600bc12b8e170ba2104c27740658f52384c1038d2c807b208c5fb830702aa02c429e8973138e057c03283d904fe117c15781cf04b600f408e876524e1057e241807f02ca392a0a2c7f9160228fc46088f707aa04347fa8355040e384c85787a909762bac6b58fcb0fce05948fc8e4a8233051408c4147808a2d8a09ec045166e2da458a8a3f00221cd402b8517118204f45b1805916b602cc5fb881d17b2050c57583071ade3e4c01785d11392272c4e181eb034d050e39187f90f523a6c0fe413d92362d8a03fd1f903a501160088057008a01fc09e8143028a22d435f86b11199051639187f90f1e23d470984d509a214cc26c856a82872c3c45588a2827b01fc00880450ff2015c46088f707aa04f408c86bf0286051457681f31ca61ea436041459bfa284c57881f915ed050e40f88e50cba2bda08cc69f0ff2046447b87230f1e23d47098f3909a214cc0c680ef1776025c33b8d570a5609e4384413d961e2bec455811b82be23aa03fc011008a1c8c02b85170672246c059881d00fe480c4748b050822046c77087a9172601dc0fe4045961a0044022948315f2256c6fe411f805e1742022cb0d0752015c28b8b5d008a001c597411b95b6239c9a883070d8d011602b8011008a2144022869f139e54fca4f86ad08221a9447b83ff2666177c26a859b0aba15643c283d304060b4a022c8f1008904662ef84d503cd02ce39187f9239a1f4c61082d306d642ea02cc0110e461fe402b878f11ea384c26a84d1266607f41a08a6d08c9001e2f686b11b66442c6db8e0b11d637cc003404591ee0dac47a401180b2161c007858f00ae011400880d702da207c059810501ae05b42c389070bda3d5438a833102320c3c6e14119990e0cc4070c9ad144a37cc501405991660162042cad505d62af202cc08500ae0114008863f0c36016450b8b151612035c58585410e2a323464392ef09c203845769021174a23a47d986ad083e18ec3db82410216018c3788abe81c30ea4483935111d2239c0d6811a80b3015c02280110c7e038402c8b5101ae2d6c08c8c8b09c2047c094c5fd0d8618d208fc7150bda06fa08cc05900ae011400880d716b62d44042863f0a2e04642fe86c3040a18dc2b48101a1be043a06bc0d7023e211c280405981c2015c0228011010a0164a8a88e918ce207406b8b4680b337cc31f861b0a2e04046fe88e711d2284c356841b023e2bdc7a484e10b5a18d43db857900b217a44de86911cce184208fc0d7076e2962080c81d103e209406b8af7194a54ac08f89ad0201047e34f85fd0afd035e39480d6820305dc09640e180ae01140088085120e038451f8b510bda04045ad8715027a051c645822909c2050c56981491a3a04a41e78cef10ca219c3489319089a047a0a1c3390216353c2cc8379077648ca09ecb5b16a2241c28b811990461c542f68a3f0c3622847af8333023204a456982eb15d60c1c47e8349033d04a62f681491a3a1a443e24119904217b4095814300b216fc34884c50cc605c430b410181c22d4451f8057008a004404285030e5204f45758213235e08a43c4881d05c635bc74a821a81c30114008890700ae021430d851726a226b46f98579128e26f4070833902022d1c9848c6703361044114837106f203d40858ac7074e03a412591aa820332946f99351135a14f44e38579130e162428b812911ce17b408c87150202))))) (q (q (q (ReplayFast.packedGroup 6 0x19f47988c172586225c44790ed09fa08a412286ed05ee1f6c69b8157007e07640e286c91a7200245a787bf15d100b6004802d00a600dca77805f811e054a01bc3210f2e3442016c009005a2d845a48ae319ea023c8ea889d181d00c64508e8f06620ccc365402d8f2a24ac190823f06460e4c74e81bf0ef2220a004c03100120eac0168009075601c401b81a6807b11c400981d9091500de01b8ae316924a14004805f03c2248c01b8af90f36084c1ca86e700763c8c58f871f09962cbc01e87db2871017e01b8ae3006e1e6c02f8b4915f24324565405f806e01440048b49159617b42148a5d02e61794074800907fa248c68e868b09120a6c64886150316077c0ac84bb1e52123400988850b861522020cc73042636e201bc00914c2017c01b855502462d8a01bc05f0122048c0d281a7006e073457b4037824600dc597812300be002402081a7011a2c7a0e6c32f03a50696004839306421e5c0048921034a3074404828b11ad0696004892109210246004839307fa10a466c403780be0c24048800912421e8c4568803102e00dc0e6409180be024400481e103b60e7c32186e7226e510a048c05f0012248404881d50d3e06920eac05f02462d242f68009008205ca0e9c5ed05710736004832112420a6c8ad926905e6178c60e888b288506fe0ec8433091d069e004892108fa202c64884f919d106962fe82c4819f11c4246405f80120eac016c0710012298402f80091216238c01681a51cb6033c93f8af9065e215a0d2c0091baa017a016c02d00bd00060008688834317f4816419b870e45da0c6c68b2841061e39184670ace1aaa0c1c4af0f3d05e6085817903aa413c15e417989b6191c9198b7682ef17f4242816a82df3edc48e416b90921a0c0b3801282a72d2458f8cf5236902460048393124614042188685209e090c04888a5114e18cc7ac414d833a1b5c81340b3873e08ea02fc00914c2017a032c2d9050d017e00483ab16c62d2402f800912462d740328e5b194a05342f485ed0d3e02ca0a6d49300122d4c7b3820b15f208a42148339233e342467a8acb15c6184c24f8d7880cb01942f485ed02de1b0c6808b85145e2be45658b1f070e054a032c009124605dc1e78179163e445c0b58065029905e626590351096036c0f0839502160a5c15241778d8617f46808b8502e733d4736416f8bda00241fe89230d3e081436185fd0faa2e143ed858d163e46d48aa8cf480bf00241d58b6300be2d7472d8b490012248ca2280091ece2d4c57c8c870852297419c82bf04520e545e4405f8012017c1d58b6280bf00241d58b4916ba0024491816f0bda017c34594ff222e1334032417188961ac464c925113e2104448e8e2903e505be0918b490012248c34f8b5d288a017e0a6801502d6017c597416b80122284389832329062b8c15f8c0f072a33d20a6c009113a0cbc57c83fd0982238457187db23a9017e0a688a1163e132c5e190351a6654f4071875100bd053644e834a82470eac0044045808e0e3c09181d101ee1282018ca61001300240188044804f009c5da893e806300244598031003e05342f68909139e4c0c57683d5065e22848a98b0d040e05aa0aac331065e22745fb80b70af2146c3b589871f3e072a0a6c0090aae002400f85ed121200c44e78af9065e4c0c1ea81551166183445080c713260d541ab876103da038c0a6841108264d6c47f86ad16a62cbc374910a82d71fe485790451a49057e0b2881907d23b5a0aac02d001105361d9814d0762116422b81cf059625cc4b18146828b0cd411a863a826317fc08fc0c7015a445c450810d86661b2c22340d39f5a18c445040ad913a0f3c22791170e2e01661cb83dd06b101162ab8070806300242ab864f15f20cbc0168e5b1cf6007a016c44306be21340b540278bda009a014c81d13b1009e309802d215100960148025004e388a00acc49143d00462fe8e188013002400a858f00620114082811f002200ac19783d700b23d2c069859480b300ac0b687151aa6103a018c071002b00c400a8009008a2d441de8b15147e1fcc48f885d11820044580810d07ae3fdc7a59403089e2bac96a82eb16b62cdc02c81651035016638a87410e7e1f14488813106661a2c7c840578a62232a00ac0090062011448f8059250a015c50b8b0916162bb400a8715065e3f247af8f67042a084c7fb85ed0bd61b942418ad70d3e2c1451c82eb0d8644044374057801200c402c9285008a217402b89ad028a36445128589131a02b420b8147865e0f5c7e08d2e815b17b448f8af5015a445c1e78064828b54ac57b82db0edd03c6074931908da0d7202cc009023e00c2022c7f3123e0162018cb63161a002448f8031100603c402292850bda264ca8d8af9082e37f408c88b3065e3d9ca42923d0cb605ca078c69f11ad00f66b5868b217a2382018c011007a00c40784143965a2b2409ec667027d03c62f68e5b14a22282063c5ed0d224bc2032c68b18421e4c30882a1098a0e5a01ec0110012247c34f80652a361ab416280971a8a301c00e8c91030e063432086d90ad900c60049285007a031c586826500622d242438af880630a5c459803115ea0ed456340318bda3c9c20b88e9103a00c43898f66818f002401e9285111900f648f869f01e22c34942803d1e9a1a7c60383d5027a031ca8a413d818e) (ReplayFast.packedGroup 6 0x124345874b118a186415083ee809317f4361863f0bca4404384868312564d7a000c0090a2e2d3c5a38a270bd61454024871b0e3a000456380a91b76144c0338397136e133c30a40018a2a17ac1c3917d1b76144c0004049801217ac5a78c9900862d1c8368a270092018c6c8882b04021da2031c5eb11420ccc19880b7107e49c2024c0090bd62d3c4508333066232640218af50a2a2d1c83680e91a3a45f46dd92410d161a242498495049a17ec3b586ad169254741148a030f0a0a84125848080632174016803100c6012438a80cf194a05cc28a80051ebe445c3e2879b070e24d404782eb158101265158b1d0996012444d87190e2e40d4a37912b072d018e004885d14762c947c68b590e2a01265f58213041a085406a889f126a1b940318943138e1dec92481810c1a0122067c0cf02021c5428a8ca502e6445c2f58935162d04065968a2b163a17ac2658515178640d434b80e301aa1d440a040cf801252fc5928f8d16b2015e38a80d4806300b4018810100ae02a40678b5b0e2a28fc0218f5f0c3a44ac28a8b0109061b9445083330d9604748b78742819f02a40168f5f194a44ac28a80cf02861c545108a891f6613cc24187cf13121b9411888a11912138426e936d233e2b5a0a1c61b022a050c570405780122dbc5ac871501523d7c02b88a10bda072e36181a080af002438a8fb30c9a0cbc02b8aff233e042c58989ad02ad040601880a9005a072c08040a991661e6ca6784dd015227d432441cb839628fc5ad8715039b3d7c0b941cb9ebe329489580cf03961c540b941cb8c9a17945708b2d0f5e013c6dd8db70e7a1f3c74e8b0a82030024018810106f618bc3cd866f00763eec0d94101801200b45ac8715166a52fc5b780311ebe2284ab18c9900af013412584df09b90136004871514762ba4a0a80568063145c016804d0012073430d8101006222cc3cd83870366050c3ed8715086d00c665280308203002442e8ad100122d6438a863f0c36145c7d9812f020200241c38f5f0e2a03a451d88a11e56185419984c503d616fc4f489851376399c64485fb039647546c582b10fd90136004804d039b2dbc51f8ad3070e00c2026c04d0a2a32948958031070e194456485eb20da326448c4031a25614547af81731136227438a805b1c0200c45644173a256145430e8463090501360048a3b15a252fc5ac8b35070e03a438a88a11aba0cc419995512ac640dc26288cb03d616fc4bb8579128a36440268d3f024d044e04a81a4820317a42f6812902ae13ec0804035a12a23aa016c0350e8a00d40168113084a00243218575052e042c79181570e3e054e3478d190b1d044e01a802d02a6044c30780091062103c2f5857502e6512c0e64173801215d42c78b871a321f6c3478172839b3b8c79185eb125607841ca93490272041c0098611034f1a2c3e5411382a600d420781a7001d00d601a88bb025e02ae05588bb01e3010c57c40cf84263d7c8958515242a378424186cb064d00d60788153005a00d42128113036a010c0e680cf15e90736078802d006a10940a98113036a010c21281131e46033c38f8aef256e537c78141b580122d3c5928f8d1ebe03aa089c8310f2e181c20287ac81d70024574941523163f745f5902b1d76454c2c282b1072d027e64c81b4806b03ac0a988310e5221747718043002a00d457a94090226025404f8096806b03ac01a8153008600b477180151062217404a81730fb634dc46381dd0d420f542b98aef256e36b201ac0eb02a600b4418872910ba062c798868f09fa346407780350363285c04a40eb801203c40a98b6f166a00245a78a3b10ba3b8c5749415034e2c948c58beb1b5a03ac91281650562206a0d3c8310e52062c3148f30834b1b0c2fe8d0082e71e9433a850d01de35640b9418b90621ca43ca8f31182e13f412280ef02e7025c5dd41578d8617f431b40f181e222ca0a9cb49025e00b40a98157011e231c1ea83ed161a0e7c3374157811e3374381943882a700b404788c707da2544345803b161903c6048879a805b00b4489840a80c3192c2b4878480bf1b0c0d8402d805a099402f8ee3019e00240308af500862d3a030c06100862b5486c8abc819f20c43948ee32812044c919809f844e091419f4061801253aa02fc2650083017c09740318062120a01fc3fb019d00c6074809f0dca185418a8030805b0024016803f0b1e15d408282e907da0dfc07480711dc6362c2ca403f82a63b8c45980610a2a00fc58a8b511ffe2b4c1f680f0807f22cc77180610a2a010c1d3907f10ba00fc020805315be2b1c5958b8719a618241078936807f20c439487951e62305c96184fd048a1bb4077803f06e6104421e847915d901860048061169d054e097808f148d04be0048b60824700245848b4f011e2e1a030c00915a25054589955101d20182016c009125600b42ba810505d2103c07480910b2a01c41c1918b0e5220c425b867d1e621e542f290ed09fa305c961888f048a1bb469b803f02ae07640e283d10d9102464958321072606fc329403782ce18ac8b6874a805b112c0168ee3006e2f5c029c0090f3653bc83f851500822b7c5638b2b163603a469985eb193242c425e804480830024a7785150f3641fc020812f2256016c67d82130906326462a955b0a7900de771879b10621ca449587950bca)) (q (ReplayFast.packedGroup 6 0x2312067c5f30d62494442d8134814b02942ad946a815b0064044c7a50ee1020e0048b1315fe544419783d71bfa3ee4416866505a2249c4cb923d061502062f986b12406315464c89f10411015e28c8012809b077c01f404190621ca42f287950431009618c8012800300240008025020a01042f3804d0b0d010601281050002161c00485750fba34e4020404d80120dd42ba4041801215d43ee9549118e00ac1ea804100e100b62f680d2804b00240008025005a289c5a78b4b16125014459804d168e232434b868f0d32007c2d887632612364404087ab09923ecc6388b91130a1c747c98230809b00245848b4f009a27742d8404d969600245848b4f144e232434b868f00861d8c091920f15ea1eaca0491ef0bfa2caa016c001004a015c016801f1166013434789dd1ba22c3a026c009003e17b45b38b5916264bbc08f402d801222cc652802d009a2e241b38b14809b44ac5878b6916aa288438a8fb30f9d00b600488b3194a3d7c2ed8b6716de2d6401688e7041623a438a8d911f66106c11987b702fa0384125804c80af009400080831166015c004801f0bda2d9c0988b128107009404180579166015a041c00916de0024000802511662d9c5898b610bfe28ec041808901ae2c9402e8d15126a02b40d74089801237cc51d8b3501b236dc705838911ce219429c80bb0cad020e0048001004a22cc5898b670bfe28ec0a487df15a2020c06b82970369020e0048f5f14762cd4a5f811f11de0f92020d409012e3ac414a8899077500960048001004a007c48b8041169e144404140418012009448b8001008202241bd879b070e14440628435159607847ae913909160c6c979905d081a023e45e8854811300040208025009e007c3478dd116aa1c5451981cc809f245c288812e80831124012c00908960004012804f0082289c5a78b1b16962d445a393091b661454021920f236623a403384f3035a277c4d5842100b723a40d6808918960b6443587690eda13ac4d7868f0d790106004804f004a000406780410f360e1c01e81f4809f002400080250896145c0278041144e2d3c5a58b51168e010c28a920f23664c2463384c911ce06b44d2842100a702246258256809f002400080250f360e1c0fa864d03c205e415d8ee7009e0b0c49d80f501b617ac54c861509c212ec2a385d90bbe004c25f807b0322255a020c44b00ae00b60048ca50bb62d9c5b78b5911d245cc47392ef151206b42d682411fee2472012c009089600040128b51169e016c58d85151696483c51391b3099225d47b7804315ea00b4260919f15be0bbc563402d80122d3c00085151696483c51391b30992010c57a844b165617ac64c809f025a312c901886709822d243ed87a5030a014a012c05b000200943cd84c1005a072414b8040805b00b402192af11a60d32016c009164a3e345b394bf06a240d406a91170fbe1f840a8402580b6009402b80091ebe2d845928f8d039203aa012c0090002009402b8b251f1a2d9c5b781b5297e2cd4016861501aa36dc64c902101c616e202dc00100c2016c5a8800916962d3c5138517008614549078af509822b7c0348b2b00be035c041d4371a7101a62f58db700fe3dfc04f406186f61e6c1c38323047e037c396872b05ea2b2a02dc00100b6002402f80d700d1016e02b800900022dbca5f8b351b6e2d843948323293a0ce4214940902e2025c1228eb129d20cfa02bd12b00ae00940e64057913a015a02cc0f1025d015e44d87190e2e016c02c402d8012130457f4001800204140168061096e183c004816d0e2a15d42c980570be217bc0418beb041a16dc0478215021a1a5c274408f8d321862041c0570bda17ac20786c30bd203a417480831f5d0186016800102da0414030837b011e3d542f485eb0bda103c31f86c3017a04a40ab8faf09f613fc174810f00260dfc86384310b1d023e0b6800906860ccc19887150aea1d0c04786cb0fd21f12047c0090a2a15d2030c001005a05b40828061011d04362f886cb0c31023e0048575225600242ba87150c3a14542c98f550be217bc2748f5f0b6d0186004810502da1c542ba889f00c10126345868f0d86068402440619ebe22848958515021900f6085904f027d00c61fa8ed1119100060048001003e22ec0188b4f011e34e2018c001117600c4047802d003e1a3c01e80c7122100f645d8b52806300242548001801200b442e8031144e2d3c5a88001007a01840898ac680c300245a78b1b00862bd428a8a2710ba03a408b86c30bfa04040308d1d016e1a2c72d86830283058469b884080c300240748b4f144e0d941f984830dca07945a48937118a1a2c03041018d2e131ca6b40b7870e14545048d1d22fa228425e8331066607ac2d984e907e6165c463403d80122d3c58d8b47144e2cac2f584eb20da3264504934f0152018c01e8b091166144c3e7403d8012289c5a785eb20da13ac9a780a9158e02340218af51256078401e864902ba20f499c403d8012289c5a785eb20da13ac9a780a9158e07844958c9900c628240218af50a2a21743cd8513126e027c46288c705920e540d383d50079018e2fd8062815317ac5048ffd09d614541c3917d01ee12f42d980f90906144c2fd4001805a00c45a88001165600245a78a2710ba02a404a81ca815300245a78515144e217456380e92482) (q (ReplayFast.packedGroup 6 0x79e3c581e7008632ec57c41e78f16179432680f10fe21e94020856f047a0c74009874b0d9231420f2cdb70f9d05a601f816b00021e2c390816903ca050c0a394810225079601f800102d61c843c581690bfa1b0c02f8777022218f4284804315da2af43688be082d317f4321816882d70004024812f000201240784169a11a44140ab40498f1610743f8853b08d100fe0008049007e01c40a0c3390e461fc40a0880d2352182c00980f7a2da528c3a580970031015e26a84d1267251ac10181612b6e05a201fc049000200fc0988a3f00ae2c541f680f7166e182468c88c70d161a645b187db0e6a2174391880d101e46a449b85610ad2004c1508e170d9201ec20887490f0903de2fe86c302622c5468c868b0d0605045b1405780ae2d8a01fc001007e03dc0f28b53025e1cd442e8b0d07da005428a8b871a3236443328585165e24dc0b58db71482045413741e581ee04bc07b803f00021cd442e85fd0d86340428a907f161a34645c3869702d72b2c49b82af19a503de01f804900021c8c3f88141101a46a400980f7145604d45858d190d1611e400c841101f3528c04b40f780021fc4024880d0e4646a40098199007e03dc0a0885d02d6051c09181cb20da364429c89cd041a04a40f28ffd269e38142e98521097a03e40f38142841b00043f8880d0e4605043d081e7257605f20b5c7f1101a1c8c8d480130d92050439a885d041a005428a81e707c605ac1098d19170e1a2c34b893724c6071c5204213802a2c0c5828abf09d617ac6db80a9a69e02a2106c7f1101a1c8c8d481410f42079c0b5c7f1101a004c364816a83cf23cc00986c903ae041c45f416b828200540f384791a32104434594a3012e05aa0f3cb05157e04069948d3281ef1fc40a087230d8617f434184070d421d2c2b487f5051a0d0494d92b4807f0124000805716a600040248057007e040407b812f1e46005458f8b2f0bd613ac7fe8db7269e03d409c80a9159504e6214892b03c20e5438293490272122c1248191154103de024800100ae04bc000804900ae00fc0cf805102021e842f2851712561cd467a8ae321622cbc56585eb1b763574699868b097628342a480f709c21a248858bd90d5a04648078812833f24aca6781e100761b14364874b0622004a02bc7230fe20504406847100ae528c95a809700321a7408dc1870e950406225804900021b0c10a811b033e00fc097851520fe33d40f3835707e62b8c58f8acb02020bbc26489751edd079e83f85fd113e184c345864b015e18f407a81e7163e4a8456541e7913e227456c80b7157500fe13487a3007e4ce435088130e61067e361892b03c241cc321870b0bc617743a5933908e2439a08dc5fd0d860504a35869d0d050126024806382ea04c2024c0490421015649587a3064206fc012404990ba012402a8063021e084a031c00100c604d409481230396044c0f28e051fee04bc6cd922d0d76044c0a890c50436162408b8fcb0991018e000885d01e2010c65487230fe251046a88af715de2bc465d922d12b21aec27587a301ea4d3c106839501520784152806301b622741ac91350c2901560248055021e051c089817907ae046a087c04329be2bb457b8a1315e236ec0f3906d118e1a643e782af05562904669819f1b2209ba02ac001021e0154097410f800203c402ac92b0f42179439187f1004a1d540ec86c908661f243a5870c8093015410c80f100aa086402480010fe2010c0f3868b021d08662fe86c3028e044c19783d70c1a34040a1404980aa0124aa5405580aa04bc02a80f0842b24ac3619101042a1a84409410f8bfa1b0c3da864b015e15a431e81110dfa043a02ac0010fe2085430d8219026a04a408990c504363c8c08b805512621c7c92682ef0285086e3f8892b0f460c849528025103a0764474841108a9086600087f1042a24ac39a885d19761e8c79180430a2a32a457782190d161d2c46282a1126e040438f8abc84331e8c3f887230bfa1b0c3da864b0d06526c3ac8a6d0fa620dc43c8d02842b24ac36191010b4a0c7c3a54213826a051c0948123022605e404181e5218a382c416906d1a5e09443be4211840200aa106c04315ee2bbc5788ad5157a41b42758345008e2204415909711d100fe190826912564ce4176881303be1b6401f40258fe20092105c16712a600742a74209883a29b47f040578282528c3e987d10fea19d4149856707f6015a102c87d0e11080e2148ba68403010c0a441ff867248643428e1e801300243c641fd801219520fac009072107c600482cc83df002431740c580120312011c0090045079e0048672832b00240ca41e580120caa0eec0090e8d076e00485da83ab00240fa41d3801211aa0e6c00919e5072e00494be8393002414e41b58012373a0d7c00924dd069e004949c834300249f841818012179a0bec0092aa105e6004951082e70024a47416f80124fd20a8c009147505260048574828f0024589414380122b4209fc00916cd04d60048b58826300245b7412980122c92091c0091669047e004840c822f0024574411380122bfa075c92b01d504368cf8ad2820b05dc3258293085615a42b083411b9103aea28825f0bc60a4c99c8ca6804b24ac95a888f1122177401240e182de494206fc32f184903660048b1315fe54440a340d789822bc206ac7e30d26) (ReplayFast.packedGroup 6 0x4f43478d390fb6554c391816b256a23e200bc059006e000442e801716b6009459b85f300d606642c58aeb01062c9c79184eb17ee256407a804d02722b4a041c5f3026217943d0868f1ad6347425d8ad3061a024ca67406b966e17cc0988b5b03c62c9c4ac80f50d1e357429f80db03c2062c080404d9102011c11691490ed9009e8ed8ad2804b005c01b805902621a3c2f68d1d0219005e01b885d004a005c0c18027007e023450d8094807f287c04a40279456025200bc0250896016401b80010e6a005c0cc858b085a009c026814302a204a408b80e90bda34748be8691097a42c401f82ee809b217401dd07f0129009e36781d91256190c08490730e1607142f1818903f9005e012844b00b200dc0008735004e054409485ed018e005c0a180e922fa12f401d811705de011c858819b033a00fe0e881c103d625da01dc7a3033d005e00b812f013a00ea013c059006e009c00080c30e464ad401d87f1014a1f4201dd2b51256004c2388319009a204c07540279256190c0f0801706323ca4a7e83d5243644da012c92b00b20ea401b80010bca1e840358151026a00fc09186b1025e1fc401281b30546066408b881d22a244fc5ec84e1004e0c3434584bb007605f201fc0af007d01ae0008059006e01ac21680010b1607643d0892b248a34e41ea87db091a0a8c18f91d31d62146411084d10eb501ae01f87a1004a145c4958d390fb60464239403f8f4224ac01f808301be014403580c9267211d414540df807e18fc3d085e51256153436f84ff03fa004c18c804c819324aca6781e11e521402041c03f0c7e24ac13483211d3a07f40ef87c700990166108806300b2020c0cc80370192043c0a88135028e05e41978fad1a5e037c0da90c5144a07a40a7894081f7026c36780bd022212c2064c0c9006d016602c8062815f076449585e50299016604181d91256112c0cc809b006e000439a80c9065e010c0a881350bda0164094808d1cf6048c389871d0d9e04bc06387f10382050c32181090e1618ec00480af01f6143a0e0c0e922fa36d41ab84c7055a1324279897513020744177821680b3010c02c4101872a0a9202cc92b03b217940a6812300b21a2c6ae8d2301b6050c32694cf038237aa02cc92b03b217940a681230f4200ec02c81010285032642e80c902250536367863f0e1d020e041821081b300940384083806e020c0a6810f01b204c20f3cfcb022d036609a8113218a28940f3814701b226b436d41e7826a04a404681230d1617b468e86130286036c30f414d800205340988b0117da081c0b58b6283c71e840128b62829b000401b814d02a204d408981e3028e05e41eb845908ae17b4197835701c63d9c7d6871d0b7e1ce20f1c7a1033f0094097414d806e010c0a6416b8f4232ba0a6c00100821e8401280f0810700dc041814d00c605ac0c1c13502460234094416b808605a657b8af1011a2bba0a6c063029a00dc0878151026a051c0898179065e06d43b08a25218a3ee432f814f01a615e20a6c44b010600dc000810f02a2044c09485ed025e031c01287a31e46045c38f814301d245f4023838f098e05340cd410f806e2174066c0430193284c04a40838192020c01b8063021e048c0bc9250819300043d0802500b102fe2e081308107000401f8037010604c45808c411629020e000803f0c7e00dc02080830f4217940a3817907ae20b422c82f7038e1c2409787f1256a0aca041c037000200fc8094041a026044a01fc63f0bca24ac923870703be140440983190b4900de000803f0e421e2c020808302d600dc064809b0d92059c19c81410c16082c8b680cd0e9605a2041c2110083000401f878b0e42020c0b580bf01921b240b38041019a0862020c1670d92026c000803702d617940b4868b0d3a1a843a581af1192204c1ea8f47012e101c0c18051008219b42b641838f160c7410f856f1cb21d6a0b4c1670d921e2c39080190c82025c25a8a0f1a0a1fc44198040819302fc0b5878b1ca2032406681690d421d2c40981e30426004a066c78b019905a606481e70f161b140b440c99ca21e2c39085e50306067c06441838cfa0832064c5e51ca21e2c390818300a219b45078209100e01ec0b0879f01921a0a0c1ce51042a004c11e8cb30fe2204c4028182842b4c8c36287b104721e1205fc16b0f161c8405f86c902ce085406682198032101c35086f4842b075c0b386c90bca193433f87090682253c3a540bf9ca202fc0f181e684270c4c44886fb11250836144809683cf3944390878b133d078e0b5878b0e42177436280cd02d2067e403874a82d31c84341864b02c21bd205fc5e50c9a19fc05f40c98d8a15b205fc7210cfa05a201bc0bf019210b419c8036819324ac3c58e5103c6077c0f340bf925605ac3c5872103c2067c0f180bf0d3a08943a540bf82ce1b242fb8641019202fa0f1c92b0f1639440f181e79026223c44885e32135078e49586a107f61b64351418b925609a499c815c82d71e2c39086c30bfa33342a2816902ce00642a786a110621fc43fa41698f161c840f1826a8107018c01f875d10ba05ac0b4818b028e048c08981790106382c41682fb0edd062e0b4803f02d60004a6f81e70316231c3ed80432a9632a45788aed15de2af423c8fe31c161064103828106aa165c44f922d0a79062e021818b15f1)))) (q (q (ReplayFast.packedGroup 6 0x17f40824095a33e186c1d4844b103e319c473808d20fe024e90791b30a2a1322046c1ad134a275c400842080ef483c8cf8429067200041c991e303fe2a9424992332366145483f84e903d600b403e87b119ea0f1c406406b811a01ac020844b00ee375407840778086483c6548af1160247bc40f8c6711ce1aec48e8c4b05b21da43b6889d09d600c412b406b808201dc021920f19522bdc56a806b0b56035426489a5089600240498091903e319c47386b7084202841168053212e14743b6406b8002002436185fd003e03c439188a900d603ba03bc0770082023400480d5008616ac04880939602375416a40919952483c26489990086092c00087350896002440f8c6704e60b54473841110d602148f186f9092608bc026407780ee02360218af680ef1b0c2fe801f0002010400480431602319c16a84110e46478c035c5690c96101c3a586a11aea4b845384041889600245aa804100020ea40358acd00ea2cc40118b6920da2d7403b800916622d540118b6920da10a419c844b2892348c81b868b0102006404b8eb11e820a541fd81b6803300643da801281030ea416483f7123a383203ac0090082000451980950bfa0ce4a17406b801201ac02080011466078404a8b5d0e4609841fd83f920c6203440a406b80122d5403a8387159a00040928b2100862bec011919f16d22cc4046806a80eb092c0048a3316aa112c000873500862bec03a8acd01d2025428a801f16d201f459894491a4641b46dd8d330d16020404884eb015102462678949136e049c4bd8f6e8103124c276824d0c4e1ab407a8785046e28d203ec5fd072610a412181ff0e4a158c3d88505031a12e2011cdd5004501de070882b240501d6004804315f60004519809500d72d7402ac39f03c220a43fe90630e960fec2b94051825e3ad439182a901cd013627984e91302085c06e85b6809317f43d3404180862bea016c68f176a00b201fc4990aa500ee27586fe804b218ca354009801200ec012803f001222cc012c03b001202440818025070a0f82012c03b004a000201fc3a5106201c201dc03b000201c42c9814910ba010c04a8141005500ee00483870f3622cc01d8ac900121e6c459803b06f600fc02a9580807f00241c3879b116600ec5638715070e050c1bd892b0f360c840df81f1086e10a456587db256a03aa01dc92b064219240ae81e121da05fc3d18000806f13ec27f90ed23c5002600488bb025e02ac0044029847e41ec745837909c236aa010c5ed0246389c561400980820024010803700761d74000885d007e048c90180291d9d00fe040803e808301240108001001224ac012804108660764048878b0e421bcc12282231f4e3f8c5f0807d09563c94454887506c206fa024c0010012008449580250082076404880510bca19b4077804908661c845078ef126720c7c5e5807a809300040048049006d01063c587211ca24df4961942907c6004c28385c326f61c1c387888f031e204a012c091125607841ca9349004a026c2198107037e122c152831f0322061408f40258f161c8472880130f0250a42ee82450a0e223c76d881301da0a92010c00100121e2c012804d0d9e01ac020807514ca0e9c1a0843d004101d602080010012013421e8d06808300040048037004a0134035878b0d9e024c020809914ca0e9c03b80750fb6378c0a38453028501de088899c80eb02641d380b9022209140778373299603cc03b807509ae08843ad4099817e1c84641881d052223a2049c5e50c7e140c23f938480d71b3c04c878b0e42109432181d702121eb431d91cb00fa3c8c0fb813b25d22a840c982050e1501363bb8000804b00dc0048001004a1b3c0ec878b0f7a01342388a6500b3044474b8162809b0004024c85d00920334097402592561e2c3de8721002614b414482c720fa09e47d34009806e00240a48153001205b40078059006e0004012840f0d6201346cd84b6809b0524347840f009a348c174404d9256533c0f0818b009a06f4038842d0f421fc4a5182230eb6135426887fe809b1e8406c40258012052402c8037002f467c8ed82e88013002400b8037007601ac0a88135028e048c358925120da07d44738419083613b43af86ee8013005c01b803b002e00dc0268009004a066400b803700d605440a381290bda318c0638a251b2203442bc848307d2024c0a1864301f5024e8be83c51f7d020e107835c80130004012801700b200dc0498009074e0264088843d16e1002631f87a10bca1b3c04c81d702124784384863b0012065404182550a5e29b423b87570e4e0a62049c63f067202f4088843d23f648ca041c6df2a1604ea012c017006e009401dc13113ba2c52012c017006e013401d8025002e00dc0358151028e04a408b8d91135a03444b98c63018e120c1f48301041e117c79e81ce80d721743478d19036100ee00b8037009a009430d801700b200dc01d8151028e04a45128d91135a03442bc8967023a050c07f85ed18c645f424184bd07d207ac306403b90ba047401d40258c7e00043d085e5002e016401b802500d60e9c028854d09fe13ec00989e713e501ae035812f018601ae31f87a10bca1c8c3f8816b256a4dc43e88893002616f4133854c809b04d44ee8b0a804b000402c80250672042c2cc801308760de417883f7025d00960008037002e) (ReplayFast.packedGroup 6 0x23241fa83f300ce14d44e28971248218449088349007d00560028001003a00dc01c844b00be010c01d907f00821454049897500aa2b54214801515c5015607483a0809f25d47b788e711d604840d4812c80832bbc2148015163d00ee00e8abd08520054565401d807200743704037800a000401c800927f6467c56691db00231c840084023a1823f540114027800a00242f981708047140c3c78d570b2216ba00ec78f06ed001601b806b006e0014004813f026a00040ed813111ce23a40d6801d024635c48f78022803b00140988009027e04d40138143070e076c47488e7035a00dc1d4801d022e000439a844b0076289448e8c4b12c20b64129802f055e031c04d403b8262076c4748411002a04ba01bc005003a00240278172803b00ec0358005003a048c01d8009027e04d400081db0262074c4738d7123de06b4011c131027e008c09a401d80760024002813f026a009c0a1809503b604c447388e90d5a06b404a813111d210441d4844b07260ce48f181ff06e6342400e859d01ea08a4919891d03361db401b80a10a3a04a201dc005009e00140138143070e002409f8135022634d412580010e6a112c0ed813111ce23a486281ad0082048c8f7803b0a7a265c4e3808501761742020c8e9082206b4356824b0896478c00e9233006e04a4020853d011625cc4cb89891ede02146758dc68083054463885a70b5a14847f4803d8b06206201bc63f006e18d2013c02700d6009c0048005027e000409a81db0262239c47481ad233e048c3588040804f00240028027064a05ca013c02700d6001401e8123026200040138009027e04d40928129068a35c40e98041a3de008e011812e804f0014013804f0261009e0028113000200f40918009027e04d41258125007604a2002c009000a0dec013879b070e2b240f0804116b6245c6ea84351a3601ac051913906364bcc82e808f023d010601380050f360e1c564803d165a01042258001008647bc57b80cf00ed00ee1a290c5053d009e02080050f360e1c013803b00aa016c0358ad3166e17cc0408b51024a2c9c4ac80f5243101ae6ea80c480b702540864055800a00ec01383870f360104471805500d6016c6b88ac280b704946b885ab241e287c58b90a7103e0ea422588e711d2289435b891d189600bc24189d500b501ae02080050f360e1c013803b11c6015440f80092406072202ac00508520dec004919f03fe478c0ea9581154a14142b28725246612e42f6868f1bfd00ee01d80431602375457c403b804e00141c383850076015403540859fd209cc435406b8f36010c0f8812502d10156021808515f100ee471800900d5009e00283870f36007c013803b15a6021c02a8b62810f00ec00280410b62020638a87dd086d00ee0028027070e1e6c020800900760294000403b8852007c8cf8acb002a0752013c01f02ea007c00280410012207c013806b010236cc35d86b90f36112c02181f1024a23a4577803b123902060218af080d7010c43b40278bfa1b0c68081f080471c8c20883a908960ce4040891d12c21f6c0434015867202643a5869d078e061a002c06b0002001400a802316b5005600a8027000a2cb435888e7000a0104013801500d60ea4412882711c62cb42f9844b001204cc45c4015800a1804035801f004e2cb41d480010082112c00483390852005447391ef11d21aec48e82cf0592219c3ed8b530e46021e4069591002615840b3946a802b2074a498f4107ee1c8c04b8c9b00320a343a54005804e01ac02080150896000439a83a9012216ac06a920f00462cdc51f84c9090613a44d289631a26001457580a917b244fc2db8283010e108c05e86af0b120bf411682de817b28fc7038bf70b120bf412b40878be6021c359814b0aa619a2002c5ab241e03540008023147e13cc4c084e9099217cc39a824b01522f640f580d3000a085c026835915a602d40928959164d02a640e8fd702561c8c359836c812316ac06a920f103e319c6b8935111ce06b450f84c9090613cc27489a50b1225ac689898112c208bc16c80910bf21da410b889d0e360d541ac85531186484200ac01f002a28fc0138b3701522bac020920f00d6000439a833908523ffc28a91b30126120c03384e9136e02f489f8bd903d616dc1cb8bb517be0d5c26788c31b363ff40d58002817b007c40e8fd702563d041fb87230332326c009828d0f710056020802700d6319c1d4844b002a145405cd20f012602be40f88e7035a2694046842105b2391c02940a9803e0104000806b004e029451f8b370496483c39a8339085246cc0548bd929ce02ae27984e9130207ac935871d072e085c1ac40a9803e20747eb8f4107ee015404b80190d1614fa052cc67103e239c0d6824b241e0ea439a844b002a024c4cc89a513ae023413984210d72016ca738256813b26940484095885e41c203ec3f908ce3ac43c2407780aa2d4a013c06b000201048cf80271592476c8cf8ac900462d6c515844b01d201f428a809315c225d47b782ef02422c7407a863f02ad009e035919f0002008c1d487350082112c9078077012a16ac06a80270137207c6338a2511ce1adc48e822f05b21da444e871b180a120c4c18091009a2aea04ac04100d601dc907919f0002008c04a8a3f15d62b4c07491b30a2a42c424186e51a3a1a2c5b180998d86)) (q (ReplayFast.packedGroup 6 0x2774038868b0d8617f40068012800b0024001800502620ef45ad8b69147e2c540008b8907da2324021868b241e2e1c58087db16c61f8c19c8723002a1a3c34c880d09d2203c2b48013166e2f6405581eb227e20d2009c7230d86004c0bb8785234e087479d401588820ebc0bd84c8800b002400180010e6a00140a881ef028e04d409f81db11ce00540fc8122802b000c004813f18ce05e419c86ad0822186c00a81430216190c1bc91410c7500560018147001204fc0f78c67083206b407480190036005418283e9237a0abc1ae401b835a02ec0178865089a160c64f40199fea031c44e8270802b06b40a88067099227b42c487ef0b4d001600188b3000a0064001920f002a28ac5858b2d2366079200ad20f103e319c473801b07da34645c38d9108f6161437180930f9e1be400a401b98ce010c00087350006285c582809129ce02e200cc00900062d545198b0f16620fb48368dbb1a32231c34c87cf1c16364400bca41055e14f46698c52800b000c03a8017241e00145158b0b15c21d8c1f686652366024c18387ab025a31c44354005a41e207c633800507da34645c3847b0b0a1eac3718c71002b3ecc7c98014800b0024001920f03e6285c56b80050a2a024c04e81a4802f092c03a80010e6a000c021920f002e28ac5858af707da46cc371811d298e13a4564833112fe085c6694017a41e092c40f8c6711ce1ab40d1800507da34645c3847b0b0a1eac3718fb3002b09f48a9400598ce000c9078043142e2afc28a809323b602ba001c00300e2375400180050002005400b840f0006003c0a480710d621c84312881d06d9005e0018015000200140a4868f0bda007468e82e8802b000c0388001000a005400d9339002e2034044847102361b5200bc01b26721ff4831874b03be05840cb8573002d005600180150002001400485bb26c219ac11f803f25d6417a00ac001000a00240018015007216ea002c0090006003c2c3816d103e001420780190d62189200cc00300120804015818100e2006400dc69d0e461fec2b0880d101d006699c8025051a080a00bd0d52412006c06594fb0031001600180090302001401380170291009e0018071002b1b0c391801300f21aac3fe85690ace11c403e40138bfa1b0c3a580490f7500362b4864a800b0844001c00308920012001c005000604c4006879b00260002006c009000604fc0988015022e003409191ef03e605cc002800102a2112c19c84290396009c64c8041028605f40d780e90b021a2c85880330252339425e817b008900ce25d87350a2e1e3c0198827189623a443382d90fb63ea412940338b1224744d888eb11d2133c356812f103a124c7a08784801b00140048003002a045c09881730002007419c84290286008c094804705de066c0e380f51d2e0de4123800d0a02142402c903a802b001400080030262004e3c88721007208fc9b0866b20f608ac09184ad00662074399909f28e6559c07a91cf11ce1d2c3fb40038006005400280610f3613040f881e100260002001c0150012001422580010e6a00ec037800316d22b4c51f8b3715d6010c580920f1ffe14fc8ed80931a6603a428a91b30d1625d450c806700aa07444db8121099e03d4249824d08523a5c010c6ad0f09000e037803b002a01ac00180210bda315419c80268007005401d806f00d601dc907907f000a000439a844b009e015c1f1804d00b6539c83f80350bd636ec04f8c990906209c4f88c4b014223a400186ad0b960b643ed8acb04b2022428f81d9037635aa01ad1ef008e00dc01a84c900c9013655d8ad918e602dc6998dbb0a2a227424d8db503da013202bd20f20fe1e3c02b80830a2e01a403f408387ea0a0475988c680ff47bc6398515013e01fc050404f801241fc0f98ac3012603a428a8975009e3dbc046812111d206ac0964077801241fc00280010e6a112c5988acd15ca512468e8d3301d236ec747868b085201dc04f84c900ce27c44ba89b70d5a3dbc09080f51d2e015426784930f0901de1f9808280d70024a3e806b20fe00240f9955928fa2b5455e8aef241e47bc0238035006e019426483f501ca23240bd838e80cb04b42c488e91896019201ac6bb006901be0378015001201dc5b48a3f166e17cc02180d5241e16ac0338535138a25c43479241248a35ac9088349010312642a986af0b5101de0408009007601bc0f08015241e01dc763826080ef00242d581f328fa284c35889f100ed0206037803b002a002459893fb0d620e546c18c8480df00ec002800900de010c0208b0080ef0024a3e9441013d01be004803b03e60454002801500825564a3e8ad51426483c0358aef2882024c28a8c9912ca04b404f88e91896028416c82590a3e147430a8627016a03f2035c0092ab207cc56a920f1426145c02dc51500d101061ca81e1190a061413080a72672091434e8edb012e1ec201dc0050076010c2608b00807700ec0028001002a010411f866b00de03d402191cf01ad01060028001007f1e44390823f045619ac83d8f8500de00cc84f8e1b25da1b24203403b800a000400a81e10166004e3c887210012130411f93610cd641ec9758f85095a129c82f801303ba05bc4ab4015802a1e6c0028039000100de3f185cf118a16047f24015800a000400e8037002a476c5058ad300864d442f6868f01aa) (q (ReplayFast.packedGroup 5 0x37f200ac43f018a210c27b4013a6c241ec7458d068017004c4ee800a8027004c00f800b07da0014464868b170e1f6c00b801516c602240568167087a03e200ac01f002e000c459800b002a483c1f688c9170e16143ed847b0d160004002866501261f3c0968db718e22cbc7c980ad15b620cc04b4017800622cc00a920f00160fb44648b870b0a11ec021806303ca2bc200ac0090006002c1f688b311922e1c2c2847b16d22cc46db87630cca1a643e78419002d004e2fe800500160fb40008721008638642fe800515f206945dd832d0b8d002e0018a17001622cc0048031161e483c8d9853512e2019c4e2804315da00140008721002607348ed92450bda231455f83d50fb62c3400a8b051aba35ac0409210802b0014039833908ca0a54919834e8027000c459800900862bb419c8b0f142e024c907800b0062001400f8b1500262c142f58c99013e04b462588e910ce104458687db0112059c07b40138006010c576833900021494002400b80060cbc1998331113e285c0048b0f241e46cc28a84e90a6a16dc4b8800b039a49140608349092e185a005c003142e002444e8515161e483c8d98067138a0ccc19884e90b6e024c44f801f162a002c58291ef1932027c0968053097a138c514400b8006227450b889f000a017c0d28b03016e2afa002c0050292000c00a858e800b001400f800900021cd4009801902a204d409f812f0e460aa4005812317ee031c00d83d507ae0fa4089843f067220e44f28eb1103a4e3c0fd819902fa00f4434401b8012006409f8013000a04d400f800b018e048c5fb812f000622cc00082a90e46054439a88e30036044c21f883913ca20749c7819910d2057c44e8da702a9006e002801f0bda000c459832f1ece1d842048fad06ae1c74480400b800a0064009812f00020aa473086cd00160f541eb8113087e0ce45e083cd17520d8c9c1938f02b206e414687cd02b618dc31e807b094e1c0437b859a8017001400c8135025e1b34000800b022610fc19c8bc100a24e3c7ce811104521da43b6889d09c218340a286430285002e0018009000a006409f81350026007c2f6812f02a222cc0008735065e3d9c69787611f5a18341ab814301c60bac0f3800a802b00540024019800a004c00ac3ed248a007a009c003000a007c004814716162c3c50b80d5241e16ac2748013160a07349228d5d069200b2009c0050006051c0218aed018a10fc00f81cd0d9a49148ed88c5270646141ea8abf0fb60d8c2e44005800a00240c082010056004c00281490006163c0b680090b0e003c207881f0b26024c6f98d4b23de1622009c339001b0524001858f1a32) (ReplayFast.packedGroup 4 0x38003001e000400480150009002600382108007000c003858f0292002c0048587081e164c70591ef1be6024c2c4400b800e0004006800b00550036003820080170ce400680078016000c45980090022048c0e5813f028e000400280070262007c0638013022e0c1c05880170226005619c8014802f0f5c19784091a5e117c30681cf12e625d429e8dc10be9004e0029361108604ba003c00b000622cc00480110246072c09f814702a20004002875d1c1647bc6f980170af214dc2c4898712f2004c08b83071f2a001c02e8047003213240b285cf1c95006670583e90651001e00280030002002c00881cb0246002400b8013027e051c6f98e0b23de15e44d9894706720ea439a8129000e012c3c78115034234cc1d3868b0b02070c267849300420932009c33900524d82008c00b000a004403681308023002c004813f0006051c0a888b3000200143ae8df3002e004c08b830700224d444d685ed0a7a16242bc8943130e3e54063801907d21324631868d1a3a012a00cc00311660024008800b028e26b409f8df326a214f40028001002e004c08b83070eba15e44c38f95018e25cc7cf845f0822008c09b81288023002c00280010022005e0018147000a002408981a706d2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313934 : (runProg 6 (evenMask 217) (s2313934,get4 s2313934 0) p2313934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h42 h44 h52 h53 h58 h59 h61 h64 h90 h91 h106 h112 h122 h123 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313934 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2788,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3898,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R u121 Z2106 121)⟩,⟨⟨(R u7 Z287 7),Z2896,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3978,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1630,Z2324⟩,⟨⟨Z501,(R Z3261 u125 125),Z501,Z501⟩,⟨Z1174,Z4089,Z1174,Z1174⟩,Z1778,(R u112 Z2478 112)⟩,⟨⟨(R u6 Z653 6),Z3495,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1388 26),(R u6 Z1923 6),(R Z2642 u123 123)⟩⟩,⟨⟨⟨Z35,Z2812,Z35,Z35⟩,⟨(R Z892 u90 90),Z3920,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1555 u27 27),Z2188⟩,⟨⟨Z315,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z315,Z315⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,(R u1 Z1656 1),(R u112 Z2359 112)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3305,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1207,Z4109,Z1207,Z1207⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z695 7),Z3602,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,(R u7 Z1965 7),Z2685⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z935 91),Z3938,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1575,(R u112 Z2255 112)⟩,⟨⟨(R u1 Z385 1),Z3158,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z4020,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u42 Z1698 42),(R Z2407 u48 48)⟩,⟨⟨Z578,Z3328,Z578,Z578⟩,⟨(R u121 Z1261 121),Z4137,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1841,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z730 71),Z3661,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,(R u71 Z2000 71),Z2729⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2863,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3960,Z986,Z986⟩,Z1614,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u42 Z428 42),(R Z3210 u122 122),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2427⟩,⟨⟨Z616,Z3390,Z616,Z616⟩,⟨(R u91 Z1350 91),(R Z4160 u53 53),(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1886,Z2607⟩,⟨⟨(R u112 Z784 112),Z3767,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u26 Z1487 26),Z2049,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z847 26),Z3902,(R u26 Z847 26),(R u26 Z847 26)⟩,(R Z1529 u90 90),(R u42 Z2122 42)⟩,⟨⟨(R u7 Z297 7),Z2902,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z3982,Z1035,Z1035⟩,Z1635,(R Z2328 u125 125)⟩,⟨⟨Z507,(R u112 Z3293 112),Z507,Z507⟩,⟨Z1184,Z4095,Z1184,Z1184⟩,Z1786,(R u112 Z2483 112)⟩,⟨⟨(R u70 Z668 70),Z3505,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1392,(R u70 Z1938 70),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3926,Z898,Z898⟩,(R u91 Z1561 91),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),(R Z4006 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R u112 Z2371 112)⟩,⟨⟨Z556,(R u112 Z3309 112),Z556,Z556⟩,⟨Z1214,Z4123,Z1214,Z1214⟩,Z1826,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z703 7),Z3610,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R u7 Z1973 7),Z2689⟩⟩,⟨⟨⟨Z162,Z2846,Z162,Z162⟩,⟨Z947,Z3942,Z947,Z947⟩,Z1584,Z2259⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4026,Z1110,Z1110⟩,Z1705,(R u112 Z2412 112)⟩,⟨⟨Z592,Z3359,Z592,Z592⟩,⟨(R u26 Z1275 26),(R Z4148 u53 53),(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1848,Z2570⟩,⟨⟨Z742,Z3690,Z742,Z742⟩,Z1471,Z2005,Z2738⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z2883 u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3966,Z990,Z990⟩,Z1618,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1752,(R u112 Z2466 112)⟩,⟨⟨Z625,Z3427,Z625,Z625⟩,⟨(R u91 Z1356 91),Z4164,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1895,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3813,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1492 26),Z2064,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3906,Z858,Z858⟩,Z1534,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z2907,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3990,Z1043,Z1043⟩,Z1639,(R u42 Z2336 42)⟩,⟨⟨(R u91 Z519 91),Z3297,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1191,Z4099,Z1191,Z1191⟩,Z1796,(R u112 Z2487 112)⟩,⟨⟨(R u70 Z676 70),Z3521,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1400 u27 27),(R u70 Z1946 70),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2833,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z919 u27 27),(R Z3930 u53 53),(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1565 91),Z2211⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3097,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4010,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1681 65),Z2394⟩,⟨⟨Z563,Z3318,Z563,Z563⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4128,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1830,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z714 71),Z3633,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1450 u61 61) u157 157),(R u7 Z1978 7),Z2693⟩⟩,⟨⟨⟨Z188,Z2853,Z188,Z188⟩,⟨Z963,Z3946,Z963,Z963⟩,Z1592,Z2269⟩,⟨⟨(R u65 Z408 65),Z3199,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,(R u112 Z2416 112)⟩,⟨⟨(R Z601 u5 5),Z3376,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u26 Z1283 26),Z4152,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z1852,Z2586⟩,⟨⟨(R Z763 u48 48),Z3746,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1479 u125 125),(R Z2033 u48 48),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2887,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,(R Z3970 u53 53),Z998,Z998⟩,Z1622,Z2307⟩,⟨⟨(R (R Z472 u90 90) u106 106),(R (R (R Z3237 u59 59) u61 61) u191 191),(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u71 Z1155 71),Z4080,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1768,(R u112 Z2470 112)⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1370 91) u123 123),Z1905,Z2624⟩,⟨⟨(R u1 Z808 1),Z3823,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,(R u57 (R u42 Z2074 42) 57),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2804,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3914,Z872,Z872⟩,Z1543,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z2911,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3996,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),(R u42 Z2348 42)⟩,⟨⟨Z529,Z3301,Z529,Z529⟩,⟨Z1198,Z4104,Z1198,Z1198⟩,Z1800,(R u57 Z2497 57)⟩,⟨⟨Z686,Z3546,Z686,Z686⟩,(R u91 Z1409 91),(R u70 Z1951 70),Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3934,Z928,Z928⟩,Z1570,(R Z2220 u123 123)⟩,⟨⟨(R u1 Z376 1),(R (R Z3101 u122 122) u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1687,Z2399⟩,⟨⟨Z574,Z3323,Z574,Z574⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4133,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1835,Z2548⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z1993 71),Z2697⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2857,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z3954,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2278⟩,⟨⟨Z417,(R (R Z3206 u122 122) u125 125),Z417,Z417⟩,⟨(R u7 Z1127 7),Z4036,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1742,Z2421⟩,⟨⟨Z609,Z3384,Z609,Z609⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),Z4156,(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩,Z1880,(R Z2592 u122 122)⟩,⟨⟨(R u112 Z775 112),Z3753,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1483,(R u112 Z2042 112),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2891,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3974,Z1002,Z1002⟩,Z1626,Z2315⟩,⟨⟨Z481,Z3257,Z481,Z481⟩,⟨Z1167,(R Z4085 u53 53),Z1167,Z1167⟩,Z1773,(R u112 Z2474 112)⟩,⟨⟨(R u6 Z647 6),Z3472,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1374 91) u123 123),(R u6 Z1915 6),Z2632⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R u57 Z2081 57),Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2790,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z3899,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1522,(R u121 Z2107 121)⟩,⟨⟨(R u7 Z292 7),Z2897,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3979,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1632,(R Z2325 u125 125)⟩,⟨⟨(R u91 Z503 91),(R (R Z3263 u123 123) u125 125),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1176,Z4090,Z1176,Z1176⟩,Z1780,(R u112 Z2479 112)⟩,⟨⟨(R u70 Z661 70),Z3498,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1389 26),(R u6 Z1924 6),Z2643⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2813,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z895 u90 90),Z3921,(R Z895 u90 90),(R Z895 u90 90)⟩,(R Z1557 u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4003,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1658 1),Z2363⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R u112 Z3306 112),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1210,Z4110,Z1210,Z1210⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z697 7),Z3606,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,(R u7 Z1967 7),Z2686⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2843,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3939,Z937,Z937⟩,Z1576,(R u112 Z2256 112)⟩,⟨⟨(R u1 Z386 1),Z3178,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4022,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1699,(R u112 Z2409 112)⟩,⟨⟨Z579,Z3351,Z579,Z579⟩,⟨(R u26 Z1271 26),Z4138,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1842,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z732 71),Z3663,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,(R u71 Z2002 71),Z2730⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2869,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3961,Z987,Z987⟩,Z1615,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3211,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u71 Z1142 71),(R Z4043 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1748,Z2434⟩,⟨⟨Z618,Z3422,Z618,Z618⟩,⟨(R u91 Z1351 91),(R Z4161 u53 53),(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z1889,Z2610⟩,⟨⟨Z786,Z3774,Z786,Z786⟩,(R u26 Z1488 26),(R u112 Z2051 112),Z2767⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2794,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3903,Z849,Z849⟩,(R Z1530 u90 90),(R u42 Z2124 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2903,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,Z1636,Z2329⟩,⟨⟨(R u91 Z510 91),Z3294,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1186,Z4096,Z1186,Z1186⟩,Z1789,(R u112 Z2484 112)⟩,⟨⟨(R u70 Z670 70),Z3506,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,(R u70 Z1940 70),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2824,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3927,Z902,Z902⟩,Z1562,Z2201⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3052,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4007,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),(R Z2380 u106 106)⟩,⟨⟨Z559,(R u112 Z3310 112),Z559,Z559⟩,⟨Z1215,Z4125,Z1215,Z1215⟩,Z1827,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z704 7),Z3611,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,(R u7 Z1974 7),Z2690⟩⟩,⟨⟨⟨Z163,Z2847,Z163,Z163⟩,⟨Z951,Z3943,Z951,Z951⟩,Z1587,(R u112 Z2266 112)⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),(R Z4027 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u42 Z1707 42),(R u112 Z2413 112)⟩,⟨⟨Z593,Z3372,Z593,Z593⟩,⟨(R u26 Z1277 26),Z4149,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1849,Z2579⟩,⟨⟨Z745,Z3691,Z745,Z745⟩,(R Z1476 u125 125),Z2011,Z2739⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z991,Z3967,Z991,Z991⟩,Z1619,Z2303⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1754,(R u112 Z2467 112)⟩,⟨⟨(R Z627 u69 69),Z3441,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1359 91),Z4165,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R Z1900 u69 69),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z800 1),Z3816,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u26 Z1493 26),(R u57 (R u42 Z2067 42) 57),(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z860 26),Z3911,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1536,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z2908,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3991,Z1045,Z1045⟩,Z1640,Z2337⟩,⟨⟨Z522,(R u112 Z3298 112),Z522,Z522⟩,⟨Z1193,Z4100,Z1193,Z1193⟩,Z1797,Z2488⟩,⟨⟨(R u70 Z677 70),Z3522,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1406 91),(R u70 Z1947 70),Z2678⟩⟩,⟨⟨⟨Z88,Z2834,Z88,Z88⟩,⟨(R Z924 u27 27),Z3931,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1566 91),Z2214⟩,⟨⟨Z368,Z3098,Z368,Z368⟩,⟨(R u70 Z1086 70),Z4011,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1682 65),Z2395⟩,⟨⟨Z569,Z3319,Z569,Z569⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4129,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1831,Z2537⟩,⟨⟨(R u71 Z717 71),Z3635,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1451 u61 61) u157 157),(R Z1979 u167 167),Z2694⟩⟩,⟨⟨⟨Z189,Z2854,Z189,Z189⟩,⟨(R (R Z973 u52 52) u148 148),Z3951,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1595,(R Z2273 u106 106)⟩,⟨⟨(R u65 Z409 65),Z3200,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1122 7),Z4031,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,(R u112 Z2418 112)⟩,⟨⟨(R Z602 u5 5),Z3378,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u26 Z1286 26),(R Z4153 u53 53),(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R (R Z1875 u5 5) u53 53),(R Z2588 u122 122)⟩,⟨⟨(R u112 Z769 112),Z3749,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1480 u125 125),(R Z2035 u48 48),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2888,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z3971,Z999,Z999⟩,Z1623,Z2309⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3245,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u71 Z1156 71),Z4081,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1769,(R u112 Z2471 112)⟩,⟨⟨(R u6 Z641 6),Z3469,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1371 91) u123 123),(R u6 Z1909 6),Z2626⟩,⟨⟨(R u1 Z811 1),Z3824,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u26 Z1499 26),(R u57 Z2076 57),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3915,Z875,Z875⟩,Z1544,Z2170⟩,⟨⟨(R u71 Z312 71),(R u57 Z2926 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3997,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),(R Z2353 u48 48)⟩,⟨⟨Z530,(R u112 Z3302 112),Z530,Z530⟩,⟨Z1200,Z4106,Z1200,Z1200⟩,Z1803,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z688 7),Z3550,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1410 91),Z1952,Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2838,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3935,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1571 91),(R Z2221 u123 123)⟩,⟨⟨(R u1 Z379 1),(R (R Z3102 u122 122) u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4015,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,Z2401⟩,⟨⟨Z575,Z3324,Z575,Z575⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4134,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1836,Z2551⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1455,(R u71 Z1994 71),Z2698⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2858,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z3955,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2280⟩,⟨⟨Z421,(R (R Z3207 u122 122) u125 125),Z421,Z421⟩,⟨(R u7 Z1129 7),Z4038,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1743 u106 106),Z2422⟩,⟨⟨Z610,Z3385,Z610,Z610⟩,⟨(R (R (R u26 Z1294 26) u58 58) u154 154),Z4157,(R (R (R u26 Z1294 26) u58 58) u154 154),(R (R (R u26 Z1294 26) u58 58) u154 154)⟩,Z1881,(R Z2593 u122 122)⟩,⟨⟨Z777,Z3754,Z777,Z777⟩,Z1484,Z2043,Z2753⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2892,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3975,Z1003,Z1003⟩,Z1627,Z2317⟩,⟨⟨Z487,(R (R Z3258 u123 123) u125 125),Z487,Z487⟩,⟨Z1168,Z4086,Z1168,Z1168⟩,Z1774,(R u112 Z2475 112)⟩,⟨⟨(R u6 Z648 6),Z3475,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u6 Z1918 6),Z2636⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R u57 Z2083 57),Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2791,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3900,Z840,Z840⟩,Z1523,(R u121 Z2109 121)⟩,⟨⟨(R u7 Z295 7),Z2898,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z3980,Z1032,Z1032⟩,Z1633,(R Z2326 u125 125)⟩,⟨⟨Z504,Z3291,Z504,Z504⟩,⟨Z1178,Z4092,Z1178,Z1178⟩,Z1783,(R u112 Z2480 112)⟩,⟨⟨(R u70 Z664 70),Z3500,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1390 26),(R u6 Z1925 6),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2814,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z896 u90 90),Z3922,(R Z896 u90 90),(R Z896 u90 90)⟩,(R Z1559 u27 27),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4004,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1661 u161 161),Z2365⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u112 Z3307 112),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1212,Z4111,Z1212,Z1212⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z700 7),Z3608,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,(R u7 Z1968 7),Z2687⟩⟩,⟨⟨⟨Z141,Z2844,Z141,Z141⟩,⟨(R u91 Z939 91),Z3940,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1578 91),Z2257⟩,⟨⟨(R Z391 u137 137),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1103 70),Z4023,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u42 Z1701 42),(R u112 Z2410 112)⟩,⟨⟨Z580,Z3352,Z580,Z580⟩,⟨(R u26 Z1272 26),Z4139,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1846,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z735,Z3670,Z735,Z735⟩,Z1462,(R u71 Z2003 71),Z2733⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3962,Z988,Z988⟩,Z1616,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u26 Z433 26),Z3231,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1749,(R u112 Z2462 112)⟩,⟨⟨Z619,Z3424,Z619,Z619⟩,⟨(R u91 Z1353 91),Z4162,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1890,Z2613⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,Z1490,(R u112 Z2054 112),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2796,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z854 26),Z3904,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1532 u90 90),(R u42 Z2126 42)⟩,⟨⟨(R u71 Z301 71),Z2904,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,Z1637,(R u42 Z2334 42)⟩,⟨⟨(R u91 Z512 91),Z3295,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1187,(R Z4097 u53 53),Z1187,Z1187⟩,Z1794,(R u112 Z2485 112)⟩,⟨⟨(R u70 Z673 70),Z3517,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,(R u70 Z1941 70),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2829 u53 53),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3928,Z905,Z905⟩,Z1563,Z2207⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3095,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4008,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),Z2382⟩,⟨⟨Z560,Z3312,Z560,Z560⟩,⟨Z1216,Z4126,Z1216,Z1216⟩,Z1828,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z706 7),Z3613,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,(R u7 Z1976 7),Z2691⟩⟩,⟨⟨⟨Z164,Z2849,Z164,Z164⟩,⟨Z952,Z3944,Z952,Z952⟩,Z1589,(R u112 Z2267 112)⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u42 Z1710 42),(R u112 Z2414 112)⟩,⟨⟨Z596,Z3373,Z596,Z596⟩,⟨(R u26 Z1280 26),Z4150,(R u26 Z1280 26),(R u26 Z1280 26)⟩,Z1850,Z2580⟩,⟨⟨Z751,Z3696,Z751,Z751⟩,(R Z1477 u125 125),Z2017,Z2742⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z3968,Z992,Z992⟩,Z1620,Z2304⟩,⟨⟨Z448,(R (R (R Z3235 u61 61) u64 64) u191 191),Z448,Z448⟩,⟨(R u71 Z1152 71),Z4077,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1760,(R u112 Z2468 112)⟩,⟨⟨(R Z628 u69 69),Z3443,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1360 91),Z4166,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R Z1901 u69 69),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3817,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1494 26),(R u57 (R u42 Z2070 42) 57),(R Z2777 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2802,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z863 26),Z3912,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1537,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z2909,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z3992,Z1048,Z1048⟩,(R u1 Z1644 1),Z2339⟩,⟨⟨Z527,Z3299,Z527,Z527⟩,⟨Z1194,Z4101,Z1194,Z1194⟩,Z1798,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z679 70),Z3524,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1407 91),(R u70 Z1949 70),Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3932,Z925,Z925⟩,(R u91 Z1567 91),(R Z2217 u123 123)⟩,⟨⟨(R u1 Z370 1),(R (R Z3099 u122 122) u123 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1684 65),Z2396⟩,⟨⟨Z570,Z3320,Z570,Z570⟩,⟨(R u57 Z1234 57),Z4130,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1832,Z2541⟩,⟨⟨(R u71 Z720 71),Z3637,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z1988 71),Z2695⟩⟩,⟨⟨⟨Z190,Z2855,Z190,Z190⟩,⟨(R (R Z974 u52 52) u148 148),Z3952,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1601,Z2276⟩,⟨⟨(R u65 Z411 65),Z3204,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,Z2419⟩,⟨⟨(R Z604 u5 5),Z3380,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z4154,(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩,(R (R Z1876 u5 5) u53 53),(R Z2589 u122 122)⟩,⟨⟨Z771,Z3750,Z771,Z771⟩,Z1481,Z2038,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2889,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3972,Z1000,Z1000⟩,Z1624,Z2311⟩,⟨⟨Z474,Z3246,Z474,Z474⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,Z1771,(R u112 Z2472 112)⟩,⟨⟨(R u6 Z642 6),Z3470,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1372 91) u123 123),(R u6 Z1912 6),Z2627⟩,⟨⟨(R Z814 u145 145),Z3825,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u26 Z1500 26),(R u57 Z2078 57),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3916,Z878,Z878⟩,Z1549,Z2181⟩,⟨⟨(R u71 Z313 71),(R u57 Z2927 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z3998,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),(R u112 Z2357 112)⟩,⟨⟨Z532,Z3303,Z532,Z532⟩,⟨Z1202,Z4107,Z1202,Z1202⟩,Z1806,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z691 7),Z3583,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1411 91),Z1958,Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2839,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3936,Z931,Z931⟩,(R u91 Z1572 91),(R Z2222 u123 123)⟩,⟨⟨(R u1 Z382 1),(R Z3103 u123 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),Z4018,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u42 Z1695 42),(R Z2404 u48 48)⟩,⟨⟨Z576,Z3325,Z576,Z576⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4135 u53 53),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1837,Z2560⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,(R u71 Z1997 71),Z2699⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2859,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z981,Z3956,Z981,Z981⟩,(R (R Z1612 u64 64) u160 160),Z2283⟩,⟨⟨(R u26 Z424 26),(R Z3208 u125 125),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1744 u106 106),Z2424⟩,⟨⟨Z612,Z3386,Z612,Z612⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),(R Z4158 u53 53),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩,Z1883,Z2594⟩,⟨⟨(R u112 Z778 112),Z3756,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1485,(R u112 Z2045 112),Z2764⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2893,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3976,Z1004,Z1004⟩,Z1628,Z2320⟩,⟨⟨(R Z495 u27 27),(R (R Z3259 u123 123) u125 125),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1170,Z4087,Z1170,Z1170⟩,Z1775,(R u112 Z2476 112)⟩,⟨⟨(R u6 Z650 6),Z3488,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1386 26),(R u6 Z1920 6),Z2639⟩,⟨⟨(R u65 Z832 65),Z3896,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1511,(R u121 Z2102 121),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3901,Z845,Z845⟩,(R Z1528 u90 90),(R Z2112 u106 106)⟩,⟨⟨(R u7 Z296 7),Z2901,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,Z3981,Z1034,Z1034⟩,Z1634,(R Z2327 u125 125)⟩,⟨⟨(R u91 Z506 91),Z3292,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1181,Z4093,Z1181,Z1181⟩,Z1784,(R u112 Z2482 112)⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1391 26),(R u70 Z1935 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2815,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z897 u90 90),Z3925,(R Z897 u90 90),(R Z897 u90 90)⟩,(R Z1560 u27 27),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2944 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),(R Z4005 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R u112 Z2369 112)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3308,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1213,Z4112,Z1213,Z1213⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z701 7),Z3609,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u90 90),(R u7 Z1971 7),Z2688⟩⟩,⟨⟨⟨Z161,Z2845,Z161,Z161⟩,⟨(R u91 Z942 91),Z3941,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1579 91),Z2258⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4025,Z1105,Z1105⟩,(R u42 Z1704 42),(R u112 Z2411 112)⟩,⟨⟨Z590,Z3353,Z590,Z590⟩,⟨(R u26 Z1274 26),Z4147,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1847,Z2568⟩,⟨⟨Z739,Z3689,Z739,Z739⟩,Z1468,(R u71 Z2004 71),Z2736⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z3965,Z989,Z989⟩,Z1617,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u42 Z434 42),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1751,(R u112 Z2464 112)⟩,⟨⟨Z622,Z3425,Z622,Z622⟩,⟨(R u91 Z1354 91),Z4163,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z1892,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3811,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2060,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z856 26),Z3905,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1533 u90 90),(R u42 Z2135 42)⟩,⟨⟨(R u71 Z302 71),Z2906,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z3989,Z1041,Z1041⟩,Z1638,(R u42 Z2335 42)⟩,⟨⟨(R u91 Z516 91),(R u112 Z3296 112),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1189,Z4098,Z1189,Z1189⟩,Z1795,(R u112 Z2486 112)⟩,⟨⟨(R u70 Z674 70),Z3519,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,(R u70 Z1944 70),Z2676⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2832 u53 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,(R Z3929 u53 53),Z911,Z911⟩,Z1564,Z2209⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3096,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4009,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),Z2393⟩,⟨⟨Z561,Z3317,Z561,Z561⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z4127 u53 53),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1829,(R u121 Z2531 121)⟩,⟨⟨(R Z709 u143 143),Z3632,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1449 u157 157),(R u7 Z1977 7),Z2692⟩⟩,⟨⟨⟨Z187,Z2850,Z187,Z187⟩,⟨Z954,Z3945,Z954,Z954⟩,Z1590,(R u112 Z2268 112)⟩,⟨⟨(R u65 Z405 65),Z3198,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1716,(R u112 Z2415 112)⟩,⟨⟨Z599,Z3375,Z599,Z599⟩,⟨(R u26 Z1281 26),Z4151,(R u26 Z1281 26),(R u26 Z1281 26)⟩,Z1851,Z2583⟩,⟨⟨(R Z761 u48 48),Z3743,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1478 u125 125),Z2023,Z2745⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2886,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,(R Z3969 u53 53),Z994,Z994⟩,Z1621,Z2306⟩,⟨⟨(R (R Z471 u90 90) u106 106),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1763,(R u112 Z2469 112)⟩,⟨⟨Z633,Z3445,Z633,Z633⟩,⟨(R u91 Z1365 91),Z4167,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R Z1902 u69 69),Z2623⟩,⟨⟨(R u1 Z806 1),Z3818,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u57 (R u42 Z2072 42) 57),(R Z2778 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3913,Z868,Z868⟩,Z1538,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),Z2910,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3995,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),(R u42 Z2346 42)⟩,⟨⟨Z528,(R u112 Z3300 112),Z528,Z528⟩,⟨Z1196,Z4103,Z1196,Z1196⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨Z682,Z3545,Z682,Z682⟩,(R u91 Z1408 91),(R u70 Z1950 70),Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2836,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z926 91),Z3933,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1569,(R Z2219 u123 123)⟩,⟨⟨(R u1 Z373 1),(R (R Z3100 u122 122) u123 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1685 65),Z2398⟩,⟨⟨Z572,Z3321,Z572,Z572⟩,⟨(R u57 Z1235 57),Z4131,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1833,Z2547⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z1991 71),Z2696⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2856,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z3953,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2277⟩,⟨⟨(R u65 Z412 65),(R (R Z3205 u122 122) u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1126 7),Z4035,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1741 u106 106),Z2420⟩,⟨⟨Z607,Z3382,Z607,Z607⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),Z4155,(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩,Z1879,(R Z2591 u122 122)⟩,⟨⟨(R u112 Z772 112),Z3752,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u26 Z1482 26),(R u112 Z2039 112),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2890,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3973,Z1001,Z1001⟩,Z1625,Z2313⟩,⟨⟨Z478,Z3247,Z478,Z478⟩,⟨Z1163,Z4084,Z1163,Z1163⟩,Z1772,(R u112 Z2473 112)⟩,⟨⟨(R u6 Z644 6),Z3471,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1373 91) u123 123),(R u6 Z1914 6),Z2630⟩,⟨⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,(R u57 Z2080 57),Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2811,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3919,Z884,Z884⟩,Z1550,Z2185⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2928 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z4001,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),(R u112 Z2358 112)⟩,⟨⟨Z538,(R u112 Z3304 112),Z538,Z538⟩,⟨Z1204,(R Z4108 u53 53),Z1204,Z1204⟩,Z1812,(R Z2511 u53 53)⟩,⟨⟨(R u7 Z694 7),Z3585,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,(R u7 Z1962 7),Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z933 91),Z3937,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1573 91),(R u112 Z2254 112)⟩,⟨⟨(R u1 Z383 1),(R Z3104 u122 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z4019,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,(R Z2406 u48 48)⟩,⟨⟨Z577,Z3327,Z577,Z577⟩,⟨(R u121 Z1260 121),Z4136,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1839,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R u71 Z1999 71),Z2727⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2862,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z984,Z3959,Z984,Z984⟩,(R (R Z1613 u64 64) u160 160),Z2289⟩,⟨⟨(R u42 Z425 42),(R (R Z3209 u122 122) u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R Z1132 u151 151),Z4041,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1745 u106 106),Z2425⟩,⟨⟨Z613,Z3388,Z613,Z613⟩,⟨(R u91 Z1349 91),(R Z4159 u53 53),(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z1884,Z2606⟩,⟨⟨(R u112 Z781 112),Z3757,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u26 Z1486 26),(R u112 Z2048 112),Z2765⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2895,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3977,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1629,(R Z2323 u125 125)⟩,⟨⟨(R Z500 u27 27),(R (R Z3260 u123 123) u125 125),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1172,Z4088,Z1172,Z1172⟩,Z1777,(R u112 Z2477 112)⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1387 26),(R u6 Z1921 6),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z834 65),Z3897,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,(R u121 Z2104 121),Z2787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313934 ok2313934)
