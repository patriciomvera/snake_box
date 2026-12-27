import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (lf 548883) (lf 139100906021037) (lf 129757741613220) (lf 13422862408)) (node (lf 1812111379) (lf 127008023109831) (lf 7449960527) (lf 15435874321)) (node (lf 14832345243) (lf 13893198023) (lf 3227907) (lf 139651399532616)) (node (lf 58827831861283) (lf 14832853195) (lf 3440987) (lf 58827831861283))) (node (node (lf 1220741) (lf 140200551866527) (lf 128108608659657) (lf 17046683653)) (node (lf 99516339658901) (lf 8560262142083443769540) (lf 1144045712696983758) (lf 14630977626)) (node (lf 10671579287) (lf 1745091) (lf 3260687) (lf 125358956118106)) (node (lf 15906218155) (lf 1135028616360984732) (lf 3457383) (lf 15906218155))) (node (node (lf 630801) (lf 13624729795) (lf 130857723322538) (lf 14630469639)) (node (lf 84122774184073) (lf 129206509461699) (lf 2072701) (lf 2031796)) (node (lf 11208532131) (lf 14832803989) (lf 3391803) (lf 138554169589866)) (node (lf 3959840787) (lf 140202699579551) (lf 3424627) (lf 3959840787))) (node (node (lf 1695889) (lf 125908377215173) (lf 68726792429645) (lf 1474577)) (node (lf 102814874558611) (lf 15906513101) (lf 1720444884026638398) (lf 117660227125306)) (node (lf 6912598055) (lf 999917878962077846) (lf 3195211) (lf 6912598055)) (node (lf 105016045559963) (lf 6778806307) (lf 3408255) (lf 105016045559963)))) (node (node (node (lf 1335431) (lf 851282596235411612) (lf 1612349146651181094) (lf 14362386518)) (node (lf 10134659219) (lf 1646665) (lf 7449927727) (lf 2031633)) (node (lf 12684861589) (lf 16040714439) (lf 3449251) (lf 126458065109076)) (node (lf 102816082649251) (lf 14967070875) (lf 3440993) (lf 102816082649251))) (node (node (lf 188423) (lf 1144019321196232862) (lf 128108541542600) (lf 1245191)) (node (lf 7822122132367603810436) (lf 8560262142083443769480) (lf 1144045712428351662) (lf 2031768)) (node (lf 14966579351) (lf 1761427) (lf 3211543) (lf 138553095848026)) (node (lf 1433647) (lf 8523604059) (lf 3441003) (lf 1433647))) (node (node (lf 1679505) (lf 46734143692867) (lf 7315742821) (lf 15435874311)) (node (lf 972865490711134356) (lf 1053955576194228418) (lf 208915598770236) (lf 13423263816)) (node (lf 1351717) (lf 52232641372183) (lf 3178821) (lf 139654889193596)) (node (lf 103366241058964) (lf 1144036915530023070) (lf 3449251) (lf 103366241058964))) (node (node (lf 1433759) (lf 8412670172895966150788) (lf 139104127639757) (lf 12482723857)) (node (lf 120409073868947) (lf 8707854109071898132676) (lf 17114587327) (lf 128655343566906)) (node (lf 127005875298467) (lf 136903762043033) (lf 3375445) (lf 127005875298467)) (node (lf 104466222637210) (lf 1876069) (lf 3539327) (lf 104466222637210)))) (node (node (node (lf 1597603) (lf 4228341807) (lf 131407277777063) (lf 15435874309)) (node (lf 1237139) (lf 1477224663142154248) (lf 69826438291503) (lf 17046683665)) (node (lf 2214846491) (lf 663631) (lf 3383707) (lf 139652204838996)) (node (lf 837765199746654370) (lf 139103053766861) (lf 3375461) (lf 837765199746654370))) (node (node (lf 1237127) (lf 1597507) (lf 61030211084363) (lf 1491079)) (node (lf 100615582834835) (lf 58829979639883) (lf 202317522370640) (lf 12483723322)) (node (lf 270367) (lf 1744981) (lf 3277083) (lf 16644866148)) (node (lf 11142328850567594852390) (lf 6376054815) (lf 3408241) (lf 11142328850567594852390))) (node (node (lf 918828892453732484) (lf 55531042054213) (lf 68726792478821) (lf 2031623)) (node (lf 1269787) (lf 7315497035) (lf 16980484285) (lf 15302312036)) (node (lf 125905692565667) (lf 188022327394326) (lf 3211591) (lf 125905692565667)) (node (lf 12282282134) (lf 193520355377184) (lf 3391869) (lf 12282282134))) (node (node (lf 1187857) (lf 56630687948871) (lf 1135037413930598604) (lf 14227767313)) (node (lf 1946378261) (lf 6375989323) (lf 17047716088) (lf 116561655005256)) (node (lf 1035927981531652230) (lf 136903761928345) (lf 3490133) (lf 1035927981531652230)) (node (lf 1548349) (lf 1603340847750348836) (lf 1245189) (lf 1548349)))) (node (node (node (lf 172037) (lf 105015911309487) (lf 127558852591782) (lf 2031621)) (node (lf 1243008891726479364) (lf 128107132035269) (lf 140203773485263) (lf 12483493946)) (node (lf 6375858207) (lf 114912791167120) (lf 3326221) (lf 128657222615126)) (node (lf 7315365933) (lf 1135028616763703500) (lf 3506533) (lf 7315365933))) (node (node (lf 684626317392527492) (lf 5033746499) (lf 13355938164155175485482) (lf 13422878792)) (node (lf 118209782210711) (lf 120410416455883) (lf 811059) (lf 14631207002)) (node (lf 88521156264080) (lf 186922681532436) (lf 3457325) (lf 16644882534)) (node (lf 12819226791) (lf 140202699612375) (lf 3506545) (lf 12819226791))) (node (node (lf 647199) (lf 125907571876035) (lf 7315693645) (lf 17046683655)) (node (lf 50031738740763) (lf 13758980293) (lf 210015244632158) (lf 16912924796)) (node (lf 1026915284114751620) (lf 14564384919) (lf 3424585) (lf 1026915284114751620)) (node (lf 34638576115739) (lf 23622975520) (lf 3506557) (lf 34638576115739))) (node (node (lf 1187977) (lf 127007486189767) (lf 1135037413527748780) (lf 14630469649)) (node (lf 4093878293) (lf 14027448523) (lf 3162371) (lf 126457259802696)) (node (lf 1400875) (lf 190221820584010) (lf 3473751) (lf 1400875)) (node (lf 8389107757) (lf 130307497435301) (lf 1491077) (lf 8389107757))))) (node (node (node (node (lf 548899) (lf 139100906021021) (lf 1892455) (lf 14227767301)) (node (lf 1812127763) (lf 7896134315035445444742) (lf 7449960495) (lf 15436226662)) (node (lf 10805813397) (lf 14966972619) (lf 3326211) (lf 117661971955796)) (node (lf 102815948431523) (lf 14832853147) (lf 3490139) (lf 102815948431523))) (node (node (lf 1351813) (lf 140200551833775) (lf 136904835915977) (lf 17046741118)) (node (lf 117108525703317) (lf 7969930299079227113608) (lf 1144045712696983726) (lf 15302066276)) (node (lf 12819095707) (lf 1745043) (lf 3326223) (lf 126458467762266)) (node (lf 12684992677) (lf 1826911) (lf 3506535) (lf 12684992677))) (node (node (lf 9887797121271134814212) (lf 1630403) (lf 129758144315562) (lf 14630838362)) (node (lf 119307280507029) (lf 129207314800843) (lf 25502392428) (lf 16912908412)) (node (lf 11476967587) (lf 121510330671253) (lf 3350935) (lf 139653681234026)) (node (lf 12617949348) (lf 1144036915530088654) (lf 3473779) (lf 12617949348))) (node (node (lf 1302663) (lf 125908377247941) (lf 139104127639781) (lf 1474705)) (node (lf 120409073885339) (lf 14832738501) (lf 1720444884026638398) (lf 119859250413626)) (node (lf 56628003266595) (lf 136903762043093) (lf 3244363) (lf 56628003266595)) (node (lf 103916399583387) (lf 7181492323) (lf 3441023) (lf 103916399583387)))) (node (node (node (lf 1597575) (lf 1135011022429847708) (lf 1612345298024710182) (lf 14630821978)) (node (lf 10403094675) (lf 44535120453701) (lf 8523735119) (lf 2031761)) (node (lf 14832345237) (lf 16040845519) (lf 3482023) (lf 128657088397396)) (node (lf 129204361715875) (lf 14698504347) (lf 3473761) (lf 129204361715875))) (node (node (lf 319495) (lf 1144019320927797406) (lf 136355080093896) (lf 1474567)) (node (lf 7822230220957683957892) (lf 8560262142083443753096) (lf 7449976913) (lf 16912679036)) (node (lf 14966841503) (lf 1794243) (lf 3227927) (lf 139652607492186)) (node (lf 3154468903) (lf 6376087583) (lf 3457387) (lf 3154468903))) (node (node (lf 1417373) (lf 46734412128323) (lf 8389501035) (lf 15436144742)) (node (lf 972861642219094152) (lf 1053962173263995074) (lf 208915598770236) (lf 14228570196)) (node (lf 6778298403) (lf 188022797295686) (lf 3195205) (lf 6778298403)) (node (lf 105015642742935) (lf 1144036915261587614) (lf 3187075) (lf 105015642742935))) (node (node (lf 1695903) (lf 1630279) (lf 139104127639725) (lf 12483436602)) (node (lf 837756402579759250) (lf 1695823) (lf 140203773386943) (lf 16644522042)) (node (lf 127005875364007) (lf 136903762026697) (lf 3391829) (lf 127005875364007)) (node (lf 855787295844155546) (lf 1603340847750594628) (lf 1105925) (lf 855787295844155546)))) (node (node (node (lf 873787397950718084) (lf 8523341883) (lf 128108608413863) (lf 15436128358)) (node (lf 1269907) (lf 1477224663142137864) (lf 140203773485287) (lf 17046839422)) (node (lf 2214846487) (lf 663629) (lf 3178765) (lf 119861129461846)) (node (lf 1053937981860438178) (lf 139103053766813) (lf 3391845) (lf 1053937981860438178))) (node (node (lf 1368199) (lf 4765294659) (lf 59930564976683) (lf 12482723847)) (node (lf 100615985504407) (lf 58829979607107) (lf 202317522370640) (lf 13423247432)) (node (lf 270365) (lf 22817710148) (lf 3408169) (lf 138553766936676)) (node (lf 11745452199) (lf 69825364451415) (lf 3441009) (lf 11745452199))) (node (node (lf 253969) (lf 55531042086981) (lf 59930565189709) (lf 2031751)) (node (lf 32437539397651) (lf 5436448837) (lf 16980353213) (lf 15436529766)) (node (lf 125906229436579) (lf 1540282755446259734) (lf 3342663) (lf 125906229436579)) (node (lf 104465886920854) (lf 23623090208) (lf 3416479) (lf 104465886920854))) (node (node (lf 139273) (lf 98530627489893313900199942) (lf 1135037413930598572) (lf 14228267092)) (node (lf 4093878299) (lf 7449731147) (lf 2081020) (lf 117661166649416)) (node (lf 319525) (lf 1117012018962530504) (lf 3359063) (lf 319525)) (node (lf 4094124077) (lf 130307766132933) (lf 1474565) (lf 4094124077)))) (node (node (node (lf 303109) (lf 105015911309471) (lf 1071984270166769830) (lf 2031749)) (node (lf 99516071190675) (lf 128107668906181) (lf 140203773485231) (lf 13423018056)) (node (lf 10805829783) (lf 114912656949392) (lf 3162383) (lf 16644751446)) (node (lf 11068532865973856059428) (lf 995415378645057692) (lf 3359079) (lf 11068532865973856059428))) (node (node (lf 900799099506311300) (lf 13356277955) (lf 131407546245323) (lf 14228185172)) (node (lf 7895918115861830975622) (lf 129206509478091) (lf 24831082546) (lf 15302295652)) (node (lf 1335331) (lf 14832836821) (lf 3440943) (lf 138553901154406)) (node (lf 16040452263) (lf 140202699612367) (lf 3539313) (lf 16040452263))) (node (node (lf 9961593105864873607174) (lf 125907840311491) (lf 7315693613) (lf 17046757502)) (node (lf 50031738707987) (lf 14832738507) (lf 210015244632126) (lf 17047142526)) (node (lf 1026919682631049348) (lf 14967038103) (lf 3457353) (lf 1026919682631049348)) (node (lf 11584834534455804051498) (lf 6913040483) (lf 3539325) (lf 11584834534455804051498))) (node (node (lf 1319057) (lf 127008023060679) (lf 1957999) (lf 14630920282)) (node (lf 10805813403) (lf 14027448519) (lf 3187075) (lf 128656283091016)) (node (lf 58827831877675) (lf 190221820583962) (lf 3490135) (lf 58827831877675)) (node (lf 103916399665325) (lf 129757943210180) (lf 12482723845) (lf 103916399665325))))) (node (node (node (node (lf 9518817198302440767492) (lf 139100905971885) (lf 61029808136231) (lf 14228168788)) (node (lf 3422740499) (lf 8486466154191170060422) (lf 8523735143) (lf 15704342545)) (node (lf 12684894365) (lf 16040714443) (lf 3350935) (lf 119860995244116)) (node (lf 129204227498147) (lf 121510733373595) (lf 3375457) (lf 129204227498147))) (node (node (lf 1613957) (lf 140200551833759) (lf 136904835899593) (lf 1187847)) (node (lf 117110136316053) (lf 8560226109437932765320) (lf 1076488969238724782) (lf 15436284006)) (node (lf 14966579355) (lf 1794263) (lf 3178773) (lf 128657491050586)) (node (lf 15906218149) (lf 6376087639) (lf 3359083) (lf 15906218149))) (node (node (lf 1286289) (lf 1663171) (lf 130857655943338) (lf 15301640199)) (node (lf 720660063086346376) (lf 129207314768067) (lf 208915598770236) (lf 17047126142)) (node (lf 11476983971) (lf 990910679573102740) (lf 3522881) (lf 16913465468)) (node (lf 12617949332) (lf 1004422578034032798) (lf 3506547) (lf 12617949332))) (node (node (lf 1433735) (lf 7822338331541218279556) (lf 130307900350669) (lf 1490961)) (node (lf 102815008776339) (lf 15906480325) (lf 17114718431) (lf 125356808634426)) (node (lf 100617059360931) (lf 136903762043081) (lf 3260747) (lf 100617059360931)) (node (lf 105015911211163) (lf 6913024067) (lf 3473791) (lf 105015911211163)))) (node (node (node (lf 1335443) (lf 1135011022027194524) (lf 1612349146650951718) (lf 15301640197)) (node (lf 1220755) (lf 1477224663142154308) (lf 8523735087) (lf 16912449553)) (node (lf 14832607389) (lf 8781650092566125297862) (lf 3514795) (lf 16644735060)) (node (lf 129205167055019) (lf 999920078253801626) (lf 3490145) (lf 129205167055019))) (node (node (lf 581639) (lf 499745) (lf 136355080077512) (lf 1474695)) (node (lf 1237015) (lf 1663051) (lf 202317522370640) (lf 17046896766)) (node (lf 8191210140627843104918) (lf 1794195) (lf 3277079) (lf 126459138850916)) (node (lf 4228243495) (lf 6376054863) (lf 3285391) (lf 4228243495))) (node (node (lf 1679517) (lf 55531042021443) (lf 7315742797) (lf 15704342535)) (node (lf 972865490711134344) (lf 1679437) (lf 208915598770236) (lf 14362787926)) (node (lf 6778363941) (lf 1540282755446259734) (lf 3342661) (lf 6778363941)) (node (lf 12752183462) (lf 6376005665) (lf 3219847) (lf 12752183462))) (node (node (lf 1695919) (lf 56630687899719) (lf 139104127590605) (lf 13422362641)) (node (lf 981871590655615122) (lf 5436465227) (lf 140203706269886) (lf 138550948364346)) (node (lf 819750800901554310) (lf 119311307448473) (lf 3424597) (lf 819750800901554310)) (node (lf 103366643761306) (lf 1603340847750594596) (lf 1187845) (lf 103366643761306)))) (node (node (node (lf 1089541) (lf 8523341871) (lf 130857454854342) (lf 15704342533)) (node (lf 1220629) (lf 128106595147973) (lf 131407411994831) (lf 1474712)) (node (lf 6375612447) (lf 663625) (lf 3195149) (lf 125358687682646)) (node (lf 1053944579064430763) (lf 139103053717709) (lf 3424613) (lf 1053944579064430763))) (node (node (lf 1630343) (lf 5033730115) (lf 13355938164705535475786) (lf 12483354682)) (node (lf 118209782161559) (lf 12175256455500821782594) (lf 24696963152) (lf 14228553812)) (node (lf 88521290514576) (lf 22817710100) (lf 3424553) (lf 139653278580836)) (node (lf 12819226795) (lf 69825364418591) (lf 3457393) (lf 12819226795))) (node (node (lf 385041) (lf 97926090784102505085681668) (lf 59930565189677) (lf 16912449543)) (node (lf 50031738724379) (lf 7315497029) (lf 139104060407996) (lf 15704965226)) (node (lf 125906229502117) (lf 1540282755446259734) (lf 3375433) (lf 125906229502117)) (node (lf 104465886920854) (lf 193520355377184) (lf 3441021) (lf 104465886920854))) (node (node (lf 270353) (lf 127007083520195) (lf 1067481769849749676) (lf 14362001425)) (node (lf 2214830101) (lf 6375989319) (lf 2081016) (lf 119860189937736)) (node (lf 319497) (lf 977398781112287384) (lf 3408215) (lf 319497)) (node (lf 4094124061) (lf 130307766132901) (lf 1474693) (lf 4094124061)))) (node (node (node (lf 565253) (lf 140200551866551) (lf 130857387475110) (lf 16912449541)) (node (lf 99516339626131) (lf 128106595131529) (lf 140203773452495) (lf 14228324436)) (node (lf 12819112095) (lf 1761493) (lf 3211535) (lf 138552827412566)) (node (lf 11611234469) (lf 1135028616763703452) (lf 3408231) (lf 11611234469))) (node (node (lf 237585) (lf 13624713411) (lf 131407546245291) (lf 14362001415)) (node (lf 7896026202252887867526) (lf 129206375243971) (lf 16712016089) (lf 15436513382)) (node (lf 3422871587) (lf 14564368533) (lf 3457327) (lf 139653412798566)) (node (lf 16040583343) (lf 140202699612319) (lf 3359091) (lf 16040583343))) (node (node (lf 1302673) (lf 117111747322053) (lf 8389501005) (lf 1245201)) (node (lf 10404224882845128286226) (lf 15906480331) (lf 210015244501054) (lf 109963645616186)) (node (lf 1368103) (lf 14430036119) (lf 3490121) (lf 1368103)) (node (lf 11584834534455804051482) (lf 7181475939) (lf 3359103) (lf 11584834534455804051482))) (node (node (lf 1712273) (lf 127007486173379) (lf 7449960551) (lf 15301640209)) (node (lf 10537361557) (lf 14966989007) (lf 3195139) (lf 16644636744)) (node (lf 32438747488291) (lf 190221619118106) (lf 3359067) (lf 32438747488291)) (node (lf 103916399665309) (lf 129757943210148) (lf 12483338298) (lf 103916399665309))))) (node (node (node (node (lf 1204359) (lf 139100905971869) (lf 1612349146651181126) (lf 14362001413)) (node (lf 3422773267) (lf 8486466157489704943750) (lf 7449927759) (lf 15704662122)) (node (lf 14832378013) (lf 14966972615) (lf 3416479) (lf 125358553464916)) (node (lf 129205167038635) (lf 14967070923) (lf 3408225) (lf 129205167038635))) (node (node (lf 73735) (lf 860289795624386718) (lf 136355080093924) (lf 1187975)) (node (lf 117110136348821) (lf 8560262138234951729288) (lf 1144045712696787118) (lf 15704719466)) (node (lf 12819095703) (lf 1761475) (lf 3195157) (lf 16644784218)) (node (lf 15906349229) (lf 6376087631) (lf 3391851) (lf 15906349229))) (node (node (lf 1417361) (lf 1613893) (lf 1941613) (lf 15301927012)) (node (lf 7969714099905612644488) (lf 981897982156300482) (lf 25502392380) (lf 12483739706)) (node (lf 93469629776035) (lf 1761367) (lf 3547567) (lf 17047683198)) (node (lf 12148048020) (lf 1144036915530088606) (lf 3252619) (lf 12148048020))) (node (node (lf 1695879) (lf 8412670170696942895236) (lf 130307900350637) (lf 1491089)) (node (lf 120409073901723) (lf 15906611405) (lf 17114718399) (lf 126456320278586)) (node (lf 127005338427555) (lf 119311441666201) (lf 3342667) (lf 127005338427555)) (node (lf 104466222637226) (lf 6913024035) (lf 3506559) (lf 104466222637226)))) (node (node (node (lf 1597587) (lf 1564735) (lf 13208364209366475784230) (lf 15301910628)) (node (lf 10403111059) (lf 12101424440460528091144) (lf 69826438324327) (lf 16912621692)) (node (lf 8117414157133615939732) (lf 1712209) (lf 3547567) (lf 138552693194836)) (node (lf 129205167022243) (lf 139103053766869) (lf 3514795) (lf 129205167022243))) (node (node (lf 1122439) (lf 175926021685280) (lf 1925227) (lf 1490951)) (node (lf 1252017190627065862) (lf 58829979623499) (lf 24696963180) (lf 1491124)) (node (lf 1318945) (lf 981902380739608722) (lf 3162395) (lf 128658162139236)) (node (lf 7449600047) (lf 8523604055) (lf 3375473) (lf 7449600047))) (node (node (lf 1679533) (lf 46734412161093) (lf 7315742765) (lf 15704580202)) (node (lf 972865490711117960) (lf 5167996997) (lf 16980484317) (lf 14631223386)) (node (lf 99517413499043) (lf 188022797295638) (lf 3162439) (lf 99517413499043)) (node (lf 12752183446) (lf 23623090256) (lf 3375485) (lf 12752183446))) (node (node (lf 927837191354318982) (lf 56630687883331) (lf 139104127590573) (lf 13422960712)) (node (lf 981886983818403986) (lf 5302214727) (lf 17114833145) (lf 139650460008506)) (node (lf 1035923583015338118) (lf 136903762026649) (lf 3473749) (lf 1035923583015338118)) (node (lf 104466155389082) (lf 1603336999258325028) (lf 1187973) (lf 104466155389082)))) (node (node (node (lf 73733) (lf 8523341855) (lf 130857454854310) (lf 15704563818)) (node (lf 46731190509587) (lf 128106595147913) (lf 131407411994799) (lf 1491096)) (node (lf 4228112411) (lf 114912791199888) (lf 3244301) (lf 126458199326806)) (node (lf 1417261) (lf 139103053717661) (lf 3457381) (lf 1417261))) (node (node (lf 1122313) (lf 6644342851) (lf 13355938164705535475754) (lf 13422362631)) (node (lf 118209782145171) (lf 12175328513094859710530) (lf 24696946768) (lf 14362771542)) (node (lf 88521290481808) (lf 186922681532436) (lf 3522857) (lf 128658296356966)) (node (lf 16040452267) (lf 122610245099727) (lf 3482023) (lf 16040452267))) (node (node (lf 647185) (lf 97926681079912863791333380) (lf 8389501029) (lf 16912539772)) (node (lf 50029859659795) (lf 14027432139) (lf 2089087) (lf 2031798)) (node (lf 810742502000967812) (lf 14564384967) (lf 3408201) (lf 810742502000967812)) (node (lf 1531963) (lf 193520355377184) (lf 3473789) (lf 1531963))) (node (node (lf 663569) (lf 118211393167559) (lf 1135037413930401964) (lf 14362484822)) (node (lf 4093911069) (lf 7449862223) (lf 2064632) (lf 125357748158536)) (node (lf 162730271342600) (lf 1794139) (lf 3424599) (lf 162730271342600)) (node (lf 8389107771) (lf 128108474179749) (lf 1490949) (lf 8389107771)))) (node (node (node (lf 1122437) (lf 140200551866543) (lf 136904835916005) (lf 16912523388)) (node (lf 117110136283283) (lf 128107132035209) (lf 140203773452463) (lf 14362542166)) (node (lf 14966595743) (lf 1794261) (lf 3244303) (lf 139652339056726)) (node (lf 12684992683) (lf 1135028616763637916) (lf 3424615) (lf 12684992683))) (node (node (lf 368657) (lf 1614019) (lf 130857723322570) (lf 14362402902)) (node (lf 7896026205551422750854) (lf 129207314784459) (lf 16712007896) (lf 15704948842)) (node (lf 3422904355) (lf 14832804037) (lf 3522863) (lf 16644915306)) (node (lf 3959840803) (lf 140202699579599) (lf 3391859) (lf 3959840803))) (node (node (lf 1433745) (lf 125907840344261) (lf 8389500973) (lf 1245329)) (node (lf 102815008792731) (lf 14027432133) (lf 1720444884026638398) (lf 116560715481146)) (node (lf 6912532515) (lf 122609976533143) (lf 3162443) (lf 6912532515)) (node (lf 105016045559979) (lf 6778806339) (lf 3383707) (lf 105016045559979))) (node (node (lf 1543675923) (lf 127008023044291) (lf 8523735147) (lf 15302008932)) (node (lf 12684861595) (lf 16040730831) (lf 3219847) (lf 138551887888456)) (node (lf 58827831894059) (lf 122610379350219) (lf 3391835) (lf 58827831894059)) (node (lf 139100906021045) (lf 127558718357668) (lf 13422362629) (lf 139100906021045))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcee19d856b0b1a21ac2f786270eea1a3c1c784630ce60fec1fe8247066615a42ef85dd10b211ec24987f690b3216420b47758b1a011402484c10ee921be22b886e8f731ee419948718b9215b2437c2510e9f0ccc3a7856c8ad715ac41c480d895a141e28385b08ad7108c337841f0cfe21ac2c6838f0ce60944199856b0ba6161c27785958d260ebc40b433b8b1a1a1c19d841f084619fc33783dd089216541c787d90ce5165622483dd0d1e163426185d50b9216541f58251063e19ca19dc6870676203441c485982821d8a406c86b00fa01e4277869308fe0ebc26c85e30bba17242ef85770b0a0d2c40b826b10190cee42c804500920cec1d0486d8b92165242cc86b097a1a1c02f806109de1a4c25383af08fe216420a486b8b1a0c9433b486790ce1792434c5c90ada0cd22acc5c90ab103de07b83d290cf1684203486587b6115c3c9486388ae130a429c20f09b51636022804907361634345484384da20ce1a584070f5716842bc459f8f6e205426e458d906619ec27786930752134c4298843063a19dc43188650cde0c541e785870b1a174c2c7857f0bce0dec3d580d10b3d219603e807b00f20a8c1a180cf0cbd218e33f826b10c61a0c24285090f6d218e02385ef0c4e018425f8423050600440ac865f0fda198a42ac4c310aa1752429c0450092214c1cf4861883e105a42cc4d904d617fa42ac5c90aee0d2a2cfc20f0426167a429c68b10aa19ec42c868710a6109420f866f0d0611f418a84ef0d260ea426c85e5096a217e2db85b490a7011402484cf10a52176136885b862a0a3242cc0610092118c21f8857848a0b1a42ac05f008a0184024868b099e13bc254841f10a70fec19f839a90a30e94427c26d102e2136417834a9097084c26d4849890a09b42ff84d8908f0034008832e8a3f147c02d484584da0d42421c04500920cec1cd48418b12205a41fc58f0b1920f622584c290770a8c3374775863e0e822e8c775086d141e28385d1098520e6024804507420c7c1cf483780f601e41b78826906b20bc1e94833809201141cf483183e2131a417c3490b091e163c285ce905b12b4415c5dd1053177c2d74827814a033a412c28f09b1208e1e984c710431e5c2c3481f80f601e405a80cc903b11f41f184068a1b14342c6459f83d219aa284c59f0a12178c26c481b883e12a240cc365097d205e18a83ce902b178c409c5c90b3d14363f8850d0b7120462ba85d30b7d203e13682510ed30d2c3b483328127024c076480d855219ba405c4ef0d1d202623f84d8900f0cb4075480584d60a92401c74f0b2920060b4841c8f4b05a420c45458f4a137a287c50f0a8914462ee85110b220fb23ffc48f080d1ff623f87f48ff717543fcc5090b2a0fb23fbc6930feb0ebc26c44cb866a1ee4265474d89961d342ca47f3862a12b23f8c315096d1fbe24784088fdb02940e347eb88a2130a3f4c4510989114e1ee845304a60faa3f3c095038d1f9623d84148fc70f743f0c44907d513f62e684fc8a2b145402d45138a26010a3c9c25107d513ee3c983ea89f313ec27c47df84da0d2a3eec5d90ae20cd23edc2a50cdd1f6612883eb0b2e0cca2dec5bd09751f5e0bd818106f60de406a80db05660abc3ac44df8426137a2afc5cb0abd1f5611e82d904d11f4e0a081c68fa30b8416f83fa8f9f059c20c47cd85c609923d8c2e304d11d861c987608be309e420a455b8b6e156a2f5c44707f5164e0b481d08ae714442b9834a8a67130c147c78d0b9d005e1b484be802b17cc30c828f097a17c405685ed0bd6006c00b80150bee07440ae81770a66141c2b585930f7a00ec06580a50f611ef621284230f790a3e2f884bf06d20a3c30344b3888e12ca3e5c26d0c070ebc3d585ff8f0e0d2a2abc5c90aed0d262ef8572851f17c400e8017097e0dbc1b886030bfe1e5418a856b0a0e155c2c3828f06920f3a3dec7bd0c211f2626b84f28f7b1ef430647c787c6148e13684068a0b016c28285228f8b166c2ef85548f8715ac2e985868f13141c3c445378a1e14da29ac5c90a691f063c685908f7f04ac0dc82288f071e4c3c147bd803a006c3c547bb84c20fea3dcc74d0ad91ede24287b587b6101a3d9c3db08151ec63ca86028f5f0f6c24284088f5b08740f447ab875e13723d4c27b08291e9e26c87a58f1a16123d1c1b900dd1d9e3b385dc8f43174c2c9452f8b9614ba3cfc4570f011e760ff81e88f3707dc263479988de01423cbc5d30ba11e5600e8019066d15c628685708f270cdc2cbc5970b6e15ba3c8c5570f1f174c2b5478d8bbe17723c5c3db07dd1576286855c8f1315ac19b42f784e20d2c17b84068f0f15dc2e485e28f0b177c2cd478384a20fba3c0c3db07d91dfe086839f05b60b9c221477d87fe0ff417282648ee70c243b9477b893e0c240374779831e11123bbc3dd089210da3bac5cf0b4b177c2d24773837a01ba3b8c247066516862db85a08edf025419a450b8a16165a3b6c25106651dae1a783350ed315cc3b3c5110ad11d960ab84008ec70cb419580128ec30e44028475f84061d5228ec441088a069c16e80508a2b147427fc04309fe14523aec47d081113e627c80048eb70b142214759800a010c27c85cb0a251d5e135834a8eab11ac23480508ea7001402d84fd0b9a14723a8c51d00b51d3e261874d8a1217523a5c23d087d) (ReplayFast.packedGroup 6 0x1f36333865f0f9a19da472c25107e1238e23f872e91c3217c2b748df8016001c01948dd88ce100246dc459062612b246cc6810c92145246bc16102be1d4a46ac30f079d234e1ff83fb034a055a468c0b5039d233e18a86fa919b1f0c19948cb907e0f3a3d3c4850f4e205a464c16d002205043be48c78f0e1362462c3e31085230e20f84250df123062f084d8917f0c2414148bd883e10520f9c0a30689066e0a681f302f6066a45dc0db0eb122e627e8529015d22de18a82908cf71c541d2872080df19ec0058007001201ba3ebc257000a153222ac53f0b4a1f5c21b419b88aa066a45ac25306651fbe35c83a50d6d196e38283a50e05149e3a885270131195e32b83a9075e1c4a32bc71f074a1caa329c3bf0782002a327c18f0b95192e18983110a29191e13184008c8706dc0dd81468c7f059c20e463b85fa0c6231cc307050d18d61f187ee8c63084c26e462d90121b52313c3dd07d50f1e18584a9004701a41e54021804600840e343c3878e01ac1e1462380ce018c1e5461f825202ea30dc129017d00ee03c803a8c2f112c22b872e8c0b003430246138986115c35d460f809a03aa305c03500661072304c43f034211e22e9c1430ba5181604f8601838e07140d181588bfb0dac2fcc423097d17be1b585df884a12fa0d0c43f034211122e9c19d02ad17360a687808b930f542e3c5b5096d004e30480128b8b18142e445c38bf2171a2e0c61f0b8916fe30d85c28b7b188c2e045b78c2e16fa2d6c6010b79163e2fa85b68b07184c2d6457f8c1e163a2a1c5fd0b0501be305857e805f17bc2a1401f803e00ba01dc01f007500e600f80388017002c0374009801201ba003c00700dd004e31f80128b9318ec00945c78c62004a2e2c6570025170e32980128b83196c00945bf8c9e004a2dec639002516de31680128b5b192c009458f8c8e004a2c1c635002515fe32180128a87189c009406580ca004a031c063002500d601a8012806700cc009402f805e004a033c067002500c601880128087150c02140058a86001202dc5ad00b515962d685648a03171c280452b8b8e14aa2b0c5cd0ac1149e2e685268a73172429c457d8ba616fa2bdc5d30afd15062e985408a8f177c2de453f8bbe15f228cc5470a3114f62c785828a77163c2bd41b18b6e06c20cdc5b7033512ee2e284ba8a73170425d45218b8612ea0d8c53d0361146629f81b08a2f14ec0d8419b8a72066a02dc52100b5010e28c80428a07145c02140058a060012280c50100091f1e23e87c690eb00d443a477b806a1dea057c029015d09ce016827284af007412b4255803a095204cc0190131207e21288188f9b0da440f4025804a1f323d8c0250f610c6603e8318850f00d41434283806a0a0a142c0350509099e0128266807700bc01d431b80fa0c6a18bc07d062d02a601080a881570084055413780f604da01cc02f007104e603d81388ee700d43b940bb806202ea05ec031017905c6019817082db00cc0b640bf806202fa132c02504c9056e011815a826b01ec09a416f806605ba134c02504d10566011815882af008c0ab488b8042222a2c6c2d90b191f5601287d4916704341d088b1809e0832457c281083922b641584da91570b0c21f48a98586125421f48a785860c322d5c5b70b5522963c688088b4f174c2d348a388ca10fc16c83fa914304940f4489f830e079a28dc51b00b5227615d843e913706840c9489987660d2a44bc44b0989225618a882d0fe916d62da85b70b15224e2ad829091232024447c28f107913f627e80048a9717342a5488d88921c2a445c08b01fa02aa444c14503cd221e23d826b0829221641584ae910706740f34881831e079a414c44b0e15166e414859a90ff12bc262887d8f2e16c243dc25f07f5172e0f781e701fe1472239c463088111c6238804f08e5153e2e5854e90f305a40ea4877809a012c23a40f78baa162407b84c690cf12e443384da8127079c0f6821b012521d610d877290e706dc0c9486b872e0e540284859809a013c104484d816a21640668297109921660818135023a073a426c361039e074427487be907704ac1144839862a11f422584ac9023071c0e1810901511e8e0fb86e88efb1df401283fe8f230f6c3ec45bf8b7e12ea3bac0330f451d8e329806e85930e3412282c88b2b0f6c1ee87368a37172c28d458d847a0b222bbc4bb10220d2a19dc33b0d1514b602d80af0a4216b4296456d8666165c1f7456b843a075219dc33b0d0615ac33f83db0aee21ac2c68839071e19cc02f85ef00c20124277869309520ebc24288330ada1d8c40482690d0e133c3a5456b8aee21ac19d8683068e01f403c862700c215ac337826d0eea1a4c2ca83af10991dd627788388aef20e427785768bbb09441468791066515de435833b107216341c785dd00be17bc03080490d2612a41d784cf097a15dc3ba874b107609922bbc33b0d0612143fa886a8adb01ec03c85e30b9215b42bb8335069e025405680c50cbd1776341868708fa13bc34983af09b217742ef85850b2a19bc41dc3710cbd1fde40183ea8ec701f403c826b04da20ea2b5c42505560aa412c8286867720e4277858d107217bc313876306760e3c024832b04d221ac2b58693075e1dd426e8667041e1f6e0b481cc8eeb01f403c85e30bba17242ef85770b0a0d2c40b826b0fb5)) (q (ReplayFast.packedGroup 6 0xfa402f805d0bf219bc4ed8071069e02b40e7822903fe024a038c33b062a123424583af0c4a01c42f685790aae217c2c487f107ae24744d6845b12ed276e02f805d00c2198a335c83703b6276c3354855875e21524f7c48506770cec34549e387b6102219dc33b0cce083c4f1805f00ba01843fa8677064a27ba4f8c15b028d27be03789ed8752136219dc4db0bc21e5c19d88630d1d024e0238045038605640a0818f03a2024c056832511da19da4f5c45107ba1fa41f681f113d305240e149e58282056219dc4db0d16179442f833b00be017403089e50cd6279c0ff866293cf135422384ae93cb199c02e805f09ae075c11484db13c7178c2ab81cf015a23b43e649e188b6144a456c47f115a12ba4efc06f13bb0cb4195802e93b70184024831f06460c841638779005d2766127833293af02b40e749d5845605140f749d38bc6178443885eb8f2e17ac19949d182921e024e7c1c7011220424e6c45107d91fde22b87f69397112c3a749c9907216c43cb883c938f0c5412884ad05ea0faa4e2c83f102d270e3a881f909fd270606780cd011202fa2f5c2470bd6130a4dfc287048210fa4dec1ff03cd26ee2248434937307444b681ce936f003c0544793831e110a1efc1c7038604241ef45c3838607ee0fd81fd00a114c60e381c307fa0ffc08482e507bf069c02842f388921e4a0d7c32d0656170a08bc2e7021a014202dc57b06f20dec26e82f3022e020407881af00b6147c3a885310a020f7c06e81bf0af926d63338009000e002c2e143f1803a006c1f849b3882e105413a8169006926c63e183348acb0adc2b28530935f024430f49ad862617324d5c1cd03a2049c05d493b855624ec15349a988fa1afa4d3c29b004926960e3808d1021268e119834a926f017c02e8061063e0d2c1d2806e8043008449b492f804224ba325c0210c9524fe010893e91bf008446f464f8042193a032c02100c9188e010862280c700840314031804200c2033c02100cd00ce0108032806b008401a460b8042182a435c02110d5172e01085ca90230084408476180421d823b2c0210ec9014601080508a3b008428e475580421d523afc0210ebd26862a48256933f11f4462499d897a234a4cdc3b309b1266616c82c6932f03fc0754995833a06424c9c10101d92646249841c931f05640e4498d804200c401983b583a2170a10bc3b5042e13822e6c3af079d052e3c085cd029505360a6814b82961d624c5c43106f1253e24b894e931310fc4c3c2ad06f1261609080ba930709b44c0c3a5069525fe05c81d492fb155c476496382de06ec4b1497b891e136a4bcc3b3069d25de098851492eb1e3c1994973876613724b8c3a5069d25be24c83bb09d925b60dc816e92d7217c25745f588fa12ba010c0210be925a618a84b492cf087c0f34965831a07ba4b1c1b3088125860c6821f03dd257e0c981ec92bb11fc26d495b88ae13324a4c4231291256623f877692af0b4c199495588f613824a9c1f7098925461d28816929f0634220494d815a04bc062494b90be1fc24a4c1190b05251e06780cb128b046c09a4943854e2424155494188460a0a08fc11f026924fe233846500a124f605281c48f570d443d5840a9277090c17d8286927309bc1388752926f0814103805091371674204455383d2067c0f7453383d207b40da889a8a0b0f7423f83eb095e0bd63d085b08517221426f4255843a079a0d6c2cf04a9046622b83db090a046449984068233115c28384850a66136417a828b005a136c0d6811907b6115c3c585050aa61fdc17a8233075e09ca299c4570a650a2e145893588ae141a145c48507b6115c256828b0fed06b62428457035a1ebc499c59b095d24c61df849d09d91d761f1875c925f00240058030925b01dc03982930cd924ae2e7853f06f1249e2b884ba91b7136440484850e6d1e663f187c110111e2e03b84b48c9711b43cc459f805a00a41a8454187c615f2295c21309ba17843cb879a845b130427941f588ba130a0eec45f0989076e36280d38d82034c1d483af124d034e10986610c5613742f185e10bca179c2ab854110be20fc34a86af01a60a2418a803b0fe212d4223847b091a11fc24586bf088205e41ea812f026208b4485851f03b61adc29581c1015e0d3a069c21309ba17a428786950bca217c2f085410bc6204c43686610c5617cc35985f912321af435d84851246167c1ed88db0f5e12bc25a817308b61e2c11980d3026208bc0fa851309f2070429c40d38622058432588d703ea034c0e081dc9253107c1fe49278d6e0c9435c492588b612ba491c3e702be1022490c26d0519247e488828c822b0f3c08a83d8923b04cc1e9491b87b61cf248cc3710bbd245e1fe8401084a099248ac31d063e195a489c0770c9524461a48554921f107c25f490d8196033408181348f53108c3d445518aa209ca2fcc3710bf1242e05a83690199242617d8316920f00ec06749058802240e2e98442920303541bd48ff82d6107245bc1650399009e0168027116e18da47ec46309a923ee23184008cc7198c003800b0012163a47cc119075a1d4247bc0090b7d23d603f834e8107020c1a748f3890a1af2478c47f0d7d23be2b0875087bf0f841ef84fc91db0ebc1a7424b8a36147c280824b0a2523ae0a2819091d30b0c222424b84960cca473c3250e35) (q (ReplayFast.packedGroup 6 0x89427388af00f20c9c0334a39844a02cc0e9497f8172287a497c97f03aa24bc50f8a39006125fe112897e947309fc20e4a37861604ac0de8008946b0ca419385bc9467125c24a868a946302e41128879064e0ca403148af82d2002424e88ae945f002c0038009002528b6225896a94571a2c111865309d928a624c84ec944f20440548a258096056217dc2fb0505288e0a981c6944305ac11181cc943f127424f868a943b087427648c5891e231250dc0a10389286622281a10be1285e195832d0b05227e100889e942b0944466882c9427067c0ca4a118446237a284c48f0a1218d2507c465083e22f420b8937028a111245fc417117e1062506c8170de5282e0a984008317062c0044a09828a06540368643083a105c2108282940b05a42154647940a08141038646940b072450283410c961352503c1ed024603b2502c0a703910cfe210807c84c71004131833f14071354500c203040201424ffc2af0a29191e028864b0c8d27f616e847893f71fac38e47e987ba1fa422885d093f3127427683070839045e0768051024608040c181e6805f00bc08b43df805e0f7a2e1c02f0b8514c60178530804300bc010464b805e192a49fc02f127d193e017864e801300bc0044007805e001a005c02f00152136017884c90d700bc4354875805e21d22e5c02f0b951d8601787608ef700bc3bd4039805e00e23b9c02f0ee5014601780508a3b00bc28e4755805e1d523afc02f0ebd264e0f681e70246264a20dc02f00de001c0058009006a106a4fbc105127927361ee89cc91ef00bc00588f68ec700bc1dd83bd0ec527d6017886b08ed07ee01781fa93bf068c4eec10d04150a860178423054a0a841b8803893b700bc3aa8440937f00bc101820103c201443b082bf071919ce01781d1083219cc20b48a18256228248fc91f06a126ee242809381261eba4d4c443087e06dc0c84995805e0024003800b0a8526160da8190927316842f284850fe924de1808241058d0b0600882c1032524be05b81d491d7003c05d48df893e13b23b8c1210ee123660fb86b091af108420b48c181c607b2412c825098521960ed86b090b7233440b428f90960a3c4a9484182d6105a271c57d0bc2138a41bc7eb0bae217c22884ae905b0e941e747ff824e089a3c4c04b07411dd622b86e48ee3023c075469384a2216a347c6b50d7a2194359468b805e001c497468793521af216bc2f905ae0c5a341c1ef028a05ba33fc02f0012002c00385c08cef111c21f86168ce7049c3b94653837601be017806e8a0b00bc1e086530012001c4da803300620752251c4490a09128601780fd00a10e76250806d09450e661cc804d0739053622b887e8037006c0a6466f805a24e2333c02b11ad184630888d88cbf0f744dd462587c61ffa179c3dd05e506b611a81ac8be306cc475448d828626521aec02f0012001c005858280fb17c403c407b811e261203cc02f000e002c004860a80e300bc3ba406f8012237a030c74911da1c7202fc789118101263b883fe808f0eb41a5402f8d1601c433f802f0cde246432f4045801a054c408402f80e219fc024805f008e0a2427a8045083e0ff418e802e80bf011c02f868700c201163418315008a091c024806f0cee09b41468555069224da037c31d00930114144804900f10186022828900c20124249874b087e099418f82c680bf01bc34784ef0d15011e3458049008a0a2403c848d008e012423b84ef0d0e111c18a831d00be19da03cc23f04c901be225807c808b01c433f804507fe01bc33b862502a6276a037c04500e219fc023804907f6111c246868708ee0c5434584ef00bf1a4c23f882d0ff900be030832306420a0c01781410831017618a806e808b01c433f86730cee1a2c20f868304da011403c840102a601741a5805d0aae210202ec05f00ba018441b4079862a111c246868700df1f1c409835c808b1a2c339867700e219fc20f8683139e1a4c0238049008a100424684ef08ed0116038867f083e1a0c136804702ae0504022834906a202b40e88666808b01c433f841f0d0609b4030805f00ba0fd40238157001a174c03d8079008a197c4df85a30a760d2c1a883a5015a01bc18f80ab018926fe18a85af0f8e1a1c4df8440939f09b418a83af090a15ce2b985af096926fe23d84b4906f0e944ef448d80e219fc22384630919200e10e81cc8f9b02d40e846738d160d1c3e645079022273c00689b8891b1a3c03ec9db00fa19cc261868b0bb220fc2ea887100e219fc02f805d00c2197c3e68335012a24640e3866f02a627744a8806e80fb01f4345435d8b6612da03ec65f00c2017c02e88370cc501c634580710d2613bc347848d10061a2c038869309de1a3c24685070d1601c434984ef0d1e27d432f84bf00f601e406683e9008e012423c848d00fa01843f884af0cde11ec211868307b611f41f58687048e0a8c1ae89be93eb1a2c32f836f06e219cc437866e93e7217c25b448d891a1a2a4f7c14302b125de0ff84d490ab063c220480b86460c7405f466b801a0504408462586520c9c01745ed84a21fda246c0710d26115c405448b80220a0a19dc449095d024e40a84e080e31a2c3e6865f06761a2c23d84d713de1a0c23f86870cd619cc038868f08ae2154437826b0cde108c20a407189ae199c19d868b13de1a0c23f8687075e) (ReplayFast.packedGroup 6 0x2ac610986e6955f084c3744aad871e1ec2555ca4f098e1fac3d1495f890a11fc39b47e38432257a3f0c7e10e621f8c39f4aa9830e110a453c3bb0932229a553ca71030e2a962208443058612a2551c1830b7d0dfe1bf843f061612a254fc6f30e32272438b411f8656047a548c83d0d7d269e085810d0391206e3a086ff0e3a1f1c39d411f863e206c1fb811f05c600944d38917053a13d4171891715221b5c1c982e3044a04d41968a9f01562a8601081c2953f033c3544a9185c6245c27b4a8987b61fda540c31f04d1293e3cd86e492db20e426185d510da0fac368481b863e206a275c83909d5206e2de811e8fc316642b883330e1916f619587b089d71e843cb84c30fc1047e18f84eb023e0cb42de842504b216fa2deca4f025616f42758a711502047c54b843f0616002c40d896c949f16f42758a7107ee2a2408f832b065a293c4628067057e245c47b4a819512087408f81ae8e9707ec0e444eb863e2a242de811f0faa29ac1968a4f0e9610fc275830b0016099c03385bf14db108c254474b837a1d2c0324a4f871a0794221496d800e16fa462c32d00c5183e54b8265009e26a22dec11f0c1e2a445448a79118a1354100820300a20b6412f825b149e0e8c27485bc918b047c3078a8914f22a44462841f065a2a044b6822a92f720544bd496d92da0cac53e48c5823e2a2453684f08b7b0c941968067153216f400985b70b5a23142c14a6d843a087c5488a6c953b1d0c3a4870113921cf254dc31b06192a66253807891e323c43624a9785b208f41324a95890a1b9a549c32b065a17042db89cb0b892a46035858d14d52a3e35e86b313921afa546c1db0ddd2a2608f8a8906560cb453c8063044d2a2e03682269513047c543c32b065a2a0e0198a7d80620742307c31f0c1d29562c6823d00cd0a5614a894984760a0a307c60f0faa252452784e9023e0cac192832d0c45252653e860f023e2a0c4a48a54948b0cb450b85c1148a16f2542c03113712526196832b04ce17042de89490afd2956541820f048e0cb419585b70afe29543f14a838faa29ac540c21d14db29fc4da460f8faa29ac08f8a7d04521f545358a7f0c1e29b253fc32b065a019a307c00b000e183c13445ed8e6a1c443a187010e920f742f64a7d823e29e2509c08b142529ee04780bb1426033a53cc32b065a01923f0c7330fc21d02262c617098929ce026804f041529a614a823b04cd047e18f811e9073185c5398732823f047c0088a6910720fdc52f8a770012039c095838d0b1a0afc0c78265088210842544a77837229be0c4814694bf087c1108008907329a408f8011041e091c13487d504ce013c3c98295107204ac00480710312087c10c8a5f14de0e8c2ca86db0da213742f1886d07d6185c539c4490e8129be4bb89f094bf108c3a3873109461cfa41cc793041e293c1c680e703ca002403881bd043e08640a3863f02921b6c2ca86d107de297c2c8874110721cea52fc11914bd29a608f8a6914de097c2128a7309e929d626e84db090a0eda539ca6709ee135401086ae94e306f40da844094df047c00882690faa29ac026800d01d60e345378325079529be00680eb14db13a41c64a698022099c13283f705b229a4535c12b02460e32534c00900e206d40a34a67844a088c0044a4b80d601b41144a1381fa03aa14cc6bd0d6e1b1449c829890731e344bd411f863e047a2cdc7c70b3620e214cc6bd0d6e1afc3e386b2823f047c036806b0022292c1fb829905720b0c48b826505360a7400684f709aa00841138a13028e072c3548a658196033408180aa94b70f8c2044299823e01b403582990451294638585090e110a6652583f7023e01ac008800d048e0eec52480eb009a03fc26a891704ca0a5414c830d0932296c3a24a4b823e01b40358011001a09a43ea804d01d608a4524c3bb0719189639787150e5a1bdc1368624823f0c7c08f47c18e920ebc38e4635875e1c521dbc3af0e2d047e5288a490022003410787c1084a0fdc20f8265149600ec02682d907460edc3c984f312ee135408f80ab03be12f4067814702ba1a944cf848509c2178c4098635081a1bec530c26d0e31267e4cf871e94b324e43e3499f8e021d0c4cf873c8f8329445248011041e091c13487d504ce013c16f8793052a108c52c83a3076e165411687c112ee13540ad81df028e05743628a6114c71cbc284872c94c326ec52fc4a30e6d1f063a4871d0e821ccc22483eb0f821ff22cac5950e5e0f8c3964a5d86661c4252dc73f13961c3252cc793073a0c32525c32507ee2924008826514960b643c9838d073a0794208814694af0ebc38d4a558b221e3439f895d0e8d294627a8a4980da004410e83bb14a213dc524842507ee107c0b8831f028e09940f282d90719292618f801107761f542738a4894a71c0c4e5871894a3293c15c8a02949f0e340f084d4949b1b2436a88390da5292e1fb801104ca0b6416f838d061a07941428413028d292618f826904ce0b7c14a830c948f080c0284a45823215fa521c2e7087d23060fd88c09483049c09081ee947f111c39a87d5087e11243a14a3d8382151a45dc49309d9035606a88ba947706e40b6497f8faa0a92497c3c1077e01ba282c8af06bf0efc27484e50a0a05ac0ea892f06be18fa457c329115e13b44bf8879064e00cc0ea48af8446)))) (q (q (ReplayFast.packedGroup 6 0xf624f5c7a10f2e27aa51fca3f02aa1d8447e4a3f8346118c0a98021057e26a2509c76109a912b646784ac940716ac2f249f988fa265e0fb887e87eb0fd423283de92db258c4b68165154925b60a28962923f076c37348f787e6004a44bc95f09b5221637f826d0e3918960d18aa70c4a23f2441c21b043200223eac97702aa1d823e2c00711ed1e2602787888b7b07a40f681b50325047e200832b02a616fa02fc9690e01004e18f805f0b7a004a086c2130db5017e086832b00bd043608f8013021a1dc63b083830aa50e8618a86f0821b0c7c00982e3023e0e84071810d03d11d2e52d840d04da1bea321c3db0a45189655483850aa5183e01a803106c1174636e884f0dcd004e195801289e320e43a086ff0e1e13c43994599932e284a2b8caaf09b115b622484f187ba11fc4e344eb8e2a1cd449c862488571cdc3a186fb0e32257c49c852283c7078c221429b81ce07ba106c80908fe2212075c30706161072009c0eb00260c7c196856d0faa08343c9858e841b15b418f8269009e004c215826702b60a7414d804d0faa128c1968325023e091c10684f10ae229840e78a6509d515c60558135019e02ec0e784eb8d8a1afc368895f0d4a13ac0ae8147157a05e426c85e10b4e1dda275cabd0a110836215831f0ada09a4027804d094603ac009811f048e13bc2ca831f1072083427581e703d20fac0bc83890b22166427685a50ae211ec3bb8ac68adb0c7c215832d01d6047c2128a970ada1e4c019803103aa06ba2b6c42b063e0c942518425002615b427782988adb10ac18f84a3002615b22c6c9cf0df515b62128325048e2a3c2b645838896174444b456d95a21f1440d44f1865a163a251c41f0846099a215c42b084e10ac27a831f04d2013c009815b14d21f5419680eb023e2adc251858e898b01940338063153110ae19685bf0856131418f8421152e0fdc075811f0f2613c4251c583094622244fc860e898b0cb42df80eb09aa0c7c2108a9707ee047c3c984f5094715b40f7814707121044276442b885603ac12f8a0309ed0e1e0c781ee804b07ec441874a80270c7c075811f00260b8c3d8802503f60fdc21281e703d207240748aa30941004e075811f09460cb44bb82470026099c3b88423070e1e4c2c681f10b2a20e427583eb0a161e842eb85b1098a1cec2fa87408b1b079c0a181c289d7165441c872d0e5e11f42758ad68b07039c1de858c870f160c2bf8a890b81004e075811f094625dc1fb8771083e10940e184f312ee091c1928013152615b40a383870c8515b60f181890b1a29242b6464382e2051432181ef071213b21c3c1cf015a071c04a83870e761c7448f86fe870f294c1c387090de2247e18a826d123d0e1e19b856f0ab6272c1c34013865a1e4c22185ad0b06004c0f1838d0746213a42cc47d10fd1dc6075897709ed183e53780088adb0ef400444a385b21f540fd83f703ce07a43a580e90942061c0c18a5481d7017c4b68aad09aa03ac42c8a8081d70c7c4b6805f155a03ac26a820700420b64102856d023e091c13384230ee21b6c30786d109461b523b8c1cf039a02b43b8815d13ca0e3456481c707460f1c04a8a190b2a28fc4af88db0bc6155c4098409159f23b438b4a3f848e1cd43888a3f09f52af61d7871509461c62011c06d004529b60b581cc94a32afc4dc460f957610fc4d48443065a29b40358abc80bf0c7c4b680eb084a107c1fb856d023e091c48b8025152e0134027860f09aa082419281c7012a017c36d86c712be212c2f185591241017e0e781cd0ee205741c683a3133e257c02f8a5092db13cc2b6c0eb12da15b420f8423063e099a4b6c4ef01d515b618f811f048e2b3c13487d50ada25b4383870f15121c224b6c6c30f731ee4569456d809e0a540a48159028605042218595039a25b4399856d0e1d2b5e2d884ae959f091c075842507ee245c1928295159e0ccc35a4acf8ade21c42ad85d515a62b4214aca73038503ae0758295159e1d841fb86c115ab08140e14acf852a03ac18f8ace95a723642634ad18e761c7442e86fe959f0b8c1fb83a1134e1b02566c4c70986112c3d14acb875e1f7a14ac29509e92b264688506958f0ccc3854aaf89ba2b1c55741d380de1a2c0e94ac7891e2ac2047c08f006115762ae85b894c304a45304a5794ae1d1a530c121071928261d786e08c1f2a5c132860f087e110c55d804d001a2af403584a8870f1cdc37d88cf14c20a3214ac0eb09ee135408f8325065a28241c389970b1a0eec27282950c162b1c215458d89da16341c6438781d60fdc08f896f159210fc1c384ec95932b043298009039a06ba504c0eb09ee047c1de8a09117610ac26a8ac784be00843604a09877a01a403583f7063e0c9419684ed00c61294210841104ca051c0278a0892431b2436683150d9224843694ac582ca0752561c7090e061f7c3784ac18c8629e2075c4f5063e03ac5348ac081d713dc556832d063e03ac03184f500d201ac3ea811f077a0e342768121094a21e436b40eb89ea13dc18f87d5155a0cb4134804d01d60e3453483bb09ca109c305c0790c7e182a560c11f156e109a55fc08900612af6075818b06160e3255dc43f036e110a55cc06909512ade45d88a9077a13944c88441036601e22c6c3050b192ad60c284429427284c0e44ab3839e073401881650d15) (q (ReplayFast.packedGroup 6 0x217c203840904d605740e880ad13ae02b425784b5088e0c3c00982a301820714269802105d20ab44768b0893af23b438c48c39392141c0a488c293931b8437786e50dd20ebc4b6c4490419230e35188c305e922b622488ac85eb1d0c22484af05ea1e02461c84b0bca217c25784490d4d1d660308325101a057e363815f0db61b342fbc485075e0a2a0afc6d10d9a116c22c83db0db617dc332862f090a084c42583af012620cc2f185e702be09bc2ab8539107e23b4042891d0eb12036196832b13c62634234875509a20f7c0e28141014226aa030c31f00c21af4030811f12da230c39d8315101a1cdc225883d105327cc2eb480d823e01844b688c3062a1cec41488f715c211ec40684470802054c50b496d80c21c24414873b0e5a115c26185d510da21c419a809512da1cdc4e68149038d25b6384873b0e5a115c26185d510e20cd404a86d30c020714196832b0f8229cc578482980c21b9c0ed80610dce1cf439d88290e6e257c225899690530184369806112da0c9439d8ae70baa173c2ab878d0e7a1c5c53a88ed041e275a030c31f00c10bde414899680c30184361811f00c20bdc21283251391074e0e780b303a5272601d86b10d6a1acc35b831504da1e6c2ea85d910e2155c41f833506a20f6404a80ad025e031434a455d8aba0a422e8ca8d03b61adc1d785d085ef0c7c17b495384da24e43db42f7823e018419282f688c3088c45b42f788521b0c35d86b50d62115c1ed89530baa175c2ec886d107e1ef43cf83eb08c2093435b8abd10260f6c52d85570a7207040df866109fa0bdc00d8add0ea10ce64388338903701ac55c468f8d1e1aea3d1c2e708f1018618f8060884f109c366428f92be11f43a14061823e018447b8425051e1bfc3d183250e3a206c13685a30a760d4405686d91372054c200829507bd1e8e56f86d8851f01841478325023e10943d1459b8e16166c378428f851e01844e48ae108f6047c47b84250d920c5440684470802054c0d74ae191ee13b41fa8ae29393047c0308425064a2b7c3d1c03b0f4611f422589c9132e1b722cdc59b0e051e8e37d870b0e321e8c13684c7119e17542ec88710aae20fc19a835107b20254056812f018a1a9a56fc8f707ea1004196832b12f7054c542428f864a0a3c08f8061084a25ec38e86ff0e921d0440d826d0b4614ec1a880ad112a1b624bdc28f023e01842128a9d12be163422589c915bd22560e881cf02ba083c4bd875c8b1b163438c428f80c225b419286d900c225b436d811f084a121447b8acb088e2b7c14788950dc10a3e2238485051d2b7e5518824959710040aa815313520b0c53c84a915c129f62ab8acb0e0525b647b83f5065a0cac200896d02a629f2030c32500c129c6128870093f31a2c0e849e392da07440e681270a8729c411440618a8601843a0847d10721ccc1ed84af0b6621b440983ed02e6278a2eec71d0dfe170613683150bb901862a1873300c21b64196832b0b821f040358499058622ac5728aee8f83299c0e781cd15660504059850680c31d243e0848509b2178c2ab881300c21ebc056815d03a21b622a1c54313f21ba4372847d106d27e62a1883915be27e43974adf8a8620e458789f90e1523a60038ade8a871f2458886ef0eea1b1c372832d0656150c474886d10e21e7c3f38b0491d316cc2ea84af12b611ec0f884ed0386299c0a188e896231f2458887350e0e15fe368832d0656293c2bf85d510e20cd404a81c7038a05040a78a73039a11e44558a66962310a408f83db16221b2c22b81f712a605342ea85d90bb621b441f850f0f7a118436688f987b621b41f5824d1026296c29c81c1037e19940a584fd123a04cc47c822e96231f2458886098c122c3e5878ae88c130cac19685c508ae265c23d84ed0c12089453382c315de01344034b118e22115c2618b0f8baa21b44388b0d8f3e2c2e19a87e782921f9a447c72f0e2a223c3fe478384a207140e1809502921e0a55ac1410065123e38f848f0e31148e15c8806884f204c29186c8823f13dc21388f7065a0cac2df86c102a6047c23683de87031d841c0846b1569290e2d285ae8c130e045218608829b12240a6415188de054420042098c96135420081a304112c2638a865f160f11f438b4b05866a1b7a545c06b15152c0e11184ec9603068c07f805095ff0afc4034afd89ce075257dca8115f30afc21f4af78d760f6c35e4af580d601a425248ab893222aa579c2c303412bc624c8aef85861822576c51d033e082a575c11d024e0332574c4c3098e07dc3ba4ae790c61cb2521c2bf14852b9602682e7100d2b8e5388ae1888212342004a998d022a643364adf8012002c2bf4adb95b61bda56ec3b112392b6e39687df0e292b6638487030c861bc2568caab0d852b2610f864f00c92a3e54786fe958f1c743cd86e0957b217c24484ae822b122425581150ea12ade0c78146955f040c08281c4947b28f427c4a8982b2050c5444aad836a07a2552c01305d1201e403838c95470ebc3794a9980ee01cc33a826d05212a4e3cd86e6951f1e6c36e4a899182298615f8442918323040284a4794c2227c5234a8180421352530c1e903ce038c5304a6f80ee01d41ec4a6982c212444f14a61830e014252dc02d0056102a52ac2bf05d127be0ce89ee88c3094c23083ea8fd71e5c3f54a538266) (ReplayFast.packedGroup 6 0x17542ec88710aae20fc1998795066a1f7c2cf834f079e01fc4ab87d68cdf25ec387437f87b61c1c399867d0c1a0dfc0d488e88c3f17cc33086b70d6a198c0d4837f09de1b0a1bfc3e703ee131c2ea85d910e2155c41f8335069e0d2c17a807f0cdd030606983a301821c5c373837f078f008c39e883b0c62178c2ab88ed015a073c369437f8e121b9c06983a30e2e268c4a640c181a60e8c06086e10d8e053401186ef107612140e780ad118e23b20a6c0d307760ef445b8994818326bc1bf80d3029a008c41d83c703b607340e7816f001a05143e9861f0142030c25f84f307ae276c06047cb815a25f42f1437f8d9a26bc0a6810d06fe1b6c3e586c90bef246434b437f81a626bc0a686af13ea04341e380230da228ac2fb844706fd17de2fb86da86ff0dfc57d4a2b8db6285e45686d493eb13cc0a6c4ef029927ce224847d106612bc13785b30b7221b429c883f08a60fb40e0891d0035053606983bd07760e8c0a689f3116e19fa4f9c0d307460eec1de814d13e622dc51749f381a60e8c4d148318f1e1e5c418815e93471e6c2ea85d910e2155c29c883f0f2a0ccc19a859f134607040df891d09f223e62928098829b1b640a688f90de62b1c410c821102d23e642786c8829b1b3434b89190da2115c57481f70fee17542ec85db029a0074129883f0a1e23e24ddc14102dd26be06983a3135e1c4431885e313761c1c53e869c9377008c41d871104260e8c4dd86cb02ba07324bdc9f30d962b7c4bd8919016d27ce2cd89190d3926be06983bd0776171436588b78446197e45b8a78856b197c22982b493331cd42318742929b13bc39d45c5800e002c2e245ad800e002c00485ac8b8b00242e2491f88fa1c2a483c26d0aed213613785768edf02e451540ef801a03ba05bc3250edd016e00680b68033006402d414b87e2052a08bc371109903be08b80ee901b048453d47599232241a012c04f004915fe24d8ac8851f100c147449185ce27d2160c06d05810d6e1ad89ae834f08f44cc402f834e00ba0b1c4ff0a261d440b184f888570c441e7442788c60ff217ac3b1052704c41e941638912058c2044215890e1d4208fc21509221382069c3250afe109c08f842b123e249c06987090e2e2ac41db86f90e5a293c18a8a7504a2178c14985e681a715fc213894d0856247c08f892701a6203417a40d38eb2034c373475993e61d6431a88490ded249e23183fb124e0ff248fc11f1186293a2e0c9190d2910ae4a684270afe047c21587c70b82047c4618a168f8f118c51f83fc885725345464427864a29ac4a6811f084e12fc1b887c712be247c55c859508561cb4384873713c61be255cc609137202c452cc32b0061247e4a6891f14d6047c25f8371129a1f1c0ed86e10dd2296436e47c78e3e1cf43a1870108fa1f1c40985b300bd109e21386d2950b0cac3be4a7d94fa24643784427823e253453584270db529ae1928a4f8d2e1dbc34c894d03b5285e4a686ac884f230c2134a0982aa0ff24f9c7170eb21c522e0c7110e6a1c7c39e85c10e01278e22489c6929b13bc2bfc3250afd248616e83fa8c13054c29845bb952e240a2bfc11f0afe16ec304892112f61b62490c9210db1182636185bb8c1215fc08f85bb129a25ee196832b12f61df24a5c94b0bad25362bf8609129a2b4c2ea88710bae047c42f8333048e0fec22387f10d6516ee4f186c68a6f14dc2dd49e3929a18242bf811f0f3617542eb887110be0ccc12383fb088e1fc436449c98a720f8c36a494d8c1215fc08f86b5065a0cac2e2893982a61df2493ca970d1f2aec24684428c1315fc08f868f12421ad448c832d0656182455a89aa8c1318241ff492192321dba347c57f0d1e177a3dcca8b09d91a3e2bf83710d5e01140d74609848e1ee22eec10f023a04da2bfc57f0e661c3c08f84bf0d561cec1b483710bb915fe34784f3023e12fc304872d0e0e293c2ea88130d460da41b887150dee1f1c2bf872e8c131a3c08f84bf12420dc43048b0f10de1be2304c68f09e6047c25f837106d21b7c384859b0c121b2a490c6a50d3a2ba42ea887110da2c34347c11f15a61754436868f097e0dc434a48c386e212fa407c08b038a071c5398b008edf0cb419589ab156a2042045c08b01fa02a20afc76f0389047e18f8061823e0184277815e8ba31aec22486be82bf018408f815f064a163205bc0b71371163621285d1084a23dc1eb880f0db61b4c213c95f0b1a0f8c21385e30c5a212c504480f88c62b2a1ebc8f7065a0cac5428153008a288c20080a10c950a4e43885590aae20fc19b83d705251d66242880f0d6e1d64359480f8e0624e456c415f82be2192275c92706650f5e47683d7012a00dc4a6415f89d6057c36944eb82be1cb439e80610dce0c9440683b70e6e257c224828a85eb0bd437b87350c6a212438a42f585ea1c7c38085c10e210bd624284eb0dc20bd436e44eb890a212c2f1881315b21b242ac8251124110ae147859509d610ac2248869112a02b4407884b0bc621b42ab881315b20bcc551834f0de521a638089c70e21203e37086df0dba1d661d7880e8c87295454042f59272190a151ca6b100d057e151832502bd0a8e3ac811f00c20c94060c28f1392230c06087350e221d0c17a8449029212bc0e385b3012a21a2060c42906e2165442585e30bc217942ab88130b4e))) (q (ReplayFast.packedGroup 6 0xc9402e411f8346056a061c1a502b5024e0588aa880ff083c049405d80460174061807f0e2a047c38c84ef10722c1c4fd82b592d6175a03fc05d0046030c03f8385023e1c7454f89190d3d030e279805d0e2e030c38c848f0e3e008c03f83850e2a11240ff83e3038605241f685910b4a14cc3bb820f02f226f2061c02300fe13cc00984070026137202ec05d056a0edc277883901861c24383870b0e1e11f425787eb0b61030e15a805d00fe0edc27780c30da620e436886d90a2207c40e181c5029202543cf85970669144636886d90ad6133404a85d5038e21b44e842b98e5a1ccc42c872e81870ad402e802300fe0edc2778471043a200c0e78511001a00440a281410fa61f040f785c30a0e0eec15c83830186287425f82ff1549144603f8023076e08740e780ad10060174300816f012a06ec50e83a30ed512e62658732876f13cc25c802300fe07fc1db85270a221b6a293c761029e070a288c05d097201fc01181ff076e0ad4368859512ee111c0e18149028626f410785110ae10ede25c807f004607fc15a839d00ba070c0a7814302821d8446089bd03da07444bb82dd041e220c1c480ad05c20c3413583510af2155c2d085e3076e1cf440e8742876f257c29386350f6a0eda25cc4b909e515c61d785268aa71c1c38888ad0e1514ce3c688968973008c03f81ff056a017425c81c302b206941c189768a4f257c27044b98b7a07b402789ef0b850ad601184b9029a06bc074800914be0ad20d7ca87035d12e602e802300fe12e427984dd831e07fc4de81ed01c61d540e18aa7151112e6011807f080e0cac522440783fe070c0ac81a5154e227a02ec4b9004601fc20384dd070a06bc0a98527084a23dc20084470aa6054c51181c3012a07c429984cb0dfe01743a0456b89961b62293c3fd07fe0b942e144b980fe008c203821d1006057426e8385065a12e419580b7156a1f043048a23111224641dd88f7012a07c450e840108f6111c29385538e12166c38745278a4e14ce265873a8a4f24cc3a544dd81d213740b881af0a43054c55b44dd95be182425cc32d14b226e2203c07f00460e1427943d783f6170c0e28155014201421c2c1ff09de004c1c283d7099e1f540e143d783fe25dc325846d08de038c460879d0a660624115812b00d60b221c2c01303fe0f5c30481c30faa192c07185328027118c3ea840100260ff203fc07f0d6d047e074811f04420534517411f81d225bc15a8a2e81630e140f5407f8d7a01fc058811e878f01bc345856b136902c623e802308f61afc357821d0161047e011811f00fe13cc277847b07d211f4242828f13320f1c21f8441152e061c0c78764878f118c2778425084e0fec12f86251402284a17cc553032501fe01183c709de01fc2ea85b30d8612bc548844701d222ac17c43c780fe178c3fa86c48763246437f43ad8b821aca11bc9190e0101fe35a811f10e20ccc19a85f30cc2204c2ab82370d2a2464359826d0fbe211420683ad076201fc333423784de08dc20342c58fe21bc208fc2c50cc218ac2f986bd0d6e1aec36288f3075e0f1c2c4891d023d0f1e2ab881311da1ebc056815d03a21aba1bfc45b12250d7652984fe858b13bc01186bd0d761b0c08c86c5058a03a40a682f9842e198a162c6bf0d0e20da10bc221056903a610b80e912c10ad607383870656231210bc49b031a15fc1628444829b0b0c24c814c823f0f6c41982710b1216cc2f189ad023e085c28d89250a2508163c487a2829b1de453f40d38d060752058c32d0c9e0cac2c7406189ba1364107847b0c9d01263c785ea8047008c27a80230d821bac39c871b0e1a02c41ed83e30e621cfc06987450b3e0cb43cd83a30656175403085bf10e2054c02440d388c628fc3e380c191ee1002058c0230dae053401186c101821b5c0308609137202dc058832b0b7d030601180c10e8a034c01186c107461b5c3758205056a0f1c17c835d06fe13521e3c761099e134c0e189ef029e1d6c52842b5838e07144f7802109a22982102c71b07620eb4398870d0e721944344861906ee1cfc23e84490fc2093410284af0a4216cc0e088130cce1d72102c44908fa142c2d58abd11de0ad2069c0230dae034c0a6c4e90cbe1d8a069c0230e721bac36080c10e8a1c6c06986d7040a05321bfc755014202da1aec20715fe008217cc225039e02cc05b42058dd606fc0e086d70ca2186438682f902be0cd41038021040a134c04a82bf038e201c4f28a39016d0be62b4878f0692161c1a7834b05ea09bc45c414d897615dc29d826b069e02b40e881cf03720894273806f114e0be450c40d38e1a1c6c34486510e6227cc39f40c18046130427b402381a60e8c01187090e2e1b9c1e383a307760ef41ae81a909de1a04324873b152617542ec88710aae20fc19a834f123a0bd41e7807f0622149a011c0c101a60e8c1ed83e300461b8435886df0dca1ba40a686ef090a212426c86dd084a1f1c4e986ec829b0534363402381820f8c1ed84b901a60e8c1bf80231076076c279861f0b1a1f1c38c87430ae2178c2ab88ed015a073c4e4461f804620ec1d187150e6a18c42f1855711da02b40e786d086ff034c1d183bb077a187c27780d3077a0eec1d1837f12ae1b321bfc37f0cde22dc4abc32d06562acc038822313f122de36c859f87ce0f941ed81f7098e) (q (ReplayFast.packedGroup 6 0x38e019803100ba0bec1dd83c7093e2102019c03100ba00cc1dc83bb01c6108c170832d05350b8600880090506127c31f429b806200cc02e80e30846107c1dd8a790835038e01880330776017414d832d01c50a6e0048a5f093e0a6a071c03100660eec02e8a790016031a019c03100ba0e0c19682f9083e108c01d84750012127401984ef09da12f441c8325017e038c1c9848f019a1a8c02e803305c21c2c1d0870f13d616c425b448f955e04d2170c05d006620440a4814303da07c4355874d05c10e4e01d8a650725038e01d80e303c204d4066808b038a0e4e35586d107261ad223ac05d0846107c196805d00620e0c53f841b801601e42e288e90b5a11ec24983b78b6e0e461ee89e28707087c46f42f980ba0bec0188009093a0c2403e8141150a0bec004805d0062127420a807d04d613b41848145028213bc019883907060e440f681f1038e025417c84b90e0d0be641c82f907421c3c414895a85f320e419a856f10e2142c2ad85d505f2133417986fe872721bc34d439183c2070a1c1c2fb00120174018849d082a0a0405f830900fa00ec0a284ef07fa0e0c1c880e3111604d40624391871a22cc0f6438386ea12fa17dc03100ba031c0c480ab11be002a0c4c49d04fa1052095c06905c903ae183830b082900c6018805d01d60cb417d8011064a0e240c4806902560e1c253829b12820e4a17dc32d00620cac192862285f3030c3854189801206240f780ab037a108c141863e85cb0be40f741b3836606dc20b40eb80620174075806d00d629fc1c4816913a90b864e682fa83c711fc37d40b191c61cd2049c8b30592013445840338586078a018c03305ca00c4036806b0126083c02e822b02d20c04184841f08460c940f188390bda154c278888f098617542e788710f1a0ccc12880b083c712543bc403381260b9402e8033064a0034018806d00d6083c11581690612107c211803b06020e4407181e503c20e0c09a814709aa052425e8447034a07444d58475015a033c170809503c611ec186826b0aa60edc38087430e6a09441ee84fa876f11fc061891113ad078e1db874303c61cd21dbc48f09b6178c436855707da0f744eb439187220e32180c305060220021c8c3910ec228040c1c18303d90b9653f8031806213ca106c32b065a031a055c59b00e21dcc20b40318126017419680310022220c192803304d20834211803b0506182c20e80e7024e04740a281ed040607fc055420d81260174018803304d2105c03880e7041909a60de84a6841b024c01880331106083c0a281ed03fe28041c885a5071a0ab436286d10ba21b541ee847f086a280c26d4033937e0e040c784d503da038c3aa4031865a0cac53c80310066018c0e8822a840b02f409c812c818f00cc01a8418818716ec39740b18de61ff437d4093864a030c036806b01620174049842304f201f417f80c714fe00443d882a0818f030c02e806d00d6024c211807d05fe09e4058832d0656019c3ed82a104d20b94357897709e5024e06180b100ba031c0498771065a20e42f684f10986223c2eb85cf0b561e34102827d006a0e0c0f78179028a07343168aa310de2564385420581621dc402e80930bda13c441c84c30bae217c196832b00ce0e0c0f481ef03e205e40a2841d08f61fa425640939152024c10240c78656031c058805d0186106c195832d00ce17b441c805d0fb6083217dc8e50df5031e02e80c308360cb4058806704ce031c17d8301076e0e34262806b10ee04d4445858f082600ec25e80cf039a1a5a106c6cd075e08322c7c30909a22222063c0b1018e13160ff858e818f030c035832d00ba019c3ed80bf098a00ec2f58305071a038c4458135018d17ae061806b065a017403387db017e131401d841d1112080c09a80ab8156031e25e80c70d2d131602e832d0186019c058826706120ff420a888905fe13441db448f8c6a123a20dc32d092a0cac32780668187030c279438b883210540dd84a681871dc4061420188fe1c2a0f1c3dd10d1030e058805d065a078c06184230656131414d84a700ca2b040f38201137a056a14dc41702ce051414d841a818701740f1832d01620c64195828304ce13141c984a70afe0194560838b076e26f40614393883a182c0a2829a81270e44500876107261d540c3809283c7291c23482bf09aa078c1c645bf8d961b2436a86d107ba271a2ddc6930df5166e20c8653082902c619280b109e50e1614185bb0ef902c602e841f016201ac0368309070a09e419f82ff0542097c53f8a0111110ff6182830108290e16196832b156a2a12184c41706121062058c05d083e0e141fe801301610ff620f87710b4a038c32583fb07fa1352058c463084e166c26985d30162110a2cdc46311fa0fec1fec25f14010e1602e841f0ee20e14009859a870b0cb42d280e30c960ff41fd8385129216ee55a84188b4b0e3416482d91241166e23184270b760fea15cc8390b2a13343fd82b88b2301ec0e7458f83ce16364f781c28aff01940f745778022234a032c32d03120cac032457187fe06941fd42b990720ae22b5c1bb0889145630a864d0d0a1452299c60d0c8a19f428a4527955a07b216fc2a9054e0b7c18b451192d21b7226ec33b0e6d123e39786f71012101e4158968876f13541748a00841b083436a438587f6135412d8a0080bb) (ReplayFast.packedGroup 6 0x59a161c4f5014a1c7c38880950e861a4432c80310e56195c161873507ba112419a84fb076e15a42b7878f049a0d2429f850b0b0e0dec1f6891d0106006a161c0a50062025448c82a38e22195c38082a3102e091c19c85888547195c0ca899e8483029438f8711012a1a4432c83e907ba112427d80e70bf21cf402e865713e5089e01d8217814e0dbc4fb80ce840b054c0ee873d084a1c0451a81fd8e3e195c42741dd863e01720cac41f07f6111c3f885b9107e205c35680170cad062602e841f0771059e38084f5062a062440b816710be156c4b4828d08f609ac45e873d00ba0a3c32b843f152e282c51a4189919a1c420b3c56f14b9051e0e285c3014e069402840e78e2229c439a40c782122bb203cc49b160500d622584530bd6189a011c85f03b9007e18f801f006a008c02e80790926031c45e8147042e039a0a3c31f00ba09e40b340e78046031c18f805d083e01e42498417006a05b40a083ff048e0514220844701ce1b643a786ca818f0c9418f8023006600d400f805d00f2039c0a380c70ba201720a3c8bb042e089416188a915ca07f2063c31f0046007c02e8079092600cc45d832b006a031c3ff82270506047420a84bd0076033434b4079864a0c7c011805d00f2107c01a8147032a0cb44d9849d031208943ed820c832b008c03c85f7028d062620f807d0ef60e220a3c0790046051c0b3c31f00ba107c0c483090efa0cb455a4147863e008c02e8079083e0cac1968384818f0c7c019847500b901e61928023063e01740638423028e139c10687db063e008c01980e700f20cb40a384e700ba031c00f81950bf2203c0b34195863e008c01980e71072051c23d84a715ad059e03580bd040a04b402681070591051e011831f00ba031c2118079003e13b4112832b065a105c55a86af0bf22042063c0e7004601e418f805d018e139c195832d00c61f6c0a3414d85ee1c3a0a3c47b107216fa07dc2410505031e011807900d6039c18f805d003e13b4112812706560cb4141803b083a105455a84bd15d620441c94079864a031c011831f00ba00d427380790187108c03e4079863e008c0198035018e089c27380e700ba007c195832d00f2019c0b4830110020c2413584bd0076074407d8789032a27740a3815b038a02540a683350ade21c4285855b0baa030c5558a8f05e61cca07dc38d054603ec406414d90721c3c56685d710be0b12063c023063e017401a801f09da11ec24e8167000e002c0048423018d039e2778023864a00d4073814d004613dc1de86c08047039c0a6801f063e008c01a82170dad0ef6161849900d62bcc222832d0ec212342cc8a48842f22ec249822500f105360738035029a085a1dcc3ff02a60832073c4f7063e00d436b80e70046087436081ff137a07340e1814505f306740c9404784e2011a073c6d701ce1cfc1dc82f90d810ee600f80350e620f7436083b90f8a0ef4103802109a6148a1dec49d063e1c343c186fd04f2200453f43bb8892120c0bf84af14861dda1dcc22505c21aa21dbc8b50b2e114a17cc6d7065a039c01a832b05f229fc03187c485f305a40a9814715aa0652170c0b3039d039e00f80350dae287410e849d078e039c0f782e5028a200a16bc3150d35077618784b682cf001c2e2800b001216b41db88e8806b0c9400f831f006a017446f81b9063e017424f806900da29e420b842305c100d601a88e680cb25a437c403589ee0c7c1a3803500461b040ff806481d30b5c4bf4035803e237c11186d6803f0c7c1d183bb077a03a42e282f900de001c004801f006a077402e89910b6e0e2447483b90cfe20f443789cb0bb216b4123883f0846059a1dcc4ef03b90e2620f859a83bb03a43b1416791aa0a92074c38901d20c7c510805c81d30ee436685bb063e0e8c1dc83bb077a06a40b380e909360e2402e84ef0afe077418f805d0f3617542ec88710aae20fc1998817079e091c364830f0eae0a82215c0290a59077631986690dc217cc135834b0aea155c3c787970b1210ac0ee45f3917a166c37284230dba17b6128885a8b770e2427786d883bb1e54376891d06660bd41e782d3122616ec0ee40c188c6030421345eb849a006c4e6459f8b3e268a2ddc91d05ea270a0b3c3890b760c7c02e849f083e059c20b45bb871216ec18f805d14421b522ddc389063e01742bf8a210b7617462fc86968b77288436884490d920bcc3d085ab8b621fc22bfc31f0712017451086ca871315fc1dc831f071115fe51086d687130e24011416782ce29e21c4c21f071215fa2d2c06900da02ac45d458f80720aaa2a9c223158913c63c287b289b710842b8412395ea048a032c06512cd0b4e16983ce899b1d041ee8732842f085c3e24123824613b2262c15511b90f961f2884c897300ec06244ad85ea146a253c79715a1125e50e816c88eb12743dc441b80f6075217dcaf70fee1aea17cc3bb077a002a132c86d0f3d07f624a8aee82571df44698157009e0992071ca270c01024e24b844480670174018803300d60ef411080e709da22ec277847b065a038c00881e903de0c940f8809302f2050c0a281fd039a08142fc8283038e106404a841f02561c2c38787e90e0d04ae41c833512d615ba071c0e7044204aa019c03100ba00cc14d832d01c50a6e0b4880281c700c4019805d01c611d41dd8a21078d))))) (q (q (q (ReplayFast.packedGroup 6 0x43618a83ca80630c7c3318667021a0c9402e801f00620cac196898d02d207440e680b314960a0c134860a821b007c3318667063e0174018810d0c1e19bc20f8407041a076a203c6e90dba11fc203895c8cdf043433786e9115a1b92337c66f01620b2437b466f821a285a307c01f0db50836307820c8ccf0c7c2fc805c8c770c6431d806b100d198e00f831f0062219418f80b70d2d197e018886484ff09fc20a463f837205c21c9c69500760da418e83290725174635f88ad0d75062e2e1818b0ba118d624c849b000d18b615a84c28503299c14088008c4f1a8430686ac836b118c1fd8427124e2a5c031890281f70ac44ff4093836a23fc07d80928c4b0ea438245098e2e142438c44b989720dd2311c7f90b6507ae3cb857b098e0dec0f880d103d50d0e1f3857d027a102a054c0a90d39030623188fb01820d0a2dac9510b6a25a21e5c3cb0c61187e35b87ef075e007c362460584d61812307c011127118361d487a68c0b11ec45e45ff8d1e0ff40d34343868613521cdc01f0735027604e898c88df11bc504450d8a1a25422f9c8a50b091776056800887130e240e142c3858609d418b82ff1179168e50d809d01c217740f442c9859225a22bbc011048a26a2197c05d038e141c0468117065d142e21282a282530c1c0948006894f069c182844086130c2420c88bf129215da0b1c05d0e561bbc39e82f50e3e21440b142378aae16244a8416380ba1c0411b85a30e6a058c25388470c010bd646887cd0f7e15aa0b1c78f0b0e15bc28585690a7e0d24395873d0d221964310871f0cae0bd44c08047105a151c480826f062607040b1845b029517ae22083050885174619383250b8b110422282dd058d170e19483271319168e212842312361cd22b2c21912c9158e1b780a501950aa621185f906ca09ec01c82a90829094e02e81fc803b0f6c1268253003a204c3d784850f6e14e452d84d9027a17842bd837b06f2021c17785010ac625b415b44d389a61c8229dc6f90bda1cb227fc48513350bb617a83cf01ba0bb42b2416389fe058c29485a3015e14ec4b845bf8782001a2dec6f10e0a1c0c2ddc951105e1f7a2d6c55710e20cd4561459b8c12165c4dc84bf06b202ea2ccc7dd0985165e4dc8069024e11e60b781cc8877063c0f643f19256130a1c2c6ad05c711fc35341a5834a056216dc6ad0d42002434f419d85ba24dc0ce425b834a11e2115c3f10c19067621d8414832b05040b6419392e61e1c4bc4167876617fc4b941558be211120a3c01f028e110421f8985009e24da0a3c01f08ca119c49b8985088904de1128006821704dc08740a984a21a6a033c8ad0e31018e0ff8063011a0712031c06303fe02a403381c3038a022c2cd406783fe0714033897708de118c0ff80a900c6022c02285bc8153019c4bb81ff015211b40a340a9863e1662033c4ef00c607fc0338993015221ac0ce8341039102a6054810b038902a605481c480cf0e3c018406383fe071404d81c3127a00cc0508195028626340ce805109de05540b380630cae019c03481930eaa0af421f847b09b2178c43881ff038a028449e8033013606540e18143033a13bc0aa806700d2064c3aa898d00a225dc171806b057a10fc2548205097a0fec03185ac840b243c4f7406781da149c11581e880c7071404d893d00660da4193806700c60f24307416789de07fc0e1893d00660714050809b032a050c51a8166832b07fc2cb416789de07fc0e2809b014224f401981c302ce1d544bb899307360b8c4f783fb083e08120aac4ef03fe071404d80a1127a00cc0e182db02860674541805102aa27bc325825b046e0fec0ca820482ab07fc0e280a1038624f4019809b05b613bc1c286570b7605544f742db83fe26f40f6821b01d905560ff81c50136028449e803303860f5c0a981550c962a0c4bb825b05b60fec20f89b9016603b40f487e3041e255421f45bb83fe24f401981c3038a026c1c284ef0cae02842f185e70aae20fc2dd83d71232054c3258a8304b60fec20f89b9015a0d3c50645bb8bc621c40ff893d0066071404d838509de16b632b80950b5a16de19a8704870b0e143e645ad8bc215ec0ff81c306f603442cdc9ef03d916660ff81c3038a18144f780a70b2f281c4de457f917e090c20c456b802e0da408e80b5052e0d822aac88d0e0d14b642f8968876b118c482406f88d22be2005c31914a900264bc83b3118d001e004800700161a2c03783b485bf012c0c389da85530b7c17f82a8877b0ef41994523889e12da27dc1690111006600c84d8823b242c468811d091d134e382886f0e510d0e17181c9134e0d0c1cd44a7812a029419a871088eb19e400f869085e30004040837d06f60bc415b4453875e0e9436d801f0d9d0f2e46585e6878f1b4c36d848513d90f160b486730399038e195820d02d222fa044c6010112038a086c10d0d8d0ef637f82510e650ee61d486ce820f0dbc06780cb068a041c4a243b788b227821c9c0b514c90e362aa834913050e260aa8050870b0c9c55a81c2852f0a5c01d433986ee211a19bc93d014a134c010825d84ba0d1217bc7e7066d0b26415884a858b17c42b542c384ea096415242a380a2192c43d4241878a007c1e5418988420fea0b3c0a5012a1d0c16186ef09ea090439a891905460284052805d0bf213cc0c4864b048e) (ReplayFast.packedGroup 6 0x205c1ec83ab01ea18422e0c1ad0851132e37c847d0df506b62128839084616fc2ca81ad0e5e218c2ea886d07da052435f81c7012a070c0f886a70fda132c38541ad884a20e421185bf0b2a257c23e848109061cf439688630fee175443689cd0d0e05243698423084a1cb443185d9107e071c0d687170d4a12b63058116835b071c04a81c303e2007c39186490d020a241d284cb07e206b425685488b7f1cec23e874089ff02d446889b9031e220c1b38a3706061112244c41f07f5121e27f88150f5d03f607e800e842b122410a43bf8c0226940468a25136d0c26464830886bb253c1918793031e0c044418007148221e211bc3bf0b7d085e4c3830c824315ec4c5411583b60162047c0a506de085c4a3400f801e0484006400f811e048400740c7890e12ac1ae811480b3031c11b805886ff01242c3405980b21bbc36e837f0dc213bc307437f8d8e031c2b6869880b317341bf86e5018e107c36380590752186a02cc37f0dca173436e85c10dbe031c20f85f30dda1b1c02c861b81c61b8a2f9c6dd018e107c2e089270dd200c437183a90be6205a2e6c37f0dca246434c437f8b9a0dfc36e45cd8d8e170436f80c704a20c54199878f0b0e173434c856d0dc1183e2e086df0dda13cc00f86e3074a01622e0c5c10d6117ee2fc811a8b831b1c0638699026b17f41b780a50076032c10b8827016604d22d5c3230b4705a42cdc1cd03a2049c05d41578282055a288c41f124d0dfe06382378bf21a62063c699046e246406342378d8e1b7411b805d0dc61b9c42886e10d32016e1b4805a820b0cd404a810480b3205c2c4858710e21e5c2bd8058820b1d644a3810502bd0d6621287ba846f0c7c1bf86dd018e1b9c28886ef06b209b400f86e3046e26021bfc5ef018d0b561d288351305031e37382d5018e0dfc18f86e286ff1b9437386ef0752121426c85e31026179442f85e7107e1b9c37784850bf618cc1bf40c7818e1a621d9c3a909fe178c438801d0665031e1d980c70d8e0bd435843b3818e1bbc373805d0dc61b942fd86330dc20ecc1d884850bc617942f3881310be20fc1bfca69095e12d4149891d06fd031e27786ed0dce1dd457485d710be031c257458f86de12fa288c6e30dce12142cd85e510be12d4288830f084a24641b582610b1d166e1d483b08b33094422d89750b550afe5408643009a0afc31d42d58dca0b5435885990dda1dd4257887f0b6607c443689e90f3d166627786ea85ab1bac063c47d0dd211ec37284ef0dda218c2ea886d0d621e7c0a481c3018e071a02cc5fb066a131c07c833309860b5433481990a26157c2978379046a20f41bd837905e2037402c82b68973191c1c0c15306450d6618e86e0857305a4191412b89820ae202dc56d00b50496191812a8247049409140e3864a038a05bc31f016d0ca6249843e81db0e040d7409f813e2632070c0e113190396072898c8137026c4c6408d811a2632048c0911319003e00780ec817b003c05e400d801a03b205dc00d0175053638486df123e053218bc31d0652170c193835903a2073c2a98ab514ce24bc18b89a506ce00ec08e84b886cf09dc1b38360862f0c5c36044b9940a1df2250c43d0bd50d661ac85c3063a02d402286a90bbe0e4a0c5ca4b045206f40c543c186c20f041df818a887b041c23184f680f301b4034824100f10fd639483a50e390ec626c863115290bf634d8667102d0a1e03680690936062a095c12b047e234a083c2870c96041c05f82fd076210941b2884711a609641f9c98d012226e21d8c0bf07260bf408380bf0c96118c2238847076210f438e43b186ea0ec435c83a509861754438855715860ccc123899c87631cec1d8872885fb118c3258107017e111c1f982fd12320fd439d87290e3a0ec642883b087eb0fd421ec6f307f3252c26143f580761ae41d284c30baa155c2d68971012a02b406543f3817e0c5e2e08392843f0ccc34e4107863a041c1b782fc820f087c08342c5843a193a083c2c5007624fc17e80a3020d0bf605f8694858b2464212836b04c200e449d4287817e1aba10fc3f3097d02fe331864b127e11942318447058a02fc01c828703f60bf410f8425062e170c19183990b46263411f8243054a0c3c0e28095087a0fe41fa443d8e3a166438143f9874a1c1425b88e106690fd62e383ce862f054c290864f14ee05c210fc28708ca07ec233821f03d212840e2421f88ca198c143831b03f60bf4162864b127e118c31f8221043e13a4290800706460e642d1898d0486091418642fd8936126421e80070442079a143c3f5017e00e4162866308ca0f7c25f860907f2170c191837505fa0a9412182870c7212e217ec31705fa12e65458a2886470c8c30740bf858a198c49f8463088e028448c83f5155e12fc00b82270972024436c80bf0c36130c09385d709da217c23d87f30d910b16331846708ca0fd43048597137202442cd898d07ae09143378223058a0732337c191000e1264222466787521a82331c46309e5192e23182688ac7001c24a807c80b702d401d805b023a299208dc03b0ac60dbc413811b1015183e190898c8c17234410e84f283e7133c0f9864a8b27081c0e240cd839e03340658aeb014604d22b6c0b50b26170a229c42304f61e942e14407814a251a196c4530d9909a600f84f2841b1bcc38a856d0e31)) (q (ReplayFast.packedGroup 6 0x115c49a84b681d30a4c3468661051a03a401d82af0ce2023c32e42af851a0a4c157868c81d303a433882af86fe29ba074c0e9092607f2149c2930cfa0a3415786888027109c009846f08c60fec347816305b22a5c4358a808027004c51f42af89de0abc127831f035a06d2157c46307f6109c03187c70bfd0a4e1468689097e198432e866506e219b401d80e3055d0a363448293007e0104029805500ae00f41468533084619b401d866100c61994157832b016e0c7c07684a3057e1d542688a1a855f01dc33c865d011e15b43388a150ce90a4e01f804100a6015402b803d051a14cc3468689084619b422b83f8851b107c3444283883a28cc0e842798ca218643a94265891605b212cc311074e0f3a129c3ab0525087e1f081bf0a8d074e53681d282530044094418b8cd6062c0e6420791221c2a0d6c4f3034f207c01a8425034e081c12781ad1232087a127c42708c6174c1fd84a70885087e32b803909b21d9c26c85e30bce155c41f869f079e0d2c187826b054a091c10f42078cbe069e212846f0a16081c0e1842508de142c02689190072054c0d382c30bee12fc2cb89b906ca23aa0d3c42508de054c2858207013a07120b1c42708c61a3c1fd81a704be0964036848d025100d601a82af02c507f621284f308c61eea073c0e710c5058e362803502c60aa401a81630bf21b6c2fe819882c71b6c279803502c60dc43564163806a12fc0b183370d59058e03181630d59039e13285d4806b00d435640cd806601742888030806b1b6c06681fd0e0200d4129873c806b033401a822d0e92039c0dac41f0369039e066870103fa1c7c18a87110e6a039c50a83330e5615bc42f855b12d21a4c23d826b0d8a2004300832b0135033601d808f0b1e1c040fe871f006a13cc18a80cd0e7a10a421e826d063e1cac32b89830ae615e423d855b08820a342e9824711f5033601a803b06de07f41918321057203340e680b31466200414183010ef2292a0fec1fd063a1c420fec6ad0662016c36d41998b460efa094c44108860c14163405f83ce086c10c8006806b00d42eb885f0e86008c02f833b0e69017e01a85d710be008c02f8425006208b43a48129033100d601a84f303331c440cc86ad0e861cf41f1803100460c7438f865703fa210c38041fd86de0cdc36241998e220664211870100621cac01189690b7220fc18e89510e3d06660cc858f063a16aa0ccc6c50bf61ab201ac743006a00c41278129866209e409487350e86008c0cc86da82530abc13c873d06621c040fe81290db509e63a1802304f21cd417b870106ae005c35643578e561c7c4a885890b1621c442f8333048e122422387f284f30e4417b8700849f20f43a4403580621d0c01a87350892008c26187490db60cc439a83dd08921f64380842303331b1403180590e560f7422486910c42196425785b30b5e21b422a83ed0746195c0a4856b0a0d00d619880350d8904a6380805b0c4d00d620f842500ba1c0454e873d00c61b6c0b186268047008c0cc85f9006903a612788d68047008c34b40b180da01a4120838280470d5c26084f306ae130401a8199016211ec2fc8039025208741118225000e0cfc13c88390bfa2aac07484e90bae008c1864129833211ec05884ed08f610544208129039d0d5e01a819906ae13bc2fc86aa86af06b401a819905ef17e435642e389de1ca2157c9190d59093e130832302820ffa113c6f30e3a1c0c4378714840320f43534035844e13bc0588201049e089c00f8035055e1c2c39287410e3221bc4a8837f0e5d0abe18a828f0e3a1ca41fa89510b0e162c2bd885f06f210c425b428f88960a3a01ac6fb0c6e19b437886f30dea1bfc241848113960e94225883d07e217542e785d905660abc43688710a7e20fc19a837b123a0a4c040851b006a2682127c0b10b1e1a6c058822709de163c00f8201062a1a9c34f86a10d56254422585c6844f06b405882270b1e1ab2113c1ad0e02080438f8315033211ec38880310e56195c4a88a150b121cd42ab8757117908060cc80b103c711ec20a8357097d06660d6824f033213bc2df419983c606b4127847d003e02c43538017097e06641b886fa83c71a9439b844b035a093c00f87230162005c25f871709860dc41d285d9138a132a0d6c4d7070a02c42c78031035a11fc4af847b04020b8c11387190bf2078c4678951142a16244718557117a09ac44c422792be0b8c23f856d0da906b623f872481eb1e843c782f707dd02c605884d711e203d403180590162257c211803108fe1c941d488cf079502c605884ef01e9066623e872510a21c62058c743049e107c05883dd0892108c380803b0fb21c44356808f0d8903d607a841f107206b40cc87410e5e089c37d419981ea107c41c81ad03321b0c359828f929620f20ccc0f5083e06b441c803b03321ccc26686ff0fb21c3c04786aa83330664351869b044f252c43141998076023c26185d50bae21b4438885f096e1fc41d086f71616273207ac1ad12be16fc26585c10076093c00f831503321cdc24084830d7a03d411386a483330c5401d847d0c9a185434287250d4e1afc113870b10a21c641b481050ade1e3c438885f0b0e175425b81f5098e0664063422786de089c203424f851e1cf207ac72308961c2426185d50bae17644e5887110be20fc12783350a46) (q (ReplayFast.packedGroup 6 0x125c4c240bf83060a9c32b80bf0936126400384e7065a0b8434f40bf854e195c0c183a309da187c11788710d3e0afc1968703108e28741998147048e22f405f8ae2845f0a9c32b83a30cf6115c30f84c30bae176c42f850f095e12dc23d84ed041e0f34117835385560cb20c1c183004620f451685d685c703fc00740fd81fa0712155c1f103ee071402c80fd843a1eb407e81ce854f007c116428f91d62afa0c1c719027f0ebc1d28035003e01fa077c39510d60e3c50080ef0305046638e88630e2901fe03f82e30d4204fc39084570232130c2ea886d0d721c1443786f50bf21c8c3cf814910e2071c04a85b6823304fc35c811909821a8404780a506de00ec2c7829d127a071c1a289ef0efd09460c3898e823304fc3908457004618b203fc4f300fe0464382424180c60d74191846b02d206660c789f082331a8416c86b880ff1b3c279807f0d72018c17a86a080ff04fc3908331006a195c03f86f504a204643cc87250d7204fc390871312a61c8c0318199108e016430082c90142023423d8755048a10fa08cc13f0662134a03fc6570e2600d409f872104821c8c03f81190e5101fe3918485027e1c8435c806307621f2c03f42418bf21a820cec887069505562b883fb055605543e8847682ab0fec15582a708ca242209fc13f0dea2464350413f8d7204fc15f86a0827f1a8409f803509de1ae41448729051e1c940aa841f020e067454b8401098a054c4b1824108821b3c0d8880300f20642120c4e7039a1b3a0cec13f006a13bc35c82890e520a3c3928155083e041c25e803b0e0a10fc23d89690b6621c40824155827e00d427786b905121ca414787250e0a005c389815507f6091c54b8333065215bc391855b10b9055605f846708ca0674249886107ae05520d8c919063a016a0bdc41f057904fe3e486b900c60164350891900ea1bd41648023090a06d4391406d863a06b2034c06d00d2090209ec13d027e06c207dc17f02f603ea1a6c76f0399010e021854c85ef0bdc24c81368677027c2cb88ea866f098449d4311826e139c274830c85ef206c11442f3849616ba16cc07505ab0dac19b41a5834a0722161c21d08361eb215fc0a514460c8a033c0670e2905461a2886b02a20c8a15ec323063a05a42bf4137844604da15cc68f080101fe0e881cf02ba01fa13cc71b14ae0e9400f872681e7163422040538af61e5c41e84c3098e0dec1bc845f08ba03cc11c82ef0086014a074c1bd01d1031e06f802c807b00f413c4027807a009c0634215804e00f410a40fb807a009c07d42af807a0eda00cc027007a0062146c03d085509ee01387d684d3009c51e40d5804e00f406a424b804e00f422a401b804e00f400d414b807a009c0a5423b804e00f41254005804e00120fec02709f906f601385008313009c27c4177804e00f43a840e9804e00f428f40df807a009c28d4043807a010a049c03d0a0500b601e85128057111418185c48053185c26140278ca200ac32480270c6e17e431440278126196406f863d075e00b406f863d00520d4c2bc855b0512009a049c28901be18f4014802d003e19041d2834d012615e206fc02b0c9218a42b6862e8127156c013402b8ca218ac06f8659012619140158119090a1ebc32a85a100c61794425863281bf024c322802b005a13bc32a84f110c5024e3158629012618f448c803b023a18ba049c0930c82100c0158029005a19441d283550aea15e42bd85a10f66102c206864507c611ec32681071311024e328840303b901de11a854b0ac2095c22882b680e7066404489b880af292c11481bd012501560c7818701ca037c15e80508093012411340538ace0ada027c3ff04761df2024c34b0aea155c3cb8589102e218c37b4041809e17c201fc0e100a100f634480490d1a0abc074807300ba19e40298055007e015c01e80410c2212143c585af0f1a27b2039c073063e19e203ac03b011d01ce039866d00a6015401f8057007a01040748611063a19d41c68a9880e7012434682af00a6015401f8057007a0104074861109ae12143c585af0f1a01cc33e81ad063e07f433c83a911b501ce0298055007e015c01e804101d21844242878b0b5e1e342d988130f5e0574332885303990126039867502ee130402482690cf1012603a8077074a17241ea844708ae161c33e842506b20124338417780e619d40298055007e015c01e804101d2184403a866d139e0b5423a407380ee29bc2c5885f096a06242ac853500a6015401f8057007a0104074861100e601dc53785870b161e5c42f8863096e19f4223881f0cda24b41488247080a05dc20041898cc201d403b858907aa0e8c32e856b0cc905de0a4817681d31a2401f80570082015401e805301d214540c4853307ba0a340a480770046112431184b083130a340a480e900e601dc0c4866d0d12107c011827b02ee057420c826b0aba1e2a0c4c189051a05242108073083210540ae847b02ee09ee29b878a831303a413d82b90d1219c433a807500ee06b401184d708ea0e941e885890b1621c442f8333048e12cc0c442b98bfa1a22146c28d0cc10abe2778690852713bc0d6428d838e19740748689007e015c0208055007a014c28a80770bf202943368671004612d42d9886d05e619f420f853081d31a24149868d00ae01540298041007a01dc01f80e90a66) (ReplayFast.packedGroup 6 0x270443882ad053a0a7c17481fb02bd0096116801f00fe0cc40278049066a0254199824708f602fc01c84e7004a01a4423887303d615d42c38077879e1a7c1878805069501a602784250c2e20c456b404f808a1aba024c8710baa0802023c0450d2e17e4022822d008e107c03b84930101011e11680c3008a007c02384931176105420b80eb009209fc11b81b3005501260348264808f030c0248017008a08b41988069008e22f44308195009d012600b822d093e01141988047061218240b6857e808f0cc405f80230982185c0248227132e011a061c045045a007c19884e70186108c3d48417108e28ea024c33109820122061c0c3045a139c20b822d06620114061801f1476005c42340c3845a139c022841f00ee020604085d510e203e2040c4c70986184c0f8844701e501de20f8023005221f420f80c4808f08b400f807f09860fc42ea85d70b9e176411c887110be14fc41f8335066612bc1bd891d01020b3c011842f05d90116116807709d20114023856d0bf208b403b84e5017e00ec0e98307060622f420a8677097a130c2ea85d910e220fc19a83d3012a04bc0674077808a011c1168077093a04dc0e94077845a037450e8045008e28442b680bf003e01fc03b85d50b9e1764438853f107e0de415680c2818b185c25740c3808e08b4022856d017e089409b801f0662030c01d833507a60f3c04a812f061e0314188884704fa024206ec4ed0459011e022822d008e0d7c1168045115e011a057c0af026e127404c40af839e073418b84fa81330a042e14077803e2b340a38ae8808f0114116801f008e131c26181f1088e01dc51081c301fa12345668493088101de1168045008e130c22384c703e22b4c43182550d76174c49440478bb220fc05f869f079e0c3c2ea8045062a21c419982470aae0d2c34d826b05410116116801f00fe045c05f8047008a01dc2ea85d70b9e176443885570a7e20fc19a837b07a61a7c12c808102220d3c14686a50d46115c55e4077808a08b408b8047003e2ba4263807703e203f2022c047022e0cc405780450132131c0f881c51372165c147409987d202641168117008e0cc41ba8289017e007c03f85d50b9e1764438853f107e1e5419a833306f20dec09e8081059e08d406e827b07ce1a92057c0470d2901de2638ad303e208742c887ac808f0264116837102fa011c00f82ab0d65011e08b809906e205f437986f9017e08b400f807f0662131c41185d50bae173c43885570b5a14fc199834f008e23d41bc82cf022602bc146852900ee2af20bec117017e05f40c4c821098d05f604c8371022e02fc116801f00fe0cc40f888170b12161c2d6857b012a0dec0e280d10f5a236206ec4c7104617542e785d910e214fc41f8795066a0ccc1bc837b04b20b4c40b8081046a044412b827b0a9214bc2af80df01ba0adc241817d0b05026604c822d022e02fc00f807f03e2062410888d90d761eb4068837b0a7e173c4314211803e0aaa0c4c1f1045a02fc00f807f0312161c09e85690a7e0dec06887ad03ee01620c4c1f1003e01fc3cb857b09860de41bd8447055a03443d688d9159a12fc0e183f7057104f60f880bf102e0cd404a81c50759026608b80bf0662131c2ea85d9107e205c04c85df0b5a208c04a812f0eb21a6a095c69f12321bca04cc117045a130404c8af70b2a01e40844099845a007c03f8117017e131c2e78547098e173c29f837b010e0de42ec883f0baa21c42eb88230f2a0cd4199825905a6044411a80990a4a14bc2af80df0312037415b8483042204f208bc22d022e08f400f833109821a542838149055604ac084824988c2170a08bc33100b608b400b8369016a08f412484ff022e032c14b83c109ca0d82124c0230052185c15a423d862e08b204cc5d50b9e1764438853f107e0cd41bd891d010202620fec5e7107e06f640b86b281bb020407880dc81f31b243b686d0812713644438898805b1e3c3cb857b13b20ccc263883d049203e4049802d037a157c1784103820604e200cc5750aae1e3c2f18333066a093400c41b18b1216142ab878d113218144cd402789e6009c355403783fa1542013c0371186009a01bc6d9004e108c39d84250e660f6c01b8741107217d42d9886d10261d740b983ec806f009c2118037084a01e43618109803e06c40e181c70342042410e8803039e05bc0078386836327bc4dd81cd09ce111422082dd04b5068600f81c3038e04245398aed04160f7c24c819f10ae110a01bc037004e108c39d84250e660f6c3a088390d8617d42d9886d07da05240e384ad0d5500de01386c30b860c9c18e8037029f13942738499069a073a01bc423084a0b1419789ef029e11144fe8440804f1aac37f861d03421cec01b870f047a06c439983bd0f2216643c784590b0e009a0d8c1a10e761bfc00f807f10a206c438e423d83421cec37f801f00fe00dc38788510e3a06c437f83bd0a5a15ba0d8c1b10db100de18e86ff03421cec18a801f00fe1c7444289830af2156c1488037047906860d0803b047b023c36141a18dfe1c3c00f831500fe06844a8871d0ada1b620d0c5890b1621c442f8333077a12dc1238447091101a603484ec830708f41fd40bf817e175415386570c3e0d4c26340bf854e01fc1d280be828f107c24988bb0b4a22f443088a3126e10fc0d08445141e)))) (q (q (ReplayFast.packedGroup 6 0xe402b821b10ea001c17f82a5047e0fca029c21900a5015e0ea8005118601b4015807b070e015a036c005006e00cc015884700da13bc01a83c3010217e403e847b011a02b416d408d80da073a03ec841082a01f413a80e5012207a4096820302710206019806300fe135c32b8071037a16242c285570f1a024a038c7150e0617b4379406d806600ac423800500fe083c10d8219043a02ac2b180350cae12541fe8415087e11141358243088e1d543af84cf03ca0234087812f02ce1bcc18a85c8800b00ac00284230066211c031807f09de00d432b83c300da07440e784110826083c10d807105be1adc4b985e10af602043aa889d00a10206026831b042d01b60488243048a01b405982831466072c21f81d308d22a6a036c0ad0d6e01ec4758009024e11ec0f4875f087d0016019802b108e26e4019802b108e001402bc03300ae07340c6816e800b00cc03f84ef006a00ac32b8847012208c405680370852083c10d821914ea001c2f185e10bca17a443685570af6217c3de8acf06f61214175820f085e03440368179000a0de2036c5eb0ebe07b2002c813124612bc16882b70ace158400280d702ee058428c40378056018c0198847049e118c20f896303a20244122823f076900ae277802b00c601b41c9402b868e018c019807f02020a24229802b0046165427780350752170c09d86b50d7a13642f185e110e2204c29c857b0f2a0dec1bc80870d761ed41778239006d00ae080836508a6018c019802b0186170c42a888300a613bc254402b88d61d7c0ad85c3064e063c55b8881110609540e5827706c20204015410180c60e4a07ec7a7090a002437940f984de09ea07bc025004e018c03f80f70bf2108c2298657004600e435b80779336178c2f388710aae20fc199824700ed03de1988025004e03dc03180f90ada1a5207cc025004e008c031807f0cae08340fe899a81ef018c20f81a70726211c09240f3806213bc32b80eb11b6179442f80f3064603d40a281df039903d601189e681e702f419140ef80b21baa075c0350e8d038624184ae81bb074433589b8819b008450d83888193087450d87ad001e073a062c0f5043e093413440c38b86063c2f5407f80fe1c9a05ec39701dd0206185881b079101a60c685ca80ab0b8c0f7403f831a061c02a800705760b0401f405783ce07bc101800e80a706dc0dd856503ce0b8c0ea402f84c2136c21083ff0f76014c18f81570ba6235c23d805700d205441a2849105ce0e7c249802e80d31084029836b0d8100be223802f020224540ed81ed0dde20943764057867a098421087bb00ae07cc23680391285015e19e842104c2014c0aa803912321b02029c2610646054c1ff404f8886110440d83050ca5007634b86af003a029415f86d10bf6046c36982d5038e1b640a480e6803b013c36886cb004a1b6427786db00a61b4c02e83db0d9e0ee41e385e310da204c00e83ef02e61eba029c6cb004a1b6427786db009e17e4364831500a60ee41e787c301f1014e36580250bf21b2436c84ef00661b1c19286db062a0cb41e5404f8d96009436c89190d9213bc36d804f083e005c36680cd0d9e06c44a8404f8db61b4c02e83b90f4d01264688702808f1ce4022c919057e017437c87090e4600941d4873b00c60434373402d8e1200944a6402980ae1f6c0d74025804a00b4014804f008e011419884c1009210a400b86968093041c02485c30022054c14a89168093170c0c78521088206ec0b8402d805200940278023005a1bec437872f007625a42d986a710e20da4082402d8052011c022883d0bae217c5264029808a17dc01484c70baa21c40278047008a0cd404a86d1098e17544368457038e05243c086d28053013c0f8802910c61754438815e8053011434b89190da1009601280450d2d0096014822d003e01fc02280bf004a0dc448c8ae90d9a17542ec88710aae20fc0404029808a011c05f802500b21b342cf86f903ee0622012c025009e02fc023833100521be440b81890b1207c40e280950b5900a60128047066208b405f801f00fe00a40c4881710a207e42c485870c0e204c2d68053068600b2014c025008a1b22012c22d017e011400f807f004a00a448c842500921e541998247007201a42ba8797040101a603b858700a6260436640298046011405f822d003e01fc01485d50bb221c42ab883f00d20dc4366808192e20cd41e980ad012a04bc06440698da220dc3534025809e08b405f801f00fe10bc0128069017a057c02288710baa218c3684025866208b400f804f108e10bc01284c1008e02fc1cc807f1232109408388a3017a282421f80510306215c04680e100d6042a012c04f045a011c05f801f00fe0cc4012842f108e126c24c80070442020448c8425020e02f41fd81e9047e0392040c22d004a126c24c800704420cc400f804f108e10bc02280bf00fe01a405e88a103ce020412840bd83ae07c40fd84c7059a17542e785d910e2155c29f883f066a0ccc1bc837b0d3e247447a823505d90206081808b025a02f455f4069866208b400f804f108e10bc3008095013608c4260822d03ae02fc00f807f066a15a43c78871069214fc2c385d501ee0de41bd811903ea020c17640258982013c1168045008e02fc00f807f06620e6457a802506e2246423880290c2e12fc24785d507e2) (q (ReplayFast.packedGroup 6 0x13242ea85cf10da14fc11586a307da0fac0a481c70386029c105831d032e0c8c117837b06f204ec11a82cf01a900a6005802300121654002803507520ec42f18813081205740e881cd024e0c7405d80648017002c34b8039001200a4005806100ba01fc01a83a9000a0ec401785e680730024014805d0016012401c804f00ba211c039404f800a10940b14039801600a40048049000a207c27780dd0172062c044402980160024002802900720c74027801d00ca166c0a0814502ca071c0e180a70a3a0bdc0e780bb103613bc0844029863a00a40058009003a12e42148065097e0cf43e9859a80d302fc2dd869a805313cc004802900d60d8c034406b897e0e04214406980160e0401380bf000a2ba42ec802f907e00ba014c1c70386029c00f800514e6082c19083df033e04a404f400b801600a404784ef0076015e052836f0b1e023c002829d127a071c4ef83448053002c004800500522464277802d004e009438380e702920682014c00b09de00a202ac7090cb616f2014c00500b2007c03f8009004e009438486f10f3617542ab898300ae1c0a00cc07f006a0ea400283b100e2178c2ab8ac315b60ecc29d400b806a0024002800b003a077432b802905b20064423875512c6165c2a181cc8053001402c852b004d002e00282f50039002600480290015006605085928017002c27780090032078c23d80230f520c7425e832500fe00d41d4869d005e16242c388710af60cd41bc8095055a071c1028444806f01fc1d484d90bce20fc17e401980120064014c56d00390066004800b0552001402c832500fe13bc01a83a90a8a00ba004c00b0012003a008c43701f610d2004c0090d3e135c004800b000a01642fc8077002216bc3c68019083e249c01880230cae137a00cc0090016007400885b30ab217e400280770e061bcc02c8715041a1a4c1358029100211ec16440118bf21bcc002807700221fc423d8023088e144422089ef0052070c423806f0041002e0048027004a002c38180770d3d002e005803b003a0474279831d015d002e15485f90d3e0026002805900da002c03f8009004e009401b879a80130d1c03680090032107c25f837509de015200cc06d00121a74035800900d200e400c406980121a8a00cc00b00fe00240078423027e0d1c00c819d00d101ae0368009027e1a74017858910e20ccc05486a280130074277803500da0d1c2fc8005001601fc423803b0052008c4cd80090bc602b42ab81d1039e22640b58a4b045209ac57584bd071500a62fc8005036a1804050809b0eaa09142bb868f15a9002e1a38005003e01ec2fc800b0062038c014803b097a2bac170400b803e13cc09f801f006a001402c86310bca217c2f1855700da0d1c03d85f900621444076832b06960d3c133826b015a00ec00584bd121a032c03580a106321d54321400b835e00c407685f90afe1f3c3f28415032a12bc24a8aa1088e002a03dc0b7003901b60368077826a17ea036c3470b560072032c601067626e2031c00502290186277804880bf00ec08e805f000a016434d806101d613bc18e804880c31214164405f8d7a007401d811d0d49015e012801d00b61a7202ac36b0359014e0a182f8809f0dac2128336805700940154049804e009434e402f85ae0f3a015c4ef004d003e27780ea800b0074002831f001e0874015802f058a063c31a8a41039d00be191800480570014191800f043a00ac01781d50aa6222406980ff02460032017c00f043a200c0a28055111100ae14d800f800a003c191401192d21bca007c22d004e018c002800f063a00bc2f78299031e12840158472801f0044002822d004e018c03f800f0482008c18e86b7006a17740e8400f806a01fc1d48011045a009c01a80530092003c02740498bca217c00280bd00c61354024846b0331003e10181e1001e0752029c06111b5013e008822d004e018c027843b023e2ada027c22d004e018c01a804f03de083c2e8404f800a0c740794049800a02f407a4011845a009c03f8035000a05740b48145122a0c74008803300c2013c2f0875f0af610ec068837a806700d401188db14c614242f2848710be1372008c22d000a009c18e83c3028a05040b48011006617bc131839d050a1344236805f06360b2c1864033800a041c191818f009d00be017817a8057014c2544005800a13cc0028027004a0874015834700921a72015c033000a009c032802b043a211c03c805708f1019601284c705561ad202bc005004e0094381803300fe00de2ec883f12a21bc42fc869c80570014013802b043a015c05f8033004a1c2c03f844b107a175c2e7885f0a7e17d41bd870901a202c401b82e480af00943858023089620f42eb885f12d217d437884530e1100ae0028033006a009c0128625006a0094103400580c61ad401580050046018c019807f00ae13bc01a865709b21af435b83b303fa06b435d4057800a00cc27780f7006900de0198846800b00cc015806300fe00dc002806d108e015c03288c309de00d432b80390d6a23cc034c0770d3d0196019807f00ca083c10e80350cae01c40c980ad137101960e6806902dd015e019802b108e01b401b847b00a605bc02b81cd006601fc107821d006a195c27080710bc617942ab885f15b62b0c1d9806480af00cc015884700da014c0b780051186) (ReplayFast.packedGroup 6 0x2400a8007005200bc00b80190a1a00aa00cc42108de0a8c02680cd0045005e004802f001a009c0028015005200cc00d803501de00e400e804507b600b4217804304a620b448e82590626005c22d84ab003201040b0889a802f0f6c023886d0aae005c0a540478b0216cc1bc84af056e158410a402d8072007400a803501de0014004802d0051010e2c485870b0a21c42ab857b018a0cd400b890111f100b60188001003600bc1ed803308fa20cc12582710b0a16bc129891d01c200b201cc015006a03bc004800d000a00e4018801b005e009c01983bb0672180404a83350ade1e3c0cd85870031008602183f704be0084060404385721314122819101222bf4220401f83fe007c161403f801207fc00f804a8073002403c8035005e0034249803906721344235875503221114122809d034900d6004800d03fe087400f8048805b037c15784ae801b0034012401180660004018847d002100661e983cf04b20c4c023400f850e003a006c0150972003405680230fda24f40d189e503a1003600680230fda029449e836d03460084435825c801b00ac00d80150032008c3f6893d0346056418e83c50052007413683db0f560d440ba8579062a224a000c447006a006c02780eb007e00b4000804300560054130802306da12e40a880a3001a0d041044043809e03ac0008055003a00bc02185b30aae260c02940438062007423e8968800300c402a801d00a20004015847d0a8216c44b44003816a170c1b38553094a04dc27640018512013c075803500a200bc0188055003a0f8c227844d00ae0d1c01385410b3a0f8c29c85a9097614f42a3856908fa00cc275833500860eac1d380590002000c159823306fa10e420780f1035608ea02cc2570a92153c139881c80870de41bd82b30085015e013801d006600a4002853909d60f942c0854700ae0dec2b48289066a010e12b80f10085015e002802b120e00a202ac04f01d6001c00a4053863a00a2025c4b903fe07140e1808b00950146011803500360144013805300150036017821d0646098c05e8141028613540ea81ef040602cc006405389720092028c00900a200d400d83170029014601a801b088e00a4002803f005a009402780eb00a221c42ab8333069e091c0568a0b002a001c4dc4051805e009401885810b120dec1bc8253010e10c421982b3056201440778015037e07640038037003a058428b405183fe007c00a404f89ae0022025c1ed0a4e014a024c1ff137a1e7404589ef0391011e0998131018d00d61f48034808b09bc1268768808315ec2be837b037e035201dc249004a002c2238035001f053c11b84ed143a04dc2f585c3087e12340c282bb00a2269c5404007800e003c0188137093a0894111802f0892006c19f8099005600a400288170b6a04842c34007801e001c01ac0310892006a003c025000e002c01784b900820b8453681cf091e287c19f803b006a033c04a8029004e00ac4d8895080830104276835b039d010601284470016001c01784b90672010420881cc80830fec11f8091039d001e1af893111be28c4003403f889600c2007c025088e124c01c821d001e1e74005403989261104194802f0016091401f8137007201040e6403f89261104194830314520aec180898515020c8c025839a807b1f340dc88d0801f2154007400d86ee003201cc377058d007e00f80c8800b001413c4037800a00f201ac00506e500ce00286188063001439f402d800a1d12015c0050df900a6002871a804f00143864025800a1b02011c0050d5100760028738803700143984019800a10b200bc34f010a020c25d853d06f5005600286d6801f110401f843e8017001427b400989ea001600e8009000a01640ed802b001e0c74005400f80121ad2005c00b00121ad401280168017002400780150b1e002c00f807f09de1af401380bf00121adc00280590f36173c29f85bb12020dec1bc80db00121acc21286bb05f6039c16782350035005e01384ef0015003e005800f0bf200560048694801f007c03f8009057a107c27780270c261adc2ec883f12a21aca005c063001300a4007800905aa015a004c0290012003c48c800b000a017403f8015004a009c27780350752007417a803311b605742f181d1039a155c056820f11da019a00ac00900ba01fc014800f1232002c011800500b205342aa84ef006a0ea4145400f801200c402e807f0016008c014800500b2003c00b8055004a009c27780350032195c26c804704260f2c07e83e90f4e178c2f088cf0626005437988710a82180c19981bf038203e2007c03100160024002800f004e00940a6400f801210a4018805d00fe002c014802d0df21bec364805b025604fc0078895015a03f2016c009085200c402e807f005a13bc3068034805b00a4004802d008a00d2018c075005100be00f807e805300bc27980090d4a007c03f801d00520024018805f0d3d00c6017802700520d1c034402f89de002c0188029004600dc01a4029805217bc1498048805300243528009001616540028059005e01fc0148331004a009c011801d01ba022409d866b039a166c107812709de2064114803503520ea41d884e30bc617840e0886710da15ec3de837b06f2036411c82ef01d100be00481dc805300240058595000a016400e869d005213bc01388390422))) (q (ReplayFast.packedGroup 2 0x440c0817f0566025c01b4003800a0024006802700360054282803b0006003c3aa84d11436008a001c01d0f2200ac011803d046e000a002c00d001200bc0148015002e001c00e800508c601e419c885102de00ac00f80210025001600e8005001200bc019803f000200c4077801987c611f417985f4800f) (q (ReplayFast.packedGroup 1 0x540008463001d00060068009000a000c00a8505003a00bc0138033000200c401f83e308fa17d407785b30b62006443885a7074e0eac19a8437086a) (ReplayFast.packedGroup 0 0x16009400480050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h20 h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u92 := (R u28 Z1375 28)
  have u27 := (R u32 (R u28 (R u20 Z1380 20) 28) 32)
  have u26 := (R u32 (R u28 (R u20 Z1386 20) 28) 32)
  have u12 := (R u32 (R u28 (R u20 Z1392 20) 28) 32)
  have u60 := (R u32 (R u28 (R u20 Z1393 20) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1516,(R (R Z2592 u113 113) u122 122),Z3916⟩,⟨(R u1 Z373 1),Z1789,(R u56 Z2809 56),Z4003⟩,⟨(R u70 Z668 70),(R u71 Z1997 71),Z3321,Z4112⟩,⟨Z1022,(R u105 Z2307 105),Z3737,Z1022⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1576,Z2676,Z3937⟩,⟨Z459,Z1846,(R Z2853 u120 120),(R Z4023 u12 12)⟩,⟨(R u71 Z723 71),(R u121 (R u105 Z2098 105) 121),Z3386,Z4133⟩,⟨(R u70 Z1093 70),(R Z2381 u112 112),Z3789,(R u70 Z1093 70)⟩⟩,⟨⟨(R u6 Z257 6),(R u65 Z1679 65),(R (R Z2748 u113 113) u125 125),Z3961⟩,⟨Z555,Z1890,Z3158,(R (R Z4060 u26 26) u60 60)⟩,⟨(R u65 Z821 65),(R u105 Z2150 105),Z3591,Z4160⟩,⟨(R u57 Z1235 57),Z2427,Z3837,(R u57 Z1235 57)⟩⟩,⟨⟨(R u71 Z303 71),Z1733,Z2770,(R Z3983 u26 26)⟩,⟨Z612,(R u70 Z1947 70),(R (R Z3236 u59 59) u64 64),Z4080⟩,⟨(R u20 Z905 20),(R Z2221 u123 123),Z3663,(R u20 Z905 20)⟩,⟨Z1457,(R u57 Z2497 57),Z3882,Z1457⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1528 u96 96),(R (R Z2616 u52 52) u59 59),Z3920⟩,⟨(R u65 Z396 65),Z1799,(R u56 Z2813 56),(R Z4009 u60 60)⟩,⟨(R u70 Z676 70),(R u71 Z2003 71),Z3333,Z4117⟩,⟨Z1041,(R u105 Z2315 105),Z3760,Z1041⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1584 u96 96),(R (R Z2696 u84 84) u120 120),(R Z3943 u12 12)⟩,⟨Z469,Z1850,(R Z2857 u120 120),(R (R Z4029 u12 12) u60 60)⟩,⟨(R u71 Z730 71),(R u121 (R u105 Z2106 105) 121),Z3424,Z4138⟩,⟨Z1110,(R u48 Z2385 48),Z3805,Z1110⟩⟩,⟨⟨(R u70 Z273 70),Z1695,(R u56 Z2754 56),Z3967⟩,⟨(R Z576 u92 92),(R Z1901 u69 69),(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4065 u27 27)⟩,⟨Z845,Z2188,Z3632,Z4167⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z2432 u112 112),Z3861,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z311 71),Z1744,Z2787,Z3987⟩,⟨Z625,Z1952,(R u128 Z3247 128),Z4085⟩,⟨Z939,Z2259,Z3707,Z939⟩,⟨(R (R Z1477 u89 89) u125 125),Z2541,Z3886,(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1536 32),Z2627,Z3927⟩,⟨(R u105 (R u65 Z409 65) 105),(R (R Z1824 u44 44) u52 52),Z2824,Z4013⟩,⟨(R u7 Z688 7),(R u56 (R u48 Z2019 48) 56),Z3341,Z4122⟩,⟨(R Z1051 u69 69),Z2363,Z3775,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1640,Z2703,(R Z3950 u27 27)⟩,⟨Z503,Z1866,(R u56 (R (R Z2882 u24 24) u52 52) 56),(R Z4049 u26 26)⟩,⟨(R u48 (R u32 Z749 32) 48),Z2117,Z3446,(R Z4150 u60 60)⟩,⟨(R Z1132 u24 24),(R u48 Z2389 48),Z3827,(R Z1132 u24 24)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1707,Z2758,(R Z3973 u60 60)⟩,⟨Z580,(R u6 Z1915 6),(R u128 Z3199 128),(R Z4070 u27 27)⟩,⟨Z878,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3644,Z878⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3874,(R (R (R Z1372 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z315,Z1763,(R Z2800 u120 120),Z3993⟩,⟨(R u6 Z638 6),(R u7 Z1973 7),(R u128 (R (R Z3312 u96 96) u120 120) 128),Z4102⟩,⟨(R Z949 u84 84),Z2269,Z3713,(R Z949 u84 84)⟩,⟨Z1481,(R (R Z2567 u52 52) u58 58),(R Z3903 u12 12),Z1481⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1571,(R (R Z2644 u113 113) u123 123),(R Z3933 u60 60)⟩,⟨(R (R Z442 u12 12) u26 26),Z1837,Z2846,(R Z4018 u12 12)⟩,⟨(R u7 Z706 7),(R (R Z2062 u112 112) u120 120),Z3380,Z4127⟩,⟨(R u6 Z1077 6),(R Z2376 u112 112),Z3782,(R u6 Z1077 6)⟩⟩,⟨⟨(R Z188 u84 84),(R u1 Z1653 1),(R Z2726 u61 61),Z3956⟩,⟨Z519,Z1880,(R u57 Z2927 57),(R Z4054 u26 26)⟩,⟨(R (R Z791 u96 96) u112 112),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3531,(R Z4155 u60 60)⟩,⟨(R u71 Z1153 71),Z2420,Z3831,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 Z296 7),Z1722,(R u56 Z2765 56),Z3977⟩,⟨Z596,(R u70 Z1938 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4075 u27 27)⟩,⟨(R Z894 u84 84),(R u105 Z2200 105),Z3654,(R Z894 u84 84)⟩,⟨Z1440,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3878,Z1440⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1778,(R Z2805 u120 120),Z3997⟩,⟨(R u6 Z650 6),(R u71 Z1988 71),Z3317,Z4107⟩,⟨Z1004,(R (R (R Z2297 u41 41) u46 46) u61 61),Z3721,Z1004⟩,⟨(R u32 Z1496 32),Z2586,(R Z3910 u27 27),(R u32 Z1496 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1517,Z2594,Z3917⟩,⟨(R u1 Z379 1),Z1794,(R u56 Z2810 56),Z4004⟩,⟨(R u70 Z670 70),(R u71 Z1999 71),Z3327,Z4113⟩,⟨Z1035,(R u105 Z2309 105),Z3739,Z1035⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1578,Z2681,Z3938⟩,⟨Z460,Z1847,(R Z2854 u120 120),(R Z4025 u12 12)⟩,⟨(R u71 Z726 71),(R u121 (R u105 Z2100 105) 121),Z3390,Z4134⟩,⟨(R u70 Z1100 70),Z2382,Z3791,(R u70 Z1100 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u105 (R u65 Z1681 65) 105),(R (R Z2751 u113 113) u125 125),Z3962⟩,⟨Z557,Z1892,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z4061 u26 26)⟩,⟨(R u65 Z824 65),Z2161,Z3613,Z4161⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),(R Z2429 u112 112),Z3839,(R (R (R Z1317 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z308 71),Z1736,Z2784,(R Z3984 u26 26)⟩,⟨Z616,(R u70 Z1949 70),(R (R Z3237 u59 59) u61 61),Z4081⟩,⟨Z911,Z2252,Z3665,Z911⟩,⟨Z1462,(R u57 Z2499 57),Z3883,Z1462⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1531 u96 96),(R (R Z2618 u52 52) u59 59),Z3922⟩,⟨(R u65 Z399 65),Z1800,(R u56 Z2814 56),(R Z4010 u60 60)⟩,⟨(R u70 Z677 70),(R u71 Z2004 71),Z3335,Z4118⟩,⟨Z1043,(R u105 Z2320 105),Z3761,Z1043⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1585 u96 96),(R (R Z2698 u84 84) u120 120),(R Z3947 u26 26)⟩,⟨Z472,Z1851,(R u56 Z2862 56),(R Z4030 u12 12)⟩,⟨(R u71 Z732 71),(R u121 (R u105 Z2107 105) 121),Z3425,Z4139⟩,⟨(R u7 Z1122 7),(R u48 Z2386 48),Z3806,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1698,(R u56 Z2755 56),Z3968⟩,⟨(R Z577 u92 92),(R Z1903 u69 69),(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z4066 u27 27)⟩,⟨(R u20 Z849 20),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3633,(R u20 Z849 20)⟩,⟨Z1365,(R Z2433 u112 112),Z3866,Z1365⟩⟩,⟨⟨(R u71 Z312 71),Z1746,Z2788,Z3988⟩,⟨(R Z627 u69 69),Z1958,Z3257,(R Z4087 u60 60)⟩,⟨Z942,Z2263,Z3708,Z942⟩,⟨(R Z1478 u125 125),(R (R Z2562 u52 52) u58 58),Z3896,(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1538 32),Z2630,Z3928⟩,⟨(R u105 (R u65 Z412 65) 105),(R (R Z1825 u44 44) u52 52),Z2843,Z4014⟩,⟨(R u7 Z691 7),(R u56 (R u48 Z2025 48) 56),Z3372,Z4123⟩,⟨(R Z1053 u69 69),Z2365,Z3776,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u1 Z1644 1),Z2710,Z3951⟩,⟨Z506,Z1869,(R (R u56 (R Z2883 u24 24) 56) u64 64),(R Z4051 u26 26)⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3509,Z4151⟩,⟨(R u71 Z1148 71),Z2394,Z3828,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 Z285 7),Z1710,Z2759,(R Z3974 u60 60)⟩,⟨Z586,(R u6 Z1918 6),(R u128 Z3200 128),(R Z4071 u27 27)⟩,⟨Z880,(R (R Z2195 u44 44) u59 59),Z3651,Z880⟩,⟨(R (R Z1373 u92 92) u123 123),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3875,(R (R Z1373 u92 92) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1768,(R Z2801 u120 120),Z3994⟩,⟨(R u6 Z641 6),(R u7 Z1974 7),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z4103⟩,⟨(R u28 (R u20 Z953 20) 28),(R Z2270 u112 112),Z3716,(R u28 (R u20 Z953 20) 28)⟩,⟨(R u32 Z1483 32),Z2579,(R Z3907 u26 26),(R u32 Z1483 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1572,(R Z2645 u123 123),(R Z3934 u60 60)⟩,⟨Z450,Z1839,Z2847,(R Z4020 u12 12)⟩,⟨(R u71 Z717 71),(R (R Z2063 u112 112) u120 120),Z3382,(R Z4129 u60 60)⟩,⟨(R Z1079 u24 24),(R Z2377 u112 112),Z3784,(R Z1079 u24 24)⟩⟩,⟨⟨(R Z190 u84 84),(R u65 Z1670 65),Z2729,Z3958⟩,⟨Z522,Z1881,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R Z4056 u26 26)⟩,⟨Z792,(R u105 Z2144 105),Z3539,Z4156⟩,⟨(R u71 Z1155 71),Z2422,Z3832,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1725,(R u56 Z2766 56),Z3978⟩,⟨Z599,(R u70 Z1940 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4076 u27 27)⟩,⟨(R Z897 u84 84),(R u105 Z2209 105),Z3656,(R Z897 u84 84)⟩,⟨(R Z1450 u61 61),(R u57 Z2490 57),Z3879,(R Z1450 u61 61)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1780,Z2806,Z3998⟩,⟨(R u70 Z661 70),(R u71 Z1991 71),Z3318,Z4108⟩,⟨Z1013,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3722,Z1013⟩,⟨Z1512,(R (R Z2588 u113 113) u122 122),Z3911,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1525,Z2613,Z3918⟩,⟨(R u1 Z382 1),Z1796,(R u56 Z2811 56),Z4005⟩,⟨(R u70 Z673 70),(R u71 Z2000 71),Z3328,Z4114⟩,⟨Z1037,Z2311,Z3758,Z1037⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1579,Z2687,Z3940⟩,⟨Z463,Z1848,(R Z2855 u120 120),(R Z4026 u12 12)⟩,⟨(R u71 Z727 71),(R u121 (R u105 Z2102 105) 121),Z3412,Z4135⟩,⟨(R u70 Z1102 70),(R u48 Z2383 48),Z3801,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 Z271 70),(R u105 (R u65 Z1684 65) 105),(R (R Z2752 u113 113) u125 125),Z3965⟩,⟨(R Z574 u92 92),Z1895,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4062 u26 26)⟩,⟨(R u65 Z830 65),(R Z2169 u122 122),Z3619,(R Z4165 u60 60)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2430 u112 112),Z3840,(R (R (R Z1318 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z309 71),Z1741,Z2785,(R Z3985 u27 27)⟩,⟨Z618,(R u70 Z1950 70),(R u128 Z3245 128),Z4083⟩,⟨Z935,Z2257,Z3666,Z935⟩,⟨Z1468,(R u57 Z2502 57),Z3884,Z1468⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1533 u96 96),(R (R Z2619 u52 52) u59 59),Z3925⟩,⟨(R u105 (R u65 Z403 65) 105),(R (R Z1820 u44 44) u52 52),(R u56 Z2815 56),Z4011⟩,⟨(R u70 Z679 70),Z2005,Z3337,(R Z4120 u60 60)⟩,⟨Z1045,(R Z2326 u125 125),Z3762,Z1045⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 (R u28 Z1599 28) 32),(R (R Z2699 u84 84) u120 120),(R Z3948 u26 26)⟩,⟨Z474,Z1852,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z4031 u12 12)⟩,⟨Z735,(R u121 (R u105 Z2109 105) 121),Z3427,Z4147⟩,⟨(R u7 Z1127 7),(R u48 Z2387 48),Z3823,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1701,(R u56 Z2756 56),Z3969⟩,⟨(R Z578 u92 92),Z1905,(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4067 u27 27)⟩,⟨(R u20 Z858 20),(R (R Z2192 u41 41) u44 44),Z3641,(R u20 Z858 20)⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),(R u48 Z2444 48),Z3868,(R (R (R Z1370 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z313 71),Z1754,Z2796,Z3991⟩,⟨(R Z628 u69 69),(R u7 Z1962 7),(R (R Z3263 u123 123) u125 125),Z4088⟩,⟨(R Z945 u84 84),Z2264,Z3710,(R Z945 u84 84)⟩,⟨(R (R Z1479 u89 89) u125 125),(R (R Z2563 u52 52) u58 58),Z3900,(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1543 32),(R (R Z2641 u113 113) u123 123),Z3929⟩,⟨Z421,Z1828,Z2844,(R (R Z4016 u12 12) u26 26)⟩,⟨(R u7 Z695 7),(R u56 (R u48 Z2028 48) 56),Z3373,Z4125⟩,⟨(R Z1054 u69 69),Z2372,Z3778,(R Z1054 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u1 Z1647 1),(R Z2721 u61 61),Z3952⟩,⟨Z510,(R Z1874 u5 5),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R Z4052 u26 26)⟩,⟨(R (R Z789 u96 96) u112 112),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3510,Z4152⟩,⟨(R u71 Z1150 71),Z2401,Z3829,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 Z286 7),Z1715,Z2760,Z3975⟩,⟨Z590,(R u6 Z1924 6),(R (R Z3209 u122 122) u125 125),(R Z4072 u27 27)⟩,⟨Z889,(R (R Z2196 u41 41) u59 59),Z3652,Z889⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3876,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1775,(R Z2802 u120 120),Z3995⟩,⟨(R u6 Z644 6),(R u7 Z1976 7),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),Z4104⟩,⟨(R u28 (R u20 Z959 20) 28),(R Z2271 u112 112),Z3718,(R u28 (R u20 Z959 20) 28)⟩,⟨(R u32 Z1484 32),Z2580,(R Z3908 u26 26),(R u32 Z1484 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1573,(R (R Z2646 u113 113) u123 123),Z3935⟩,⟨Z453,Z1841,Z2849,(R Z4021 u12 12)⟩,⟨(R u71 Z720 71),(R u121 (R u105 Z2093 105) 121),Z3384,Z4130⟩,⟨(R u70 Z1089 70),(R Z2378 u112 112),Z3786,(R u70 Z1089 70)⟩⟩,⟨⟨(R u6 Z255 6),(R u65 Z1673 65),Z2730,Z3959⟩,⟨Z524,Z1884,(R u128 Z3095 128),(R Z4057 u26 26)⟩,⟨(R u1 Z806 1),(R u105 Z2147 105),Z3540,Z4157⟩,⟨(R u71 Z1156 71),Z2424,Z3833,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z301 71),Z1730,(R u56 Z2767 56),(R Z3979 u12 12)⟩,⟨(R Z601 u5 5),(R u70 Z1941 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4078⟩,⟨Z898,(R u105 Z2211 105),Z3658,Z898⟩,⟨(R Z1451 u61 61),(R u57 Z2493 57),Z3880,(R Z1451 u61 61)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1784,(R u56 Z2807 56),Z4001⟩,⟨(R u70 Z664 70),(R u71 Z1993 71),Z3319,(R Z4110 u60 60)⟩,⟨Z1015,(R (R (R Z2301 u41 41) u46 46) u61 61),Z3733,Z1015⟩,⟨Z1513,(R (R Z2589 u113 113) u122 122),Z3912,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1526,(R (R Z2615 u52 52) u59 59),Z3919⟩,⟨(R u1 Z385 1),Z1798,(R u56 Z2812 56),Z4006⟩,⟨(R u70 Z674 70),(R u71 Z2002 71),Z3331,Z4116⟩,⟨Z1039,(R u105 Z2313 105),Z3759,Z1039⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1581 u96 96),(R (R Z2695 u84 84) u120 120),Z3942⟩,⟨Z466,Z1849,(R Z2856 u120 120),(R Z4027 u12 12)⟩,⟨(R u71 Z729 71),(R u121 (R u105 Z2104 105) 121),Z3413,(R Z4137 u60 60)⟩,⟨(R u70 Z1103 70),(R u48 Z2384 48),Z3803,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z272 70),Z1693,Z2753,Z3966⟩,⟨Z575,(R Z1900 u69 69),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z4063 u27 27)⟩,⟨(R (R Z840 u89 89) u113 113),Z2170,Z3620,(R Z4166 u60 60)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2431 u112 112),Z3854,(R (R (R Z1319 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z310 71),Z1743,Z2786,(R Z3986 u27 27)⟩,⟨Z622,(R u70 Z1951 70),(R u128 Z3246 128),Z4084⟩,⟨Z937,Z2258,Z3670,Z937⟩,⟨(R (R Z1476 u89 89) u125 125),(R u57 Z2503 57),Z3885,(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1534,(R Z2620 u59 59),Z3926⟩,⟨(R u65 Z405 65),(R Z1821 u44 44),Z2817,Z4012⟩,⟨Z682,Z2011,Z3339,Z4121⟩,⟨Z1048,Z2361,Z3763,Z1048⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u32 (R Z1611 u24 24) 32) u64 64),Z2700,(R Z3949 u27 27)⟩,⟨(R (R Z495 u12 12) u27 27),Z1860,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),(R (R Z4048 u26 26) u27 27)⟩,⟨Z739,(R u105 Z2112 105),Z3441,Z4148⟩,⟨(R u7 Z1130 7),(R u48 Z2388 48),Z3826,(R u7 Z1130 7)⟩⟩,⟨⟨(R u70 Z279 70),Z1704,(R u56 Z2757 56),Z3970⟩,⟨(R Z579 u92 92),(R u6 Z1912 6),(R u128 Z3198 128),(R Z4068 u27 27)⟩,⟨Z876,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3642,Z876⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3873,(R (R (R Z1371 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1760,Z2797,Z3992⟩,⟨(R Z631 u69 69),(R u7 Z1971 7),(R u128 Z3291 128),Z4089⟩,⟨(R Z947 u84 84),Z2265,Z3712,(R Z947 u84 84)⟩,⟨(R (R Z1480 u89 89) u125 125),(R (R Z2565 u52 52) u58 58),Z3902,(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z1544 32),(R (R Z2642 u113 113) u123 123),Z3930⟩,⟨Z428,Z1835,Z2845,(R (R Z4017 u12 12) u27 27)⟩,⟨(R u7 Z700 7),(R (R Z2061 u112 112) u120 120),Z3375,Z4126⟩,⟨Z1057,Z2374,Z3780,Z1057⟩⟩,⟨⟨Z141,(R u1 Z1650 1),(R Z2722 u61 61),Z3955⟩,⟨Z516,(R Z1875 u5 5),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),(R Z4053 u26 26)⟩,⟨(R (R Z790 u96 96) u112 112),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3515,Z4153⟩,⟨(R u71 Z1152 71),Z2419,Z3830,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 Z287 7),Z1716,(R u56 Z2764 56),Z3976⟩,⟨Z593,(R u70 Z1935 70),Z3211,(R (R Z4074 u27 27) u60 60)⟩,⟨(R Z892 u84 84),(R u105 Z2198 105),Z3653,(R Z892 u84 84)⟩,⟨Z1428,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3877,Z1428⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1777,(R Z2803 u120 120),Z3996⟩,⟨(R u6 Z647 6),(R u7 Z1978 7),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z4106⟩,⟨(R (R (R u20 Z974 20) u24 24) u52 52),Z2276,Z3719,(R (R (R u20 Z974 20) u24 24) u52 52)⟩,⟨(R u32 Z1485 32),Z2583,(R Z3909 u27 27),(R u32 Z1485 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1575,Z2675,Z3936⟩,⟨Z457,Z1844,Z2850,(R Z4022 u12 12)⟩,⟨(R u71 Z721 71),(R u121 (R u105 Z2096 105) 121),Z3385,Z4131⟩,⟨(R u70 Z1091 70),(R Z2379 u112 112),Z3787,(R u70 Z1091 70)⟩⟩,⟨⟨(R u6 Z256 6),(R u105 (R u65 Z1675 65) 105),(R (R Z2747 u113 113) u125 125),Z3960⟩,⟨Z526,Z1886,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4058 u26 26)⟩,⟨(R u1 Z809 1),(R u105 Z2148 105),Z3543,(R Z4159 u60 60)⟩,⟨(R u57 Z1234 57),Z2425,Z3835,(R u57 Z1234 57)⟩⟩,⟨⟨(R u71 Z302 71),Z1731,(R u56 Z2768 56),(R Z3980 u12 12)⟩,⟨Z609,(R u70 Z1944 70),(R (R Z3235 u61 61) u64 64),Z4079⟩,⟨(R u20 Z902 20),Z2214,Z3661,(R u20 Z902 20)⟩,⟨Z1456,(R u57 Z2496 57),Z3881,Z1456⟩⟩,⟨⟨(R u1 Z370 1),Z1786,(R u56 Z2808 56),Z4002⟩,⟨(R u70 Z667 70),(R u71 Z1994 71),Z3320,Z4111⟩,⟨Z1019,Z2304,Z3735,Z1019⟩,⟨Z1514,(R (R Z2591 u113 113) u122 122),Z3915,Z1514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
