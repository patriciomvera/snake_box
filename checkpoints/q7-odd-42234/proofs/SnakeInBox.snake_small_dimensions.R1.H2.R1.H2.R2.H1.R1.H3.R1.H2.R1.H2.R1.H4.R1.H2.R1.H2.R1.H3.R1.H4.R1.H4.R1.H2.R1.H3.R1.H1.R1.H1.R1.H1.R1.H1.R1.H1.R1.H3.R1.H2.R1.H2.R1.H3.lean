import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2473536 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10200743953) (lf 286739) (lf 286739)) (lf 1035920284480454790) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 1695879) (lf 125356405981236) (lf 1695879) (lf 1695879)) (lf 3288719403) (lf 15906480325) (lf 139104127639725)) (node (node (lf 252219172996677640) (lf 138553766936676) (lf 252219172996677640) (lf 252219172996677640)) (lf 106115288703145) (lf 51682885550102) (lf 3187075)) (node (lf 106113677910173) (lf 106115691405487) (lf 9298167940976408625308) (lf 1187845))) (node (node (node (lf 303109) (lf 1785873) (lf 303109) (lf 303109)) (lf 97318121808009) (lf 43985364631620) (lf 1071984270166769830)) (node (node (lf 1812111379) (lf 13423345736) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 16040714443) (lf 7449927727)) (node (lf 7969822190145161560200) (lf 279255615845777434) (lf 136904298930377) (lf 3162383)) (node (lf 6644080675) (lf 141300197728417) (lf 1008928926708973774) (lf 14362001413))) (node (node (node (lf 40134926082057) (lf 102264782405656) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 128106595131529) (lf 1117020816129196200)) (node (node (lf 46732801187861) (lf 128656283091016) (lf 46732801187861) (lf 46732801187861)) (lf 483379) (lf 123709085573321) (lf 141303956185273)) (node (lf 6241394717) (lf 68723570810925) (lf 999920078253801626) (lf 3162411)) (node (lf 88253503491431971867082756) (lf 13624713411) (lf 141302345490593) (lf 1187847))) (node (node (node (lf 1417373) (lf 116559507521576) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 981897982156300482) (lf 7315742797)) (node (node (lf 2080563219) (lf 16644751446) (lf 2080563219) (lf 2080563219)) (lf 103366442524836) (lf 51132995510293) (lf 141304224522429)) (node (lf 2214846487) (lf 139101174472861) (lf 139103053766869) (lf 3244363)) (node (lf 8412526040113556504708) (lf 125907571876035) (lf 6913024035) (lf 14362001415)))) (node (node (node (node (lf 1335429) (lf 12080021521) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 127007083520195) (lf 129757741613220)) (node (node (lf 927837191354318982) (lf 138550545711156) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 5436465227) (lf 1135037413930598572)) (node (node (lf 119307817394327) (lf 16644915306) (lf 119307817394327) (lf 119307817394327)) (lf 136901614280873) (lf 136903762043093) (lf 3285391)) (node (lf 123708011454623) (lf 105565935485086) (lf 53332690001951) (lf 10201636888))) (node (node (node (lf 1351813) (lf 15301640209) (lf 1351813) (lf 1351813)) (lf 6789194545579406164104) (lf 43985364615176) (lf 128108608659657)) (node (node (lf 10403094675) (lf 15033958496) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 8781650092566125297862) (lf 131407344877742)) (node (lf 120407194837147) (lf 105015911211163) (lf 9150593986187843240136) (lf 3277077)) (node (lf 11208532131) (lf 9445602264933595545776) (lf 1843297) (lf 15033171973))) (node (node (node (lf 6198790635083801870468) (lf 117657945423896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082649251) (lf 8560226109437932765320) (lf 495455339820105770)) (node (node (lf 99516339626131) (lf 14631469140) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834773) (lf 1008921229322158224) (lf 140754200363192)) (node (lf 10805813403) (lf 106115557187757) (lf 53332555767837) (lf 3211569)) (node (lf 99517145063587) (lf 1663171) (lf 9445746397716005191888) (lf 10201653272))) (node (node (node (lf 253969) (lf 125355600674856) (lf 253969) (lf 253969)) (lf 11879686315) (lf 6241787981) (lf 8389501029)) (node (node (lf 87421443301523) (lf 15436824678) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 50583239688212) (lf 140754468700348)) (node (lf 10805829783) (lf 9298023808194401697964) (lf 123709890928845) (lf 3342673)) (node (lf 56627600613411) (lf 125908377215173) (lf 1876069) (lf 15033171975)))) (node (node (node (node (lf 1597575) (lf 1572881) (lf 1597575) (lf 1597575)) (lf 216195324652584968) (lf 127007486173379) (lf 60480052543526)) (node (node (lf 401425) (lf 117660227125306) (lf 401425) (lf 401425)) (lf 12819243183) (lf 6375989319) (lf 1957999)) (node (lf 101715094446217) (lf 136902151184537) (lf 136903762043081) (lf 3211529)) (node (lf 123708011454617) (lf 106115691389089) (lf 6376054815) (lf 12080685108))) (node (node (node (lf 188423) (lf 15704342545) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 1269907) (lf 2031808) (lf 1269907) (lf 1269907)) (lf 106114751766697) (lf 6510223439) (lf 7382859824)) (node (lf 102815008776339) (lf 103366643761306) (lf 122610379350219) (lf 3178785)) (node (lf 1351717) (lf 9445602263833815416992) (lf 436900847076114464) (lf 15435874309))) (node (node (node (lf 368657) (lf 126454038577176) (lf 368657) (lf 368657)) (lf 837765199746654370) (lf 1663051) (lf 130307900137643)) (node (node (lf 117110136348821) (lf 128657088397396) (lf 117110136348821) (lf 117110136348821)) (lf 270246767524986916) (lf 1745043) (lf 1153058409375531192)) (node (lf 10805813397) (lf 103916399665309) (lf 68725718556701) (lf 3350935)) (node (lf 125906229436579) (lf 46734412161093) (lf 9445746397715736690848) (lf 12080701492))) (node (node (node (lf 385055) (lf 138549740404776) (lf 385055) (lf 385055)) (lf 11879686309) (lf 14027432139) (lf 8389500973)) (node (node (lf 7895918115861830975622) (lf 125359358771296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30789681332246) (lf 121510599237829) (lf 141304224751809)) (node (lf 12819095707) (lf 9298023808193998979228) (lf 139103322218653) (lf 3178861)) (node (lf 6912532515) (lf 8412670170696942895236) (lf 59930162274341) (lf 15435874311)))) (node (node (node (node (lf 873787397950718084) (lf 14227767313) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 8486466154191170060422) (lf 128108608413863)) (node (node (lf 1450129) (lf 126456320278586) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 14966989007) (lf 7449927727)) (node (lf 6789122479188201341064) (lf 33539064487979) (lf 123709622493337) (lf 3244301)) (node (lf 8265006124671624741008) (lf 106115557171361) (lf 123710025162959) (lf 1572997))) (node (node (node (lf 1237127) (lf 16912449553) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 46732801122323) (lf 14631370824) (lf 46732801122323) (lf 46732801122323)) (lf 434227) (lf 6510223433) (lf 7248412720)) (node (lf 981871590655615122) (lf 33539064504349) (lf 121510733373595) (lf 3309861)) (node (lf 29140078370853) (lf 6644342851) (lf 123710025212065) (lf 2031621))) (node (node (node (lf 1417361) (lf 98967321215016) (lf 1417361) (lf 1417361)) (lf 3288703019) (lf 129206375243971) (lf 130857655943338)) (node (node (lf 7822230220957683957892) (lf 123159664394326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 270246767524872212) (lf 1794243) (lf 8389492796)) (node (lf 14832345237) (lf 106115557138605) (lf 123709890977997) (lf 3342661)) (node (lf 125906229502117) (lf 97926090784102505085681668) (lf 6778806339) (lf 13422362631))) (node (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 14027432133) (lf 139104127639781)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 3825639465) (lf 6308945990) (lf 141304157634752)) (node (lf 8191210140627843104918) (lf 4228341807) (lf 8265136760400524181660) (lf 3187075)) (node (lf 127004935774371) (lf 47833655337027) (lf 59380406452260) (lf 2031623))))) (node (node (node (node (node (lf 548883) (lf 10201735192) (lf 548883) (lf 548883)) (lf 1035923583082487942) (lf 98531217785703672605851654) (lf 129757943210180)) (node (node (lf 1433759) (lf 126455917625396) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 15906611405) (lf 139104127590605)) (node (node (lf 88520954929301) (lf 128658296356966) (lf 88520954929301) (lf 88520954929301)) (lf 106115288703129) (lf 122610110881991) (lf 3195139)) (node (lf 123705863954589) (lf 106115691405471) (lf 1826911) (lf 1089553))) (node (node (node (lf 565253) (lf 1786001) (lf 565253) (lf 565253)) (lf 128104984289445) (lf 360328107062231048) (lf 127558852591782)) (node (node (lf 1812127763) (lf 14228652116) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 14966972615) (lf 131407411994831)) (node (lf 1269787) (lf 105016045559979) (lf 123709622395033) (lf 3211535)) (node (lf 6644097059) (lf 141300197695649) (lf 1008928926708973726) (lf 14362386518))) (node (node (node (lf 79790579942186610048679940) (lf 12886147096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102815948431523) (lf 128107668971721) (lf 1925227)) (node (node (lf 83418980732527781374738436) (lf 16644636744) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417827) (lf 123709085556937) (lf 141303956054201)) (node (lf 4093878293) (lf 68723570810909) (lf 1810525) (lf 3195179)) (node (lf 88255274378863047984037892) (lf 1614019) (lf 141302345474257) (lf 1105937))) (node (node (node (lf 1679517) (lf 117659019165736) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 1053955576194228418) (lf 7315742765)) (node (node (lf 47830836371475) (lf 138552827412566) (lf 47830836371475) (lf 47830836371475)) (lf 103366442524820) (lf 6174711876) (lf 139104127525053)) (node (lf 2080595991) (lf 139100905971885) (lf 121510733455517) (lf 3293515)) (node (lf 8412526040113757855876) (lf 125907840311491) (lf 7181459523) (lf 14362402902)))) (node (node (node (node (lf 1597573) (lf 12080783412) (lf 1597573) (lf 1597573)) (lf 31339370061863) (lf 118211393167559) (lf 1892455)) (node (node (lf 1187857) (lf 12886425658) (lf 1187857) (lf 1187857)) (lf 4058562945784431853606) (lf 5436465223) (lf 1067481769849749676)) (node (node (lf 88520954912905) (lf 138554169589866) (lf 88520954912905) (lf 88520954912905)) (lf 136901614280857) (lf 123709622509769) (lf 3293443)) (node (lf 106113677893785) (lf 105015844126878) (lf 6510338127) (lf 11274616837))) (node (node (node (lf 1613957) (lf 15302008932) (lf 1613957) (lf 1613957)) (lf 8560118009301034123428) (lf 114912455614661) (lf 128108608659625)) (node (node (lf 1220755) (lf 15302393956) (lf 1220755) (lf 1220755)) (lf 11215841098488869093392) (lf 1712209) (lf 131407344681134)) (node (lf 102814874558611) (lf 104466222637226) (lf 8265118743802991411352) (lf 3162395)) (node (lf 11476967587) (lf 9445602264933595545760) (lf 53332690051105) (lf 15033475168))) (node (node (node (lf 7379382255801213173892) (lf 14630977560) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361715875) (lf 8560262138234951729288) (lf 495455339819909162)) (node (node (lf 99516339658901) (lf 123159530176596) (lf 99516339658901) (lf 99516339658901)) (lf 29140480991253) (lf 1761493) (lf 140754200232120)) (node (lf 10537361557) (lf 106115557187741) (lf 68725987057741) (lf 3244337)) (node (lf 125905424130211) (lf 1613893) (lf 8302034753247350751392) (lf 11274616839))) (node (node (node (lf 385041) (lf 126455112319016) (lf 385041) (lf 385041)) (lf 11611234469) (lf 6241755205) (lf 7315693645)) (node (node (lf 118207768879251) (lf 15705260138) (lf 118207768879251) (lf 118207768879251)) (lf 3825524759) (lf 50583239688212) (lf 139104060407996)) (node (lf 12819112095) (lf 9298023808194401697948) (lf 139103322218709) (lf 3277149)) (node (lf 3154452519) (lf 125908377247941) (lf 59930162520133) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 1573009) (lf 1335443) (lf 1335443)) (lf 252224121671548936) (lf 127008023109831) (lf 56631426072614)) (node (node (lf 663569) (lf 14631256122) (lf 663569) (lf 663569)) (lf 16040468655) (lf 7449862223) (lf 7449960551)) (node (lf 119307280490633) (lf 136901614182553) (lf 119311441666201) (lf 3227913)) (node (lf 7084274890716363292816) (lf 141300197744825) (lf 123710025195735) (lf 12482723845))) (node (node (node (lf 319495) (lf 15704662122) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 119311039013063) (lf 136904835899593)) (node (node (lf 1220629) (lf 16913006716) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 53331750395977) (lf 60480387940400)) (node (lf 120409073901723) (lf 104466155389082) (lf 122610379350171) (lf 3211553)) (node (lf 29139809902627) (lf 1597507) (lf 53332622835744) (lf 15436128358))) (node (node (node (lf 630801) (lf 128653061865496) (lf 630801) (lf 630801)) (lf 1053937981860438178) (lf 1486230763086635074) (lf 130857723322570)) (node (node (lf 6641530511650192507012) (lf 16644735060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 270246767524986900) (lf 1794263) (lf 2072701)) (node (lf 12684894365) (lf 139100906021045) (lf 12839366271999003951132) (lf 3178821)) (node (lf 99517413531813) (lf 55530505183301) (lf 9445746396616225063072) (lf 12482723847))) (node (node (node (lf 647199) (lf 102266661453876) (lf 647199) (lf 647199)) (lf 12685025453) (lf 13758980293) (lf 68726792429645)) (node (node (lf 963853893275631750) (lf 126458870415456) (lf 963853893275631750) (lf 963853893275631750)) (lf 34088618868758) (lf 121510330671253) (lf 141304224555201)) (node (lf 12819095703) (lf 1564735) (lf 139103053717709) (lf 3309933)) (node (lf 6912598055) (lf 8412670172895966150788) (lf 59380406698052) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 14228267092) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 1712273) (lf 128655343566906) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 16040730831) (lf 909391)) (node (lf 7969714099905612644488) (lf 279256166205636650) (lf 136903762026697) (lf 3260685)) (node (lf 8265006124671490523280) (lf 141300197728441) (lf 123710025162911) (lf 13422862408))) (node (node (node (lf 1368199) (lf 16912621692) (lf 1368199) (lf 1368199)) (lf 32438747488291) (lf 128107132035269) (lf 1117020816129425608)) (node (node (lf 29139004497941) (lf 123158724870216) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 101553310987325458780586000) (lf 811059)) (node (lf 1286173) (lf 68723570860085) (lf 14967070923) (lf 3162407)) (node (lf 55528357437477) (lf 5033746499) (lf 123710025179297) (lf 2031749))) (node (node (node (lf 1679505) (lf 102265856147496) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 129207314784459) (lf 1941613)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 1794195) (lf 8389361724)) (node (lf 14832607389) (lf 106115557138589) (lf 139103322218715) (lf 3162439)) (node (lf 6641602578041397330052) (lf 97926681079912863791333380) (lf 6778806307) (lf 13422878792))) (node (node (node (lf 1695889) (lf 117659824472116) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 14832771277) (lf 130307900350669)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (lf 3825639449) (lf 6308945942) (lf 141304157438144)) (node (lf 1318945) (lf 4228341791) (lf 9298167940976811344028) (lf 3219847)) (node (lf 127005338443943) (lf 47834058006599) (lf 130307766132933) (lf 2031751))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274616849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583015338118) (lf 113812943986883) (lf 129757943210148)) (node (node (lf 1695903) (lf 128654940913716) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 8707854109071898132676) (lf 139104127590573)) (node (node (lf 101715094462613) (lf 16644882534) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184565) (lf 14967038151) (lf 3219847)) (node (lf 106113677910169) (lf 105565935583406) (lf 53332690001999) (lf 1187973))) (node (node (node (lf 1122437) (lf 15033171985) (lf 1122437) (lf 1122437)) (lf 128105521225897) (lf 40136872591368) (lf 130857387475110)) (node (node (lf 3422740499) (lf 14362869846) (lf 3422740499) (lf 3422740499)) (lf 3288719405) (lf 16040714439) (lf 131407411994799)) (node (lf 32437673615379) (lf 105016045559963) (lf 136904298930329) (lf 3244303)) (node (lf 3422904355) (lf 141300197630113) (lf 1008928926440472734) (lf 1785861))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204227498147) (lf 8560262142083443769540) (lf 59930565173291)) (node (node (lf 86321931657363) (lf 138551887888456) (lf 86321931657363) (lf 86321931657363)) (lf 417811) (lf 941365585509941392) (lf 136904835801273)) (node (lf 6241361941) (lf 11658617006051033448476) (lf 53332555767885) (lf 3309867)) (node (lf 88255274414894044026257412) (lf 13624729795) (lf 141302345474209) (lf 1187975))) (node (node (node (lf 1679533) (lf 14631108648) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 1679437) (lf 68726792478821)) (node (node (lf 5838659603) (lf 15034171488) (lf 5838659603) (lf 5838659603)) (lf 101167217803412) (lf 6174711828) (lf 140754468831452)) (node (lf 6375596059) (lf 139100905971869) (lf 139103053766861) (lf 3342667)) (node (lf 1368103) (lf 125908377182403) (lf 7181459491) (lf 1785863)))) (node (node (node (node (lf 1204359) (lf 12482723857) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 127007486189767) (lf 56631493189671)) (node (node (lf 139273) (lf 109963645616186) (lf 139273) (lf 139273)) (lf 11879702699) (lf 6376005711) (lf 1135037413930401964)) (node (node (lf 101715631349909) (lf 16913465468) (lf 101715631349909) (lf 101715631349909)) (lf 106115288604825) (lf 136904298930391) (lf 3326211)) (node (lf 123705863938201) (lf 106115691421881) (lf 6510338079) (lf 11275378728))) (node (node (node (lf 1105927) (lf 15435874321) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 119310502125765) (lf 136904835915977)) (node (node (lf 10403111059) (lf 15436611686) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 53331750412361) (lf 131407076245678)) (node (lf 120407060603027) (lf 104466222637210) (lf 9150562459341049888920) (lf 3244315)) (node (lf 11476983971) (lf 9445602264933595480224) (lf 53332622934096) (lf 15301640197))) (node (node (node (lf 7379454313395251101828) (lf 123155503644696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167055019) (lf 8560262142083443769480) (lf 131407546245323)) (node (node (lf 117108525703317) (lf 125358553464916) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286629) (lf 1794261) (lf 136904768684216)) (node (lf 12684861595) (lf 139101174472891) (lf 68725987057693) (lf 3309873)) (node (lf 99517413499043) (lf 46734412128323) (lf 9445746397716005191840) (lf 11275395112))) (node (node (node (lf 647185) (lf 128654135607336) (lf 647185) (lf 647185)) (lf 12684992683) (lf 7315497029) (lf 7315693613)) (node (node (lf 118208171548823) (lf 2031834) (lf 118208171548823) (lf 118208171548823)) (lf 34088618967078) (lf 14564368581) (lf 1153060608667254972)) (node (lf 14966595743) (lf 9298023808194401632412) (lf 123709890928797) (lf 3318163)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 59930162520101) (lf 15301640199)))) (node (node (node (node (lf 1597587) (lf 13422362641) (lf 1597587) (lf 1597587)) (lf 252227970163589128) (lf 7896134315035445444742) (lf 60480052314150)) (node (node (lf 1187977) (lf 123157785346106) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 14027448523) (lf 909419)) (node (lf 119309428007061) (lf 864792845361676440) (lf 136903762043033) (lf 3178765)) (node (lf 8264866511433774596240) (lf 141300197744817) (lf 123710025195727) (lf 12483338298))) (node (node (node (lf 581639) (lf 2031633) (lf 581639) (lf 581639)) (lf 1400875) (lf 114912455614601) (lf 136904835899561)) (node (node (lf 29138736029715) (lf 116561655005256) (lf 29138736029715) (lf 29138736029715)) (lf 864788446912544912) (lf 5436448841) (lf 60480387940400)) (node (lf 120409073868947) (lf 1548349) (lf 14832853195) (lf 3277089)) (node (lf 55528088969251) (lf 4765294659) (lf 53332488618016) (lf 15704342533))) (node (node (node (lf 9887797121271134814212) (lf 16644243480) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944579064430763) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 7822122132367603810436) (lf 138552693194836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 252230719546621972) (lf 1761475) (lf 68726792364093)) (node (lf 14832378013) (lf 139100906021037) (lf 12839492372788570325020) (lf 3227973)) (node (lf 125905692598437) (lf 55531042054213) (lf 6913040483) (lf 1572871))) (node (node (node (lf 9961593105864873607174) (lf 12886376500) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 14832738507) (lf 68726792429613)) (node (node (lf 963857191877664902) (lf 128657893703776) (lf 963857191877664902) (lf 963857191877664902)) (lf 34088216215574) (lf 990910679573102740) (lf 141303956119745)) (node (lf 14966579351) (lf 4228341807) (lf 139103053717661) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 8412670172896167501956) (lf 59380406698020) (lf 15704342535)))) (node (node (node (node (lf 73733) (lf 14362001425) (lf 73733) (lf 73733)) (lf 128104447402149) (lf 1646665) (lf 130857454854342)) (node (node (lf 1204243) (lf 16644522042) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 13893198023) (lf 909359)) (node (lf 7969822186296669536392) (lf 279256166205636634) (lf 119311307448473) (lf 3293453)) (node (lf 1335331) (lf 106115557105825) (lf 122610245099727) (lf 14227767301))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 128107668906181) (lf 1117020816129425576)) (node (node (lf 46731190542357) (lf 125357748158536) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 114912858317001) (lf 802866)) (node (lf 4093878299) (lf 68723570860077) (lf 14967070875) (lf 3211559)) (node (lf 55528894308389) (lf 6644359235) (lf 141302345490641) (lf 16912449541))) (node (node (node (lf 1286277) (lf 12886278184) (lf 1286277) (lf 1286277)) (lf 3288703013) (lf 129207314800843) (lf 7315742821)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 101716973625493) (lf 981902380739608722) (lf 141304224653533)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 123709890977949) (lf 3211591)) (node (lf 8412490009117514285188) (lf 97926681115943859833552900) (lf 7181492323) (lf 14227767303))) (node (node (node (lf 1302663) (lf 14631206964) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 15906513101) (lf 130307900350637)) (node (node (lf 31337759285257) (lf 128658162139236) (lf 31337759285257) (lf 31337759285257)) (lf 3825541145) (lf 5839044630) (lf 141303889002688)) (node (lf 53328528793625) (lf 516143) (lf 9298167940976811278492) (lf 1105925)) (node (lf 127005338427555) (lf 56630687899719) (lf 130307766132901) (lf 16912449543))))) (node (node (node (node (node (lf 1204357) (lf 11275477032) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 118210990497987) (lf 127558718357668)) (node (node (lf 1695919) (lf 16644472884) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 1695823) (lf 1135037413930598604)) (node (node (lf 119307280507029) (lf 138553901154406) (lf 119307280507029) (lf 119307280507029)) (lf 101716973658265) (lf 999917878962077846) (lf 3227907)) (node (lf 123705863954585) (lf 105565935583390) (lf 6510338135) (lf 10200743941))) (node (node (node (lf 1220741) (lf 15033573472) (lf 1220741) (lf 1220741)) (lf 128104984289417) (lf 43985364631560) (lf 136904835916005)) (node (node (lf 10134659219) (lf 1786048) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 16040845519) (lf 131407344877774)) (node (lf 1270031589472165906) (lf 103916399583387) (lf 136903761928345) (lf 3260687)) (node (lf 6644129827) (lf 7121298999747529801888) (lf 1004422578034032798) (lf 1785989))) (node (node (node (lf 110512261243017) (lf 116558433779736) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 7969930299079227113608) (lf 495455339820105802)) (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 1008921229322190992) (lf 140754200363224)) (node (lf 6241624093) (lf 106115557187765) (lf 68725987057749) (lf 3178801)) (node (lf 95119098552483) (lf 1630403) (lf 141302345375905) (lf 10200743943))) (node (node (node (lf 918828892453732484) (lf 123156577386536) (lf 918828892453732484) (lf 918828892453732484)) (lf 3984766962290204688420) (lf 5436448837) (lf 59930565189677)) (node (node (lf 5838725143) (lf 15302606948) (lf 5838725143) (lf 5838725143)) (lf 103366241058964) (lf 5704810516) (lf 140754468831420)) (node (lf 10805829787) (lf 7084401006900703232156) (lf 139103053766813) (lf 3211601)) (node (lf 2751782947) (lf 125907840344261) (lf 106993846205060452603936802) (lf 1785991)))) (node (node (node (node (lf 1335431) (lf 12483436602) (lf 1335431) (lf 1335431)) (lf 31339370061861) (lf 127008023060679) (lf 60480052543558)) (node (node (lf 270353) (lf 116560715481146) (lf 270353) (lf 270353)) (lf 11879702695) (lf 5302214727) (lf 1135037413527748780)) (node (lf 119307817394325) (lf 136902151184553) (lf 123709622509721) (lf 3178761)) (node (lf 123708011454621) (lf 106115691389105) (lf 6376054863) (lf 12080021509))) (node (node (node (lf 73735) (lf 15436226662) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 128106595147973) (lf 136904835915945)) (node (node (lf 1237139) (lf 15705047146) (lf 1237139) (lf 1237139)) (lf 106114751783081) (lf 5436465225) (lf 7382859856)) (node (lf 120409073885339) (lf 855787295844155546) (lf 14967087323) (lf 3277083)) (node (lf 93469629776035) (lf 9445602264933327044768) (lf 53332622934048) (lf 15301910628))) (node (node (node (lf 237585) (lf 125354526933016) (lf 237585) (lf 237585)) (lf 129205167022243) (lf 8560262142083443753096) (lf 131407546245291)) (node (node (lf 117110136316053) (lf 126458065109076) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286613) (lf 1745091) (lf 1153058409375531192)) (node (lf 14832345243) (lf 103916399665325) (lf 68725718556749) (lf 3277117)) (node (lf 125905692565667) (lf 55531042021443) (lf 9445746397716005126304) (lf 12080021511))) (node (node (node (lf 253959) (lf 16644374568) (lf 253959) (lf 253959)) (lf 15906218155) (lf 7315628109) (lf 8389501005)) (node (node (lf 711652314142883974) (lf 16913219708) (lf 711652314142883974) (lf 711652314142883974)) (lf 34088618967062) (lf 14564368533) (lf 141304224751841)) (node (lf 10671579287) (lf 9298010295745849426076) (lf 139103322218701) (lf 3228003)) (node (lf 6912548903) (lf 8412634141899923931268) (lf 55531981545509) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 13422960712) (lf 1597603) (lf 1597603)) (lf 252227970163572744) (lf 8486430125394151096454) (lf 131407277777063)) (node (node (lf 1319057) (lf 125356808634426) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 14027448519) (lf 909415)) (node (lf 119309428072601) (lf 1531963) (lf 136904298930389) (lf 3195149)) (node (lf 8265006124671624773776) (lf 141300197744801) (lf 123710025195679) (lf 1572869))) (node (node (node (lf 1122439) (lf 2031761) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 119310502125705) (lf 128108474212521)) (node (node (lf 46730922074131) (lf 117661166649416) (lf 46730922074131) (lf 46730922074131)) (lf 864788446778294416) (lf 6510223437) (lf 7382630448)) (node (lf 837756402579759250) (lf 33539064504365) (lf 14832853147) (lf 3227941)) (node (lf 55528894275619) (lf 5033730115) (lf 141302345490653) (lf 15704563818))) (node (node (node (lf 1286289) (lf 138548666662936) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 120410282221763) (lf 129758144315562)) (node (node (lf 7822230218758660702340) (lf 14631485526) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 270245118056103956) (lf 1761427) (lf 8389492828)) (node (lf 12684861589) (lf 139100906021021) (lf 123709890978005) (lf 3293509)) (node (lf 125906229469349) (lf 55531042086981) (lf 7181475939) (lf 1572999))) (node (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 15906480331) (lf 110016824868412175078228012)) (node (node (lf 963857191810515078) (lf 16644833376) (lf 963857191810515078) (lf 963857191810515078)) (lf 1515577) (lf 1761367) (lf 141304157634784)) (node (lf 14966841503) (lf 516155) (lf 9298167940976811344076) (lf 3252619)) (node (lf 96218610196643) (lf 1630279) (lf 55531914428452) (lf 15704580202)))) (node (node (node (node (lf 172037) (lf 14362484822) (lf 172037) (lf 172037)) (lf 97318121824393) (lf 44535120453701) (lf 130857454854310)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 14966972619) (lf 7449960551)) (node (lf 7969822190145161576584) (lf 270248416591036442) (lf 136903762026649) (lf 3326221)) (node (lf 2617548835) (lf 141300197728433) (lf 122610245099679) (lf 14228168788))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 96218878664867) (lf 119310502109321) (lf 1049465172316979368)) (node (node (lf 46732801155093) (lf 126457259802696) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 123709085573325) (lf 141303956185305)) (node (lf 6241361947) (lf 68723570860061) (lf 14698504347) (lf 3227943)) (node (lf 55528894341157) (lf 13356277955) (lf 123710025113761) (lf 16912523388))) (node (node (node (lf 1679493) (lf 109962437656616) (lf 1679493) (lf 1679493)) (lf 4094042157) (lf 129207314768067) (lf 8389501035)) (node (node (lf 5838675991) (lf 128657222615126) (lf 5838675991) (lf 5838675991)) (lf 103915996881045) (lf 1744981) (lf 141304224653501)) (node (lf 2214846491) (lf 139101174472877) (lf 121510733455565) (lf 3162443)) (node (lf 8412526037914533249156) (lf 112713432342723) (lf 6913024067) (lf 14228185172))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 14832738501) (lf 139104127639757)) (node (node (lf 252215324504653832) (lf 16644866148) (lf 252215324504653832) (lf 252215324504653832)) (lf 31339638497305) (lf 51682885550102) (lf 3162371)) (node (lf 10625473221738958618640) (lf 516127) (lf 9298154428528259072156) (lf 1089543)) (node (lf 783718705347707014) (lf 56630687883331) (lf 128108474179749) (lf 16912539772))))))
set_option maxRecDepth 524288 in
private def p2473536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c313862d1056205c53e88270aae29ea53eca7d00b6208c02b85a914ff13342c04a7d8c5a205c313882b1046150c2b08a7b903629d61ea84e29473161c51f45f1904620cc2f886270c5a20ac40b85d70cba28e42b089f3103528e632e883b0a861b5a2f8c8330be228e42a18a57107528e650e8823013602542a1855b104e161c27c8a3f07ee28e22f8ca7500b6016453d868d00f2015c03d86ab0c3a29f42c084f10be129f650e84f70f8a01ec2908415077e17c630185f094f728744118a750ab6209c03c807b0d56161c30e8a7987ee13e253bc60703a224ba53ac6270be317c44154a7389a6207a538c5d114df1bd44094a298bba28a2536c5d514d719a44f94a69861a0e9a533c0ad06592996313861e92cf18cc04d809512cd298e1fe84b9084129860eb862b0c0d26be1fe89ae92bb026404b830512b91376009801709b9297e315860294bb0bbc49f82ec8e4b1c9403a4a5b81be29661fe84fc94af197c36b4a55888e205a529c33b0db5294635d8610949f033c0904a4d8d2617743074a4b837a2542524c6270d59291e32d85f2948b103c31685110899290e28886cc948302fc16a4a3f897216b251ec3350db528ee29788229473113440b4a378cca17d251ac5d70cba17d2519c0df09f528c618486c88e2b0154229875f0e2928be2ad86e8945b1bc440945f1906619742f888331457175c2fa4a298d262892513c54709c9083e10786b0944b07bc3084a2384121ac2384c4b90d7117c62f888368aab015438d87090ed61552510c58709f5287e2a386d6943b207c50cc4d31045184e0f78612940302cc27345f18be2284c41947818cca1b6205ec7c10f02022c05b80bd123d17c650088070be206f440581b11066175c50c89c505c220ec1a9880f14370b0435e49c5938a1b6250cc305102528060d88099012a280441788370c5e08cc1878812942f0fdc224852a942b1a4430e4a138bae284632e85f28e071dec3814a0f8972283634a86ae8e471c8c03a4a0b81be13f2504c0df05e1280641985d70cba1a4c0d885f3106e0f2c3058a01102e0f5440d8517104e281e25c86ae9403026c04c809500f601e43e285110c7208b45008448940b02ec1694a03817e139a500c205002e106a4ffc71500a927f629388030e0302fc27246ff8e021bfa4fdc373066a0eb24fcc3fd09f127de05f82d293eb112440b49f387aa17ca4f8c0bf037a0bfc16a475f8ef21d7a1b5c3c108e60fca1b4c36b00c20da24bcc36112f127be23e84790c0527b60fe862293cf279c4f5c56f0d061b924f3c99313cd27a60c785710b99279e37286e70ae225e24f2c94108c1278e23f83ec93c323c428688da93bf11fc1f949dd93b21a0c342892d00ce276e1b086e893b31b94373835f1259040617f80410201275e0b48173075924b62b3892c93ab0c340c8811e93a70d7417149d1881a18724e7c1f7045d273632d8602935b09dc033499d86161b2a4c8c30b0d9125b63dc8991135a25b43c3899d137926b64c887b9135a273c17c89cd0f15273e17b89ce937f145436649ad8f72264417b878f139e1e5c37a87a90d7e0bdc4b6878701b61e043be801b139a26fc4d649cf92da1e1c4ce86cc93231ee44c889cf0f1d26fe319862d137d273e010801f05720b524ddc58709f126463cb8991134625b44ce878693231e5c4b687870616036c3c0877d00361bd43d4899d0d9a27343c58991135b013408e80cf13761e724cec51f13592646316899d1321273631a862f137d12fe25f8484939717744e4c3fd0c1d271e2b086ea9317008c00f898a938b0cd417049c3868e0b824e0c33b063926fe3d8896b0f5926f617b86ca9377008c00f86f113161ef24dcc3530dd526de09a8332936b0d74374496b804600844b549b387d2180a4d8c697135f175430749ad932a1e724d5c5d50d2e18424d4c40f0c39269e14d8088934b0fdc30749918042007431c899093470c1436549a1897210a24cfc389052e0cc2395c7790e5526760f787b0933718e44ba4999866a1ba24b6c0df12d9265e1a9832c932b008c00f84e693271a14033499184261e2a4c7c62f131b0c3c364498b8a8e13aa4c4c50d130f1bd436349858a121b324c1c5090d95260631386cc92ff0c14364497d8a221b1a4bdc6910c3d25e61af806692ef1bc4365497586121b324b9c30112e30d1c4b7c1d705c125b63d084d30f4925ae2ea85f68e7f1ddc39f49698042007c16a496787d2113a4b2c6270d8d258e33c86e692c3146c363495f881e188a4aec35d0761256e207862d0c45256615d833b05a1255e2ef86bc92ab11fc033495387aa17da4a8c5d50be9253e337867100a9250623a8940929b181c302848107d9251625289449297093c32c49498bae1974324494783f218bc3114945853e02224a1c69311e5250623b86e4927f039c072893a927b213405f887e927707c40f98917922e001249cc0b309c924de06f82ee926b07bc17649338906194a498c6090c0618d40ed491d800a06fc48e492f89b6136400c492d8aca019a495c357123524a632a865904f611dc03347238e46249e02a87058e0a1c5a492c6930c21248e38080b90dff1bfc002492188be195a48fc005123b015437f87790e29246e340867f00cd24661ea88ba922f01d4381877b0e452456391807492270f04329491183f2188a487c1c905c9) (ReplayFast.packedGroup 6 0x112021c01d00852b963198a42845709ac1154abf8de22afa571c30513852576378895c93c700ac4f149df8056277a264c09b0991106e01e841a882b00f420a4419807a106220bc03d082d0fc601583f0809b00dc02644c78136131a262c09b0989034e01380d281af009c06b40d5804e035206cc02701b10ace04c82b2856f026415b4193812e064a0ccc0970331012601b80488337025c0cd404b806e012a0cac0970329251601e894481df00e407740f1807203c2079c03901e5080e01d820283ff00ec0ff40f7807203da1f6c02b07d90ad604c82b483c700a40f14197812e065a100c03b0401081601d820487e700ac1f943ef80560fba1fac02b07e9078601481e083bb00a40ee41df8052077a0edc02903b51d2e013874a94f711cc53d436b80560daa570c15b0b022b7e032837095bb011c08f4adb88ba195a56cc34d145d26c624b861c81eb234c4d880f5131d2b060c583b09363233c46980f5061e26c455d88b4936303d41878a9f119a2b042ea86970be626c420f86ae81eb03d44694ad78c4624be0f282ec87b31174351865281eb0f6407a87df10360e041c180890dea232c49783f7082626ec463492f8fbe1e7c4a3892e95ab28cc42343d987b2234a4b8c2470cad0f6646780f507260e541c08373040e1f7c40c879d0de21bd446a88cb0d2e0f64466863512e21b3443c8ad5116a12e4357865b0c0618141e581cb0852081401f823095ab0ae45218527118e211c569c2fb126d0f6634b89ab0baa19a44a889b103e61abc2f986d904c612e41ec4ad1808e0482567c3e70c0d2b360ea8604959719ec32984730c0503d607a88d29593246c3734ac7848e0caa390c72100e92b16137825287bb109c21483b507b92b0e2a683430db502ee05d834305a5253e0d5832a8e3b01543b6871c8e2f234407ec65f0db103d607a80fd131903d655388c701ea22d431a862f119a233c36ac3fd136103f655388c7061e03d445a820710321e743ee86f10dea235446584b90b0e2b0c35785ad0cb619a42a686d5119a253c4b886350c0a180c38b887903620f2c3bd82b905ae10a438882d101fa010a561c6910d2e233c317861f03f22b0a55bc2b901be2ada561c7df0f3e24ba3abc6350d9903d607a830f11a50f661da83d88e071c0c00243d98d621abc15584670e9a0f643b687568e0b0aac02a87050e911d563bb87549583196c33488d5157f0d3437340f581ea234c55dc6390d912ace32e88d0955318e4367c5270d9d255e31c8aa48e9702a40a580d8845706ac0f04221808e046207ac0f5155208ac3a588cd0442234a21fc1ad065508864b888790c6e0e9415186f515461b3446588471576255c110843f0c0d255e31b88190f3a1f7411781b112ae233c30f86230d2210b44e686b092af0bec06f858705720b5417882ef09fe255c05a837f080224ea3a5c22b01ea2aa4559874b11a52af61fb861c8e970e94151841d040e1bc446a874b0cd2233c5518847157625ec3584abb81be079410c89c310f20ae455bc2fb05e12a8e0238527023d08ae5548ab712e221e4551833511a60ae431b86cd0a4e211c06f82fb04560794178422b857208ac0d882d0956f2a8c19a834d156e235255cc0df108d2ade4668aab8cd21b62551c8d31566206c37a8aa51545299e023844e81eb03d431b8aa911a61f7c27b86cd0a4e02bc07940f581ea0e7c3ef8aa909ee299c55580f681eb2acc55484f711a623343ef86f111aa19a455280f502d20e9c55ac3350db12a9629386cc8e971a5c40c879d0de223543348aa50eaa1ddc4a889ab0db21ac43a581f304c60aaa559c63911a52ac60f885e10c212abe26185ca955b093c1954aa3865a2a8c1d34aab82de0cb2554c8c7154f134c4644aa58d2e17542f989b10d5e119c1da83d89547059c0a48194954306240998178953f18d4364492f925e232254ec63914852a6e31c86ce953318e4366492987ce180a344c3330656053449446878d0e0194344475b8ef21d6a54bc5f50bf217641ec4a9585820ddc18e4a9380c601843454387881a188a1c2c38701060e12548c5750ae6019a547c56f0ae2019a2c2c5850b662a3624584f89517018c0328366951312e4349865f0d5d2a1e17282e102ae03524a6c94d0056181a542c1cb0c09269e01d89a695071f9c04443c98a820f242314a7f8baa175c48147218ef21c8253dc3c108c52956476851b117127f626688ee8be30aec16840bd8be220bc4fe8a1d104602f42b0855b104e150c40d858709f229f452a4a7787aa1082516c1b112a127f605e8a2d104602f42ad8827143a150c2b0881b1026257440589fd1472205a07dc0fb09c929c633286d694ab026c04a83f707fa295216ec2dd0c0d02f605e89f5899a208a05ec83b143a17c44178a3b0136025c02b805b0a86206c2c08a6f0ba214942908803102e0ff434b860f0bbe178427184e50dae0f4433880bc8be3208c53b87850be2158402d84d907e629c44138a1d14f6150c2c3809b012a13e451f83f713e929de538882300ae016c53f45f18be229ec411854314ee20ec2b0867910362a063018a7d8796138a53bca711046015c02d86d314fd259e28d896694e328ec04d809714ee205c2908a7094ef28ec4118557103629ec2a18a75105629bc04d80970ba2149440187850f8a139427180bf079629dc4054a7b9046)) (q (ReplayFast.packedGroup 6 0xf5c2ba8b190b5d2e365be82bb12d206f45c5c65b170e0094015877f0f5e107c5c4c7a3147e1abc3cd84ab0c6614442274b878cb627743f68829170b1ac435782a7160d2dfe32d85670f3224b448d8685115e22ac2eb81bd0be92dee1048b0c95e3178c35e4259848a195212bc25710ba1e34403869516fd095e3c6880705762dec12b8337125a1b94578865b04b21ac25bdcb7b170715245c0c0c109c92dee3c6880716f621744ee8869146a2dfe3a9886c96fb0aec19c80c105a52dee15d885d0f961e343c58807100a277443481b716de1c6435e85d90bae17bc383886d01722c742a184e896f30044006803a96ef238c5bac4cb11a92d5e303860303522d5a5b9c04108512dbe33584b70d5d2db60bf85b096d706f42fc4b478b562d1c26688d4968f1334430879f10362d1c46689dd11452d1e3cf881b037a228c51a88d10ea72c742b285670ea516ae43e85ab11c92c5e0de8b148b572d1c58b85ab10c92d562a48545124d1dc615d8b548b5723bc47682bb16de16342c588c90fca20843d3882316d6239c2d586270c662db447488b911d61a5c25c86af0d6e19e413082a70dce229c39089790ee2119433b45ab8d8e1454288884b117202fc08085ab0e012dbe4648b6b11ce2dbc4758b4d0cf218cc37288b90a8628fa5b7c2bb16de145442582ff017e0b540d88b2f09ce23a41e586270c0d2dc62a284b296df0aec3638b6d8c4e2cbc4744b6b90461e9c15d88a70d7a175c4758b1d0a861c044258b698a2a2c7a5b3c6c70d962d94188884f0c4e2d0c4284b6596862d8e455862711592d8605f883c96bf19745074b5d8a121b1a5adc82d0fe21c8a259c4b30b592d66303860316af09e40ed4b55866e06e41684b4789962c5a1f2c67907ca2a4437249e5897223021f2c6850dce09dc13686090caa195c1f284a113c92cc625c8b3a962f2c5c5988b46883f107c35e4b4791da235c5878b4710fa0aec46486c905ee2d3c42580bf16a7139c16a8b51879606c43034b4f8622229a5a6c6790dca1b9c301847f02b615e25a5c1ff1693005c0d4894c968f18cc31388b913f223a2598cb3111d92d164838b4386ee0be45a0c1ef16192cfe3138633120e2cf64fc88c49677189c31988be96730c443684b31961e2cc446b4b3785f224d2598cb31114d2cd64f38b3386ee0bba598c4fb1646279a597c5dd0d792cb625284149657189c30e4b298e3e1bfc2f1823c962f2c5c4734b27854e1ada58bc317162e1e9c411887d11de0aec453857311d62c962eb86bc9647147c58f4a838c5a1b1a2bac093011e16ca2b9cb1d0aea15cc3a9c91b12f21b9a245c8231505107e27c841f0b59119e1ed8005800a1d6220fc3bd0916139427180b9083e119c3a94b2185761af258fc3110d952c5e449887d162e232258ec6e50dd20d8448d4b17962e239a3a9c3db0ea61d6c37f85e108052c6e32d86e4963305fc3868734962f239443282f9037a20843f287a5162b0aec35e82d50be217642ed80c101720cdc37f89ff16271514588c3d709c52c3e472858711ad2c3616082ec96171264251844c9613093c3444b07896e12c43914b0589f6037c42940d181a20d6c1714b0382da0652580c299053a06ba57fc1fd0c49127e043849f0cb21f5c1284afd90a22a244224afb8932132257cc4a3083524962ee892495ef1a4c3234af58ef61db4579c5d70be52bc61bb831a95df129c35685a3810616922d0c5a3010a1682576c08100fa1692575c17501ed250e4a188f4809b02540264ae98cbe19a447e49e781be212a3ffc8930db20cec43e4269856609d413486548ff7294c36b866911011fde01e803b0c491fce32987d70d1d1f460d587d08fdf06f44ac47eb85ca0b8c13b81dc8fcf146c3f1c62d0d991f7e28d87db8c661b323ebc65304de19623e8c26b03b51f3648983eb08c2194a3e4c6f313cd00663d180188f8b1e7c3e847c38f321f323dfc7bf0f911e163d587c48efb1eec3e1477b8f6e1df23bcc79b0ef51dde3c887788eeb1e243bb476f8f661dd23b6c7af0edd1d8e3c6876c8ea31e9c3b147438f0a1d423a0c7830e8500de0128036805b1dfc016422b80361d02044c02904550136012804c80930094024404b804a012a022c08d0089010e0468042808b00bc0224043805e010a008c0110111003e0078088801b003404440198fc600623e8c7df00311f363eb80188f931ffc00c47c58fd600623e1c7fb00311df63fb80188ef71f6c00c47798fa200623bbc7c900311dd63f980188edf1fbc00c476d8f9a00623b1c7e700311d463e280188e871f0c00c407f80fe006203ec07d003100f601e8018807700ec00c4037806e0062016c02d00311d063be80188103020400c40398072006202ac75100a900163a880048e171db4385473b8eda1d8a03ac77500e91c363ba870c8bcf1ddc2f347078eee1c1a39bc7770e6d1c4e3bb87128e4f1dec3a1471f8ef21d0238dc7790e75179e3b785e680eb1c9c03a40558e3e015238cc71900a91c3638d8054800b1c34002470b8e160012383c707000924fe018893e927700cc49d4ae78d26272a554c31315510e1e3148386931b18d44c64aa386262a8a4f4c6f313d105fe047817e8187007c06142ab81220aaa0e2c0210389070601081c0838700840e141f5806607d2201c03508050f6e01183da8977024c25d4045803a) (ReplayFast.packedGroup 6 0x181c30486290cb619e44618a0f1211161648485d711fd01ce039858482c716bc2d6816102c5050625c8a3f028216ca5b6c4b50cc21aba583cb0716d92f760bf80750e692f6e1de84f897b3052c05480d297af13344764bd5899a21925e9c4cd09962c3a5e8c62913512f3e33c86ea979b05fc58385b2974719e43044a0585760ce45024b478126023c2da416382fe1ccc25b892680af058c43e816300ae2e8c5a34bcb867a1b6412d831a964f1a745934bc986ee0b045d5c2fd126d2cce1608b32974721f442c8ba305fa221c5d5887e974721fc44383770a8e2eac5d185af058203ec177480b90160034008800f0eed2e8e5d1887e975720fc2a386db067e0cf436b88090f1e2eac43d858709c613ec2d7846d0e1a1cd40b0817e97572da443a41639756219417c8162977f151c4644163975621945d588e51756015c1bb88210f4a2b0c15d833b062e17c43b881b30ffe294c18e831b08de1c745d686bd0e8a01c432240a382c6028c09344ad895a0fec2134bab9756015c5df886706ee0be45e3c8250f521dae15d833b14a61b6423787710aa604fc18e40bb85760cec52986d908de1dc405d85538aa61c343b54bbf9756015c1bb8bbf099a21825e2c00f0ec52f0e038823c9783003c3be4bbf899a2eea5dec2bb0676294c36c854b0ee22ed44b485f1063a0c6c4ff81b3175a1c7c038865f04792eee17c8ac310321e7415d833b05de294c18e81630a962eb2259c54b09652ee604f84fa976f1ccc48a817f095a16ca322c64504792ed62668818976710a440a4bb18be21dc45d7c1b3123d2eb615d877105a61c34050872f024d16160bf858497570aec02b833b06ee2ea43d48825175601c45d6416582ca0c725d5cbab10cd2eb635e8a530db20c6c2a785510c8a069c12d871d0e8a08f25d5c7a9104a0be45cbc2bb06762df43b88a53063a153c5cb872b13fd2ea62a38a52974f030416b4b9785762df416980b9024d2dee05c84e48b57163c27c420f8e422e5c48a40578b56015c1074b47899a21e2107c88910b20ddc5bd887510161e444ec87530cb6221434a820f168d2dee43a880b0f2227643a98b470cb6221434a8b7b0d612e9634a88849747161c269887a97431ba4373868512592e5e4ff82570e052dfe2ed85d90e052d1e405879113ba22044ec87530cb628ac44240578b56015c47c88671152209c3d589dd11e206f44ec87530cb628ac47a4b158d2a23d202bcb4700ae21c458a8857121a02fc17f8b7f06ee2e5a5ccc58714652e5e0de8901170a06c45cac4e70796181a5c2c6271682241a5bfc2ff017e0aec16a4b3f835a094258ac87105f222cc438890d06222c540de890116d2238c2c38b3f0d912c562f88871121a0cdc19c87bd10721ff415d8b6911c6161c1bb86bd162e13ec27c841f077a15144ff82ed03ce039437f4057968e015c2d543cd8a4e2e1a02bc05710de0be402b83cd162a21ba10bc08d0122085a594c4d311c12c5653988350ff21ee458b408b8f06022c4ee882894e71eec41b89dd11fd0f3602b88b084af0f34271405784ae0be402b406f91be2da4429405784ae01bc5c28057162a161c5948a7316fe150c5ca87a316d21c043c44b9593b6246c5cb4b2985762ca258acb99172a2c5405e8b7f80b21ba258acb990cb6276c15d89690bea175c2ba8b150efe246c3fa405780de0c5c02b8257170a2dfc5cc4b9f87aa17e25cec51115052e6e3cc891b17152dfe2f8833516fe1ba25ccc6e700b30cd42f8405780ae016405e83670dd12e5e269869511bd2e4634b88ac970b06f401082bb170a2e54594858717212e565cb8b95105619e434a8832972f1ebc33c86950f6d2e564ed89dd12362e4e34a88fc97231b945948543171b13e401a841e8e63161c3984b85837a22ac5c2867917171a544574b85837a22ac0d88b650c0901be12b806f0b1a2e2c5c24b898bae237a5c3c6330d8d2e1615d896916fa1dc42f883350dd21b9c05e8b7f170a2e245c34b858be20cd4373865b0dd202f42b382bb0ee22df44b485f50bae2e143bf878316292e1632d891b0fea20c45c24b8b84ae06e40de802100de161c2c682bb16fa1cc45948b8914e62e1a4edc56713b52e2632d877f0f062e12594c6e70dca0cd41af80bd05a624b43e0c0bf0f462da43c4473189a62292037c257057625a43b8873100d201bc3e085f105aa0cd405f86e90dce150c05e8b7f162a107c59489dd0f461e2428a8b669653213c5b488da8f830dec038806f00d21dc45be82bb12d206cc5c587c117121ba419a82d3063a0c6c05c815f0b5e15144ff8b290d792e260de82bb12d2150c05e8567083e196c5c689dd004a00ac5c44b8d8cb61ebc46d891b11fa28fc35888bd041214444928a8311f51f061bd87c0971706cc0de806f00d21dc45be82bb12d2204c45587c116fe19e437488af066a2bc4169831d0172057c3838b910e311f0615d86e7066a0c740b182ee8e630ddc12b8b7d057625a45c583350be20b4c18e81bd036602e405f81270e5a1cbc395873102fe2e4c1af8b8d0f8202f441587070dca2bc433c8832971b06f45be82bb12d22e540de81b116fa0aec4b4802b0f061ebc3868545171a18225cacb87125a1b925c9c8110e1a2e462a285ae9717095c5be82bb12d21ba43738543017a2dfc5c68b8b05a92e3e2938a82971702fc32d8b8b0bf2))) (q (q (ReplayFast.packedGroup 6 0x149428b850d146a1a540dc8953041e1eb445e87ed109e2db417f8a050e32236c57884fb0d7a03742f28706946b23f442989f111a1248e3c186f50576248c037899992a6236c26988e680df1bd447e88df00de06f417c82d5017e132c46849238576248c4a9837705f20bbc06f8b6692a706f451a492385760ddc17c82ef0d96037c18888528f072fb437a82bb0f0626645e3478385761e6c3d781bd0f06149428b8789179a1e7a3c1c1bd0f061dfc00d856b176e254c17c892297e702fc5f8c3d509cd2cd637a82bb166a266605e8a3b0a4a145c401881b133227da59ac6f505762cd42ad89dd099a1edc37486e50f3e1a5419a865b13ee1abc3c484ab032214942e94b35966a2d0c4744b358dea189c4c48ba705761bd431386c905ee1b1c2928b3497db1bd42908a8314762fb45f881bd17e62f1c53f85f50cba2d0c4814bf396861eca5f8cb4311f52fb637a8b878a422e1a3b4c76910dd2f1e58e8571178d2f9e1e58a0097c712ac2e84b7d8ee22df45db8926842700bc01987ed037a084a107c093041d264e341899297b70f545094217842e06f44144bc3812e026c411855b0b9d1ede5d888eb0f6e27725d8cbb10cf200a40158608947728ec5e1456b804e00ac3cf856b09e928ee04b809b1476174a491c5d90bb6248a3b4c76911612f3617f8a40978f2c74564835f151d2f0e04b809b0ba12e9e3d1881f13ba235a4adc035006213f2045c08b10411da64ad8769121929ce2ad85930b991da615d8bd711a61af45d385e914e5099e25d80550ed106e619b81b9055208e43318266974f20d43fc87b911fe06f42ec85db176e0be4491433985760ce45d3492385761dc45be82d5124627fa5dbc3d70cd62daa5d8c96306c21f22539ca7311d929e622d84c492b70114486875d8de622c2022c07310fe1d7402247fb84221ce44ff854b0cde1b5a39cc54d077b0cfc36d404580ae2edc36986fb00e62ec442c887f077a0112385c4b9147e12cc2d9854d17c50ef651f854710f2133443e4211867a071633886d8808b20243e7878f10ee0ddc53c87ff05821fec44181e903de288c30a861117862c3417a8881077a0bf4572887b01ce0394200870b0e061ce43888915038a011415382108ff70b043fd82f706222f0c177883f03ca037c4ad887a81f703ec27d4a23935619a451189508ff718b43f388790a8e1b5c3fd8a818cb62a0253cc6910d2e220c31687310c3a29e443d4bc385ee2c325ddc33d0db12ede039805711122ec437888748ebb161c3ae4bb180e6221a3aec87b09a621f20f4c5e103d21842236c4b708da1aba1fcc5e30e0d02d61fc84f880e701cc02b875d016a23e443383771762232c19d88250f520aec52986d9063a0c6c5e5854f0aa2196c32f8669046a2394386871d11ea23c4322c72f0e8a248432b845b168a06c416b80b9024e1af403881a7834e19125d8c2f909be2f1a5b8c5270fb502d637888a880e701cc05a8b71175221825d6c86309a621925b8cbd5016b01cc05a837717522eea5a2c6050c1218cc1f64b178e3a2eb43a28bc293ef0bfc4fb4b07899a229a05acbd301691ffe15486710d611cd600f802105ad083e04886b6816b01cc19d82bb062e133405a8a5315861ffc2a586710f4a20844ff872b041e0c740518734841f152c41087a5124e1ccc3f2837b06f22f3205ac33b05760bfc56182d312d2294c05a854b09961f9441088d717622f6c35e40738eba015c03988710de221720afc11d023e05440cb40738eba015c5f3807311aa22cc47787bd10721ff40af82f9041d057e3de88390ffa0aec58388570622057c58b88c5097228fc5b886b70b66152415382a9124e2edc1bd81610e692c5e5a2819d862201d20afc8570f7a20e43fe82bb0d221a6c34e86950d2e242c4838377162e013446284b9147e2dc42d9854902f62f740b0815f09f60c7419088e3066e08d428a871d0cb2047c3a2845f01d608f40ce87be962f18b4398861d14f2238a583c2bb05fe02fc16a81b1037a139c48083cb0c12181c32d86330c4e2314483897b89721f8e34b86ae8e6318b44d440738de2229c5f688a30e6201ca39ac2f905dd01ce1bb82f900e501d629387e280e71f54408879705761dc45be807500e6228425c8a3f0b661adc357854316aa0a9c32d8bb70dd6057c19a831c80e72df43b887d510221e5c15d841d16860bb445681e512b601cc45240758faa20443cb869b0d3a01d439a88a109722c5c2d947358d2e22b4316897b03ca2c32201c3bd080501d648a807516aa1cd45834bed85762fb44514bef89721ada5f6c0bf05fe0b5427383cb037a22ac0d882d3066a1c042a18607179e2d8c5f5cb2f115d2f9e2668be711dd2fa62ea86bc97cf015c3ae8be58de2229a5f1c17d0e452ef624b84c68ebb1d7443782f911ee2ef45d488d2977b23dc43788ed1586137c1bb8bbc8ebb23dc43782f90eb92f863048bdf8fa2195a3aec8ed17ae21bc48688d30eba20d43fc87b9041f162c2c68b7d0ee20aec1bb82ed03ce07ac48a8b5516f6083a3aec86f0eba2d0c482475d90de234c15d8bdf11a621bc5be8771106a1ee415d875d118628fc25c8b550b661ccc0bf837b162f0584177475d8c162df43b888350ff21ee415d841d09a62384039cb1709f2107c35e8b55077a1ccc3ae807308052f7e05f82d5036206f447f84e70796) (ReplayFast.packedGroup 6 0x1bc43748b758a861392502c6f10012001c0058b7d0eee0b0416983350dd2150c380456b8012001c0058b7d0eee1e541bb82c117662f34004800700162df43bb856b17661bc40d08775017e0b4c19a8a0483430c440d0456b8016002400387c50a2e15aa3c8c795175a2f0c5ba879097ab153c36b4bc380160024003877d17660ddc160800b0012001c5e18bcd8a1a14943d189370ee92f0e37a82c70016002400386cb061e000c3b141a1804e00940d04bb3804e009417b82fb0f121eec5d7c52503412eb63ca800b0012001c3d58b750eee1d44529800b0012001c2a384cd0f892dd60058009000e2dd43be4ba785ca0e3417343b7876e114a5cbc3910b991d3e07384fa868b1c343a78344970b009c012831102312dd6013802916e92df6013802916ef0d741734b75860a0b925b6c2930565050e0a3814309c902ee2c780ba96cf1bcc37445eb849a1952270c5eb0dad0b5627082d48bd71af42f584e296b7036c0bd811896871434592c6f5134526f64de86e8962f17642ed86fe958b06f416a4a8f845e08cc14782b4946b1454515c3130d95288e34b86b093d3173c35f85ca93c318b43d949bd8ab61d424d6caf9088d2666015802500be112c5de844e92d7187c31289698c5a105248fc3d7079e247a4aac00b0012001c3d7862713f21dba48ec7c5122f13343a84845837e28aa416c67d0cf6019a411c3c7092e106a3e0c3ff0802245a3d3c36306ca019a3c5c6e70dca0d8c1b289548f071b9c372860502b626b23b8c3bf08351dae196826d06651da61968331052e2b1239ac1d70c091916234855285a317d435d82d08bcf05b40c943f983ae19f433d82e105ca055c03343b9904e003c0068784836f06dc48e4289868219d436c423b8bb60af435e42178d2e175433489510be625ac4d58a230dae1b6410786b104c611ac14181470e09084e18189c283870bbc14482f0837318dc023844a8367003c00880388343064409041658ab6208c0b2408d812602345d941658f4e2a3a02cc05900060ddc0b2886f09be1e2c402833b0576294c36c821106360c742a785510cb619a432f823510ca1c3438e88690c8a21b20b2cbd510c102ee1fd84f8811706840e1400380b20aec02285a9011606cc1bb81650a4a145c286852100061e1c17f896880070aec19d821301760bfc3e38847109221140dc8591000502ee15d833b042602ec19d82bb13ee21242c88b9682cb0be411d821707720cec15d8164842f0ee411d821687730aec4b4423b8fde20a411d882d12ca1bd4408423b8d2e083a10bc5a90ed5079e05f80fe8373163c4fb884881770aec19d82130176211a0d9c33b0576079c29285170a1a084c1bb873514a61b64108831b063a19bc32f813f0e1a1cbc0d982ff03722122109c80113ee20620f3c33b05760ddc39a8a530db2084418d831d0cde19a432f813f03ce0be40d941e780d201ac036881110521bd45a1896516b506ce15d833b12b206cc09f8735162d000e19d82bb14a61b6410885510a9e19a432f870d0e32249c39789150d7a0c6c18e823b024e028c00184fd07fa179a0b2c165172d06e605184fa8117016419d82bb06ee294c36c821106360c74337865f05f204fc15d833b0e6a25640d98835162d016602283170ed2016443888070f1a1bbc0dc85830116149428b8521107a218442f80bf10ca084c4ee8bf110d1022e2c186ef062e079c045886483cf0aec377878d100e2f1c436858313d21f245928868837321740dc85250a1a20f4519886283730aec1bb8bad0dde06e44de82ee83731bbc06f8b1f107901663b48045037201644598583062e1bbc0f38521114e084e2ad86e50dd22a2c13d8367029a054c2a085cf092a13120f3c6ef0b060c5c453808b8ab6173437286e902a601be13d836680b31bd402c806f0f0624040de808b11c61bd415d8b690d96215c17b82d5017e2dd2045c8ef0b1e164437a806f0f0624042c182f9037a1ef441c87fd05760b5426688d5017e2df442b891503222f8c593406f8f7a20e43fe85250a2e1434290885711aa238c1dc88c480b30aec2d4806f0a4a145c286808b00b2278442489f1118d0166045806f0a42145c29286f50b062f0c17c8059057625a44a98213042e213c46683b91179022e037850d0a4a1bd415d81e705fe25a45d385831786022a0f3c8030f122774425406f85f20aec37a83f903ce266437a8a3b0ee206f403782d5178e1f042b541e794760aec2c8858f06ee25a41778b0d006203940f581e70d7a01642eb85e31052245a02cc771146a06f402c4a35946a28bc4754a35978e2816374855b0f4d1dc63d78bc711f90fe617c86f512ca160c4f48a3b06ee2c340f787b30f91022e2f485910b1e022c3db837705de2c3401880e503d6079c39283f90d7906e63b48045037222cc3cb88110faa28d429285170a1a148442188a3114a22841dcc041017e0bfc15d86bd09ce03fc16a8a050ee20f441dc80dd175d28d63cc86ef147628d445581bd05f2254c2f888af066a2b245b2c5710dd12cd62e685d30932131251ac6ef0bd22d9436341b98ed201140dc8a3512022cd429285170a42215c46a8bf311892cd651a8901037a1bd415d837705f20b5417786cb0622215c05f80df16ed28d637a87830a4a1434491c8571466238a3c1c37705f22e1436341b985762fb459a87831246)) (q (ReplayFast.packedGroup 6 0x13441f6482f878608323e6c4cd0f99083604d8827012e20ac1068603103f30f4419865b141d201e03d801703521054311420d906e286440f8097105618d44038627105e0ff404d882709721a5c35b8427041a1852606c07900ee01ec0e88c0c987b025c415865b0cf230f2069c01301a530f65fd883a98770cec1694c39817e0bec1694c3785f62902605c2311816081261ac30705c930ce19d86d89863075c18082e0985f06a40ff4c2d8a8e29d2615c1ab03b926964d284469853093c32a4c2780260362606cc0d09153096183851d019e2b425fdcbfb0dad308e3348a4a97f7026c5fd8826984319a436b4c1f802606a449642f185720bc260ec1f50e361d1c1554c1b8bb6067c2fa4c19869a1baa04bc097106d27d605580d4812f025c4fa4c1785722b4a04bc09b104e025c41d878d8cd2287a04bc78d105e204c378898f100e01ec03c807712ba202c04c8097182e0ec41a68059101d305e0de82f70622200c58dc2b914811e36409807900ee01ec10b883b12ba202c58d82f7061e0c44403880305721e3258dc09b104e01ec03c80771026085c41d895d10161bc434b80bd0132025c1d8834d101e1b2402c8639102e2c6c5034c158baa1842609c1e3035d1e0633285d70f0217d419a81b105c1304604d8044981f19b44ff4c0d89b613643a14c0b8132025411981a9046128ee11982310352078204dc09b1476149441b4a3b902628ec37a883694df154436d43d18a9e0f442714a1d8c4e1b2204dc837143a29bc401809b012e02f42e78583146530261c481ad066529be5378836939b27342714c0781aa0b9a249c4d30915123624684930d5d301626c8414980704d41984c018ce61b5a5ffc6690be52ff621f81fe97f7151c4fa4bf9882a18724fac9f510352fde0f28622939b0f2c4e686d697eb047c09080a701ed2fc62268771089d2fb6315868e97d30d843d94be386a60caa5e6c65d0c8d2f1e514889a9787093c32b4ba185ca0b840ab8ba097670b841a8c34f06a2019a5d6c2e505c21814303815709022e8613d8066970b18bc4ba4b7d8dae1b6c337833f13fd2de6184830b00912c76295804908912c26241815b00cd2bb63d983650dd12b2601180210bf12b1601582c30e0d2a46401800f002200343ba4a87896e15141e74823889e208c2254a058156035a4fdc9fb05da0bbc0f780df10a127ee46e8b41112127c621e89e28f170b94055892c876b0ed427c4007800e1e2a3d3c0070f4d06ce00381b29327001c4c9482d800e20b24f0c007159115ce003857287f3001c1fc4783800e1e0a4eec00717411d4e003875293b3001c4ec49bd800e2de24ccc00716390f9600383e492f3001c584407f800e01fa4aac00715d901f6003807c8073001c01c4081800e020201dc007007500f6003803c8fef001c3fb4931800e2a42344c0070d1124b60038a869257001c4ee47c9800e1f2248ec00712f1246e003892c8f77001c4984067800e019a3d9c00712351ebe003892a8f57056c0a7832e8f4711cc230427384e60ad23cfc14d026d1e263c486f10ef91e6613582508b6b001c2da478986ba1ba4003835d0f321d0c3c48ac90dce264c241868b0f3709e41704799860a1df23c4c9db0ea11dfe0aa81948bd7053c09c45b58d221a5c3fb876e8ad70b8c173830903b90e76003839c879f161c2d641b787ae0f3c0db449189fa124427d439d8de62f1a162c5211505085635285ea8343148436341018dee0eaa02fc6f10d910176253865280af06242e5402b858a1af2014c35305cd001e0038798804f093432c401b853e0e22005c62f0d99002614c8332800f002c004800700ae1eec00d87bf069a1bc44de8057000e0024005801b0f7e0d343dd86f10dd2150c0148ae30eee00ac1ce80270ee900ae3d5834d0de21ba400480070016017402f802b00321424269857880570d3437886e90a860024003800b00522b8c3bb80270f120c4428f85270f3e25543cd40278016002400387011239006e0048007001624740048007001600a402b87bb15c61ddc2b587af00361dd405f80270f561bd40d0879b005600a4303800b0012001c4c6876300820bec15c86270ede07bc080821505a60bb40bd82a313f5068601580290c66181a013c009000e002c01480570f762b8c3bb801b0eea00962a38700803715ac3d78009000e002c01480570f762b8c3bb82b90efe006c0d087ab0a8e009428a87a30b0e107a012c7bb03421eac1888007004e009408e812102f6061407b8ae50f3612e42da47958a8e138a2b5c7bb0ad61e243ca879b14ea151c3d581a18a4a06823cac5270342266410b89e08ad70024003800b0052015c3dd8ae30eee085c3d9856b0ec61e4615c89f08f1b02fc562456b85f60ae40128029061e18bc11781e50cd21b5c2a387ab0dea1b442868a090f4511ae0ff8624868319cc5b5846b0dad07161a081c480af015c0058009000e1df202bc0070012002c3c887bf16fa1ddc37887950582015c17c878d131e1dbc35e898d0baa1eba02bc0070012002c3c887bf0de215ac3a884cd0f3e2df43bb87950582015c05f878906221b240228635131e1ebc5f4876e92ab1ba42a186c90b0e29d44aa439d804e0094003831116d2048408e818501ed015e502878906221bc45be83770582009401482ef05da036c0f28b85175a0e741148056975b) (ReplayFast.packedGroup 6 0x13341e5836b1786338c2ca8cd719cf1bac372834d0df93396478821711e5338e1e5836b002e0fc41f9843d178611e46698cd70b92172c1cb86f899af335c4864ce18b0e23c266fc54711e1337617082e7060e035266bccd719b7138c2a388f699b3242c509890099af233450988d099ab23643ca88c699a7334422a8c6499a3150419286ea999f0ae45974ccd8bfe005c1f6847308f2150425483290832332e30c81ae99931b5c4518cc78a8e22a2662c455002e330e26683f30c66319437c4cc186ae019a65fc59702d6172a21cc43908f20fb2504c1ef141132f610b876c99770d445e640ad82de02b407b4cb980c601941b74cb782421d5c0264b6583ae0c0417447c98de62d943e44c8380ce32046414cb583922902659c62b1963072c4a64caf83a60ba2656c62b0c3d32ae1b5844899530cec07e4ca7855e08a2652c6a90c45328e26285d28e6f1cdc38c4ca188be094264fc00d00793276008800d001e006264dc15901a93266118822f04e20ad264bc06302a2325626285ca992724b406a806103b9324613882b2991f125c20a4c8d83a20b92645c40b0a0d321e24186f1190e0eb40aa8067191309bc1954c87890609d4033814f0659321618783a907560ac40aa80669907032c1714c8186b60d640334a5d8d7a177c52e47d78cb21f5c3cc4c7f89b2136c3b74ac786aa2b1a2f3c5d30bce172263ec26d04a931ee316805e98f3072c30345738de215ca63bc1c905c12cb630f8b2d0c4531d637a86ca98e7074430443198d7a0c643244c718092111a637c24b001d31b60e6836305cd31ae312861f0c521052634c34b0692019a633c629012931963758c6386ae0d540334c618dd21b941ab899298bf252c32a87af04f611dc3474be984860caa012c02517d12c260128b0896f300945bc4ba1804a2e825d9c02517652c760128b1c975b00945d6439d804a0e72003c025000d1e9e01287a6932700944c947b7804a1eda416c0251059278601289e08ae700942b94bb1804a2ec21fcc02507f11e0e012878293bb00944ee4b9b804a2e6a3a9c0250ea5276601289d8933300944cc43e5804a0f924bcc02512f1003e012800e801b00940064011804a0042498c02512611a2601286889257009449547c9804a1f2248ec0251239246e012891a80930094024404b804a012a4a2c0251289019e01280668f6700943d947af804a1eba2f5c331065605c42f54621804a01dc0068011001e00f4310455f804a158c2af8066946f175c51b4c5d84ee078262dc14d0271316601287a70dce09e41734bc1804a00445e04c57804a075c39a860709022e8262ac1ef11e5314e2e685d108f61312628c4d701dd0d460128350989f09ec13c82e8989b032c18182e2989700943168449088a149c0244c49804a1ecc32a4c47804a0d5c1aa832500ce246c22d8540978b00940088bc4988b17540de85f698870a740ff4c41804a15a42b6806684a3195c329829904a130fe14b8250987b00942b285670f4e2782576c02515da1b92611c0250de21d4a608c30f0016220c36587570de22742606c58713f1302e317861e92bf18c44af4bfb83962c025eec6290c3d2f360978330977f091c32a49d19102085c444480382ee274204fc80305da0bbc35e809f03461bfa59fc1770b9d2b161bb82c105e92a06074807c94db01144394a6b94d621da520c1f9045d27462ca880a937b0b0443949a7912e216c611889892cf01842c0495d8cd2225a422c879110629b443b41b3804a00340d9483b8baa17ca41bcbbf11c910d62188435090920ce24a8471098d06660cb819902a2011c08e482b86220eaa413c025001e004400687be9037106c40bc44b089a11e41f94813808e08ca407c04704611aa614e8077804a01da001c207000501ce16380728ccf199c42246a7804a052c033457b8d4e021c35445778aee018c2bd41638aea058a401c6bb158906de01081b68f8300d43e04059858e0162047c08f17b9127e2eb8bcc84b7129c24f41a784b6069a3ccc295167d02f60d5879881370094007800d00221dba04bc025001e003400887c2812b274403dc025001a004400787f680f300944d34077801e26f202dca2111c5009603d807900ee2574405802500b60bec401405b804a0bdc04b882b00b6205c5b88836804b01ec03c807712ba202c04b882b00b6205c41b8967103618cc40980950622200c15c802510762fec32d860503622902012c8371026009405e86f10132203c4ae8c1081330d343744095812e20ac02d8817106e18cc409809500be20ea04ac0971056016c40b86331065009604b882b00b6205c41b89671036204c187807b00f201dc4ae880b0136209c04a898f0de22dc441d80251005025604b882b00b6205c31b8099012a01e4605495d906e025c415805b102e18cc409895d10762fec32d8c0d0c0928661bb8b0c90672fec32d805b102e025c415860310660fa440d4833812e20ac04d882717f6151c540482f80260744496481f8a8e27323e6c0b309d51d0e1e184cb07d908361fe842080b7204c04d8827103e20dc05e805b10660834403883a841b197c5fd405b841a20bc02d841d07da01ec03c87430d5a025c415807b0f991d0e106805b083a20bc1f68097105620dc313860514321d0a403c6f10dc91d0e04b882b0c4e1d0c26588069433083402d841d105e)))) (q (q (q (ReplayFast.packedGroup 6 0x17226b9c1bd111135c62b089de864713641914d6f8d2e1a544814d63860a0b8a4f8c59509510c8e191847f13e235bc2ff8d629adf0c8c23f84cd07e527c626c89f09adb138c4694d6b8cbe22ba4f8c4cd13e135a634a865f140d2e265c488da9acb238c4448c1710ad27c619189f108fe277c4f1842f087618a431b8d650aba019c6a88d679a1e091c32a865708ba1ab26b2c9df0796136c29b85350a5e35946878bc30ca602043564d658af6336c254891b06aa277419886fd052e0e0c5e04d51921221bc514890499e3091c29a865695eb295c45749f189b2354457a8d0f0646133429a89e30ca618a467886ac8a6314c432984a70d5913c627889f09ac713345a24d61913a294c443492b8de224aa6afc55d00cd354626c8d509abb295c4424ba7974e320406a830305c1356e0ac815b05cd35462668d509ab3224406f88409aa32bd42ff832313c618a46a84d5787220e4c2e84d55835e01fa6a9c88f00b221e26a8c47f168a352e44e89091a32241256dc24515b6003a6a4c33b10e934fe44e886f1682241257ac4cd06520c8a524c6f116d10ca626c89de864713346a5832309b60ca431983e10ef90ca6194817715ea352c68783231a66194c253801114923522194caf51a96343c2ff8d3f0646136426d83291a8e020422d8b451781353e1a882e69a97133469f8af506460dac68484db0652352c32984a700220fc4040877d1a9b18b43564d4b853e244c03f43298a820ca432b4d49801a1df269fc4cd15ea34fc19184d91a8618cc68f4d4789b601f26a1cd331a860fb269fc32315ea133469f4d4591fe243410b89049a7f0dac6848d3f1a3a0dac00883f31a8701941284d3f853e194a57ac32315ea34fc313863509b613646a0c77b0ec628a43b74d3f86463482654c89d1212243465488869a7b242c4838a2910e11c5e36d85470e2d34ee69b82b900b234e644d8b2f113134de43988851a32220a694c9091a5224325e3c899178e216a69ac6ab00f52e5e1c98b969a6711cc1e083ec9a63227402c88869a5f23cc47a8a2910cd34b644f8059111134ae448805910f534a646188f715122412693c9091186238457389049a4b234446388b515ce233a691c8af114a228457388ac9a43136468fc4db0ef92bd62668af494f729ec1e080809427226c50988969a3710bc668c3bf0829306618382e295eb0dac6848d1b15ea1b9460c86f10711306668f836b15ea346c19183cb183233443728d090dfa1654690446b8c5e11aa57ac3231a362bd2690c011001a1dec509876c95eb0dac68483cb1a3a004400688270ef61db43328af49a3f346c1b58d090715347626c84db0101284647f8a111211346e1918d169a0702a46814d1985822cba68bc4d909b601fa68acae90db10fd621d847907e90db6031806506d933ae21783bf07e10c8e2668322997f2ba468a890086470c8c00b8cbf19d617fc689800f026605dc2a08a7b08b6093c1f686550c521ab2689c29b1a1b09240d74ceb997e0c8c00b83cb07e60dac1f88065178610bc6758177001e01e412483811a1a344c31c8cd71372304a66bca7f19ae17cc5748d158cba242a689c177001e0e044584d1185ee0b82686c62d116133ae5e1854102660ca40078079053e06bc57f81b119d618e4685ca7f0bee335a683c217115932fe1918d0b087610f41e58d0d0bfe18a431b83e70c66341c53d8d0f001e32fc687800f02e205ac3568655048a019c1c28cff1902057405984e711a5343e14f82970ca934361918d0b085e10f400b83cb07e60dac68480631a0e0194009800f026e0a7c2a0865309a62bfc2d28d0d0c72078c59283849a1b06c46754d0b802e0fc41f685ff08e6341e6838d0982ee05c42a04d07801e01e414b81ae9a0b34040228897042e2262681c14b026d3406022889e99ff011444e49c18576270267ec88310f62214573887699f7047408f815101b133e62ee861099ef24f42734cf591a217744674c5598aa219a679c91d0dd50c8e1918cf1810e02141c54cdf99be2332677c087010a0e22676c8fd11b623ec57388bc99d729fc2fb88fe864713341914ce1861231da666c30905c133160f789aa9677238c2c388f895fb338446d493b91e6161c46e4323998a005c1e58ceb0c6617fc31383ed199a018c239859d0b2a2f0c49d8abf0dd60c8c0d781e5115a1a5c492861511822bae1fe88de9277160c3198635009a189c0098afd15d61b1449d896d918a238c4858ae7120d24ee3198635009a121c0098cd5167606bc19182e101b2023427d84f901b625b408c817b01ce039467783fd07fe24ec6764cef8c4e23cc59885b2967718cc0f284f916760ff4676c92511812cee31388f3119e2cec2a38a3e95fb2bf446288e313f2241a57eccd509f6037c4268afd10a533ae662801707960fcc1b583f100ca2f0c316863914fe33ac6768abf13721bac0f18323035e079467788fd124a23ea677c9ab115933b64858a11120133ae6758a7f94fe23f42ee88fa95d7021c042838915d62b8c18880d9023933ae57485f319af23f447d8a2910d1331626683cb198a16546738cda99a728cc42b4cc599ae0f2c6698ccd087a10bc21d862919d2331466dc90d19b6234a674cbc30af612a2666c4d30bfe005c1f68ccd08e62f0c2a0857b0652185c0d74cc58b92172c1cb8cc499c723842c388f699af) (ReplayFast.packedGroup 6 0x346e09985970a8129f602b832306da136c4dc85ff14fa189c3198b4515c6018c0808335178e346a6aac8cf041a138a6a1c4db1786195c3bc876f00320c9c2a0858313f134fe68b82529a7b0cd468dc4d3115e03f44b64a7d8bfe015c191836d09b626e453e862907da018c23c8c070b26369a688c4d30bfe346c68845938bfe1be426d85930b9208942ca8d1b1aaa3442686cd0d001d344603d8d851a69342e007824919ff14f41994c07868e084c6034a7d80ae26e42ff832306da136c1f7864107da25cc031847919ba0cd453e8d29178f2f0c0408a7a94fb1be42c985c90b2a29ec4b680fd121129ee3298d8b0d590fbe2ff83e706a2353c195832d0d4e090c3be436d88e60dac1a885ff06560cb46a781350d4e091c1218a7a80af0f2c02b880706da35c437286eb0dde1bc453e8a8b07de18e43168875008a225c42d8c45113129f6266836d100e35c402b86eb06ca1e9c239836307e218b431c8a7d14fe1af41608bc699af335c45440f1824603c266bc5871149168e04385a297ff01fc040807d19792ca610b889686db13341b6444180b222021b6c80700ae0fc431c862d06da11046824a7d9b16194c128865709b635340428d8c88830db402b880707e218b431c843d07ea277c22086f50ba606442b1c9bd13ae21642b1444186da015c40383f10c72349a1b6c057100e0fc43168639088210f41f989df079601941b5836d060a29f417081dd0356195c66b4a7d866a29f465f86d91a7929f61828d8b0cae134c26d80bd14fa24b24d3c5d517fd0db6032806306da217c0d881dd0356195c6854807899a269c02b86330c6a189c1e589e3100e368c37286ef09a62c0e45684219a5e108452689250abe07bc1fe8862934f13344d349d7937a241c43888891aee2cda42cc0591106216441f81ef05fa0ddc17649a780ae18cc31385ff06462d144f18da300ca018c31989e30bfe275c4d386331a6618d402685ff060a217c17284d309b6035453e86bf021e0ebc159828d051e06bc68b4a7d860a26741d08bf50246047a508c5251649275e031836d10be269e31386351a75217e26d81008ac7269c439455f918228a442f4557841a233a278cd7911c508366c8890682030b9c170830b01a9015e02b81010ac2234c2a18a7c8203015c0808a110c52275a080c05709e211fc50883230796241458189e31186158c2af855711ee12e410686f70c8224342a188b1056228f4080420d918608344704b03913a17fc31b8d31116232041bb8d111a7d275e26689e2820304041d4830d032a2c0c04289d7082e141a531c90711c623e453188c48ebb366c36d40579422015c37286eb165218ac3ae86fd06ba33fa3aec0570eba1b92594ca1100ae1b943758d430eba23dc1e58905118612e41068b289a8718dc1f387a7123a349e4458d1f80b221d209bc0df1665027e2a084db026d015e02b8a1109a6027a575c65f0d61164e37c85930a8217242878d80813f13345758d1f15d60fb423285ff07961ee43fc8835113a242448688d31ada34c416083770aa203f4108833513fe1c6457884e70166027c17b82e89a3f18ac6934aeb8c52352a509c89b00b2221212cc0451129060644f88950a8e223a091c1750245059e2698d26824705bc2a0405794220c8c09181810c5218ac1ec84cd1a660fb46a18a130ca635ec23c8b6d1162015c37b83ad02da059c2a0405789a6015c0c4852d074e0c0c69842258b2e15040b385ce830306046d24101820208941d64181824628442ff83230c6e0f9c4588d970dee060412c4adb855a09f212cc4db1a3e2bac043845d00ba2b6c32986571b1a15041598d988303021404186ad04d20eb40c0806704b2347a6cbc8b1087610f402b8a1107d217fc26d8d1f15d611742ca8d970a812bae6378aea9aab362c04b405d88ba0172091ca1111623684314862b0246369c1f58d549b4f0f2c66d412387b2133419a8d331426195c2cb82350a82048c44e82c1063d36866d08da5899a368e69983ed1a86194c32b8d8b00c6004c6c680850d5936864588a110c6e0f9c6aacc811a612bae32a86a91aaa1ab202bc59700ad108648188c113ca2bac2104d9f91ba28cc4284cf7960a237a130c6b704c21aba18eccf711950a1e18f831d050e08f26cec8911af2294a6cdcd49111536660a483ac9b2f04dc031814907da10f421d85ca9b2b233c46389f9116936165808d168aeb15d44124d7991b2151c4634a139a66350c6c5800e942335e46b884cd09b61b9437583f307e20fd41b58063087a284c04280831b0a284432986fd0d5a0d743188cfe83831cdc0e04a13899a0fcc032806306d6136c6bc8d711422194c32b8d8d04a128466bc8d710dca1d746bc84cd1ae20fc41e58a130c62284203dc07b15fe1fda6c9c0e50f81029e0538038942329fc5084a138dca1bac37e835d142535e61e58d79099a136c4ef83f307e20fd41b5806300ca10f4329865704a236346c78d858b2e36126c8c54711e5363e2668cda9b1b04dc63784a70a81362e32982990cad32f600688270136003c65e4d8991aa222450188569b0f19a46194d79879635e26c2c5410b96059c09b4d8383a60b826c0c6f90b9e059c0c94d7f986621fa509c045142535f6022888a9af7091432b4d039a060b9a4dec2b9137935e647f8909121a19945794d7786ee227a6bac43d0876)) (q (ReplayFast.packedGroup 6 0x1df2603c5410ca20cc25d3cd6d1a4217f44588ba70d1a018c26d84cd180d2e9e1a3806500c209bc6448c03099a2e9a6b6c9051212333c4434c89869232226afc8b50a8e22ea6aac4d909b61f0a6a1c7d1065534a64dc81d9123534866948d211786093c69e845b08ba19540e780670d5a04bc687836c9a7b2f0c12781af08ba195414e86ac9a53354402b860903963482688c0570c11342e1a4843f022d340e2e483a10b95110e2e784430b99320e1818c82978300345e04cf989b2351a2c0c7ab0b01330e2ac8d5e92cf01944b34b1b865a0cc414b825287e70be458d432984ee0dc202bc4cd00ae133412086291a15015e19480568483015c23f84cd048213641f948079196161c46345ff8f4e0452120c24109b2201a2bdc86311ba237c0f78cf88a5f246c21dc5370ed510be46584b9116909062ff84cd00ae11fc12084d916890c8e1a881008483015c23f83230482019c097815b06590906297805706463444217843b1a0615ec12085350951090619180571a220f8403085ff08fe136c4588241178204cc661807c9a231334685c05708fe13641f649cb83de218220cc57b083212a43bdc00f013632746b7877913961dea681c9710a721daa67ac58711bd09b6136865699d731a41974ce9911a27e444c4cd98de2276266ac3ad0d820e9a665c299052a1892297c52f00ad330e121833280af136402b4b03997e2c0a632c4a70d5531162ca859700212c0e48588c5141e23e24d3c9a711e927c61a3830513e12b6e4568a7d9156085c45949f186560a341d4479f918222144688bf310a50906634824100cd1dde3cf8d028edf21e40de88608e2b242447f865d12122bcc47f424184822b6a30cc8a50a5328cc421443d864e195a21cc1330665108634a86b087eb128c2538624843b34340fe800e822f090c0d7405780ae045c1e584cd09b6087415a842107e20dac31c83f5178610e21fac421099a0fcc0328117043a0fc431c81e3056a015c1e583f5157e10f445688ab0a522214622886c8a5322ac6b788ad124a07940d78235129110f626d84398eee1db463f8c450ec50fd61e584cd043a10841f88cd909b60ad45ff8cbf022e0fcc032863903c633ac1b583f500ae0c8c21c8133156a0cb221ccab50a511086266821d056a136c02b86331a662f1c10e84cd09a60ad4319863500ae0f2c2108abf0dca1bbc5814421843a13342ff8b4508f2019403184d3056a18cc20c8d330c6a015c08b8323079610e42bd843d0841164e4608c0d11e9108626684d308423552294c32d087e14f46748d0c887b134c2668d1b13e2003c6868249087e0ccc1b8853d0dea173c0c8843d10ee220c43d8a5b107d10f621e88d11406214a21ec2b90d7a33d42ee8a0310a110e626d84d30ef231fc00c8ae70ef50ad6313862d07e1087602b8439099a0ad41b584db178e10e415a863d00ae10f42668ceb06d60fd426d811706461df4673857b1a3627c453e800f0112088c10e82a088cb35cc438443d8872133415a8ceb06d60fd426d805706460f2c31e8bff178e15ec66d8d1b13e232f453e824903ee088c1504439856a133408b83f10c620dac26d80571ae221bc47f888712a624221f7c07f010201f469a42b589b61df42c983ef0c56015c26682b5087a34cc26985291a360fb423284390bfe136c19183cb1786344424385950c320cac11a87b9106a21bc469890d1ada24242a886950cbe1ffc32487150c95164e26d877d00ae17fc15a843d099a10e469984d30a52346c2668d330ede015a15ac4db0efa045c15a83ef099a18a41f6847900c634cc26d805707962f0c6c78d1b0b2634442ca85cb0322234c4438a0310a91c562f1871497d3335447146198c32150425483271995186630b84a7035e0c9c2a043ef89b61df402b86eb099a18a41f684791a6617fc26d8bc319ce346c68885950a820c9c0d786190c2e27c215ac5ff09b60ad41f7877d099a34cc02b8d1b07da11e43b7c4d30832190453e859519d10fbe26d877d099a0fbc15a8d3300ae2f0c69443ef899a0ad41f6847909a6106469985ff09b6015c1f78d1b0c822f1c2bd89f114fa1df21f7cce700ad0ad6266805707ce31946d384db0efa0f9c02b8323056a16542cb8d0a856b10ec02b83230b96172466183a1031e0ad21b6c24f0665045e2668116856b2fa4033411780ae0c8c08b847f13be278c1a88633065a04d41f741178646015c1b689b909b61dbc21e843907e20fb42ff8063180e134c15a86270a5214b468d86f90f86045c2e785951a15045e087811719190ad602b832306da1dbc21e83f109a6136c1f680630bfe301c4dc82b50a5204046a18d3c856b1dbc21e83f10bfe136c15a86c50a4a24b215ac32300ae0db43b7843d07e20fb403185ff00ca10e415a411585ce045417042b589a614b420c84db180e19041838c3502260ad43be8d1b0af627c453ec00f03ee343215acbc31b1600ec15a82288edf015c191836d09b626e41e58a7d07e60fc40318d750c5a1dbc5e18d8d068e29fc65f85f31155363619581ab0201269e2a388d08edf1dbc3b689a70f7d35d602b89b9079635d466d4d81835a18926baca7d07e20fcc032806300ae26e4191836d09b6346c6c08d75068e0cac6c6807f04a536361a3832b09b606ac6034d758df235d42ca8d0b0f85360602b832306da136c6b8cbc30ef9) (ReplayFast.packedGroup 6 0x20a43f687ad01760baa705c2170881380614d82049a0b240446286d511c52116422888095cf120c34749d78abe04fc57389d70622157c2b14465920211944a84ae78abe341457389d793ae085c4554ae7827e18fc2908c748abf13342af49c9939215ea309c5fb105a381a2afc4d31c1604fc700863312da382c09f8e010c6a18cc309855f1ade15ec1fe8ae7115e284450588528c2738542ee865f1abe2a243094e158b26237a705c13f1c0218d431984d31c16238c46288710d2e0ff4708c1ef0c29382e7008e0b027e18cc2fd8e07105a1a5c33e8cc30cb6384435788a10956063c4f44e118c6638347088e139122296c4204e118d2e18cc706863506ee0b043578093095612bc4f4818f114a21743cb87d510860bf452e4e0f860a20ba706c30b0a4a032c0c68cb69c17380409f86330bf6381c32d8e0b1abf357c36b4e0b97420c144528c0d1151381e30481d903a2094422e8d170d5a199a702c8cb181a231a700c4d31c02381470388e29c132c944594e07920204fc34b89af118a18e409f863f1c0622ca702ce01042e236c44b88290fda1eb409f86971c0a18e445e83fd01760ddc16082eb94ba13f417586149c0b04fc31f88ab1c0714845924e01827e37f448088d514c618e47004a63918a0f545314e019bfa24046ffccc510e118f6006863c9bfb37e45944421917a2bf42104dfb91fa337c52b4df9842e1eb44788cdf15fa236c36b86db0ce20cfc6fbca33036d27ee17e89fa9beb14944ce4df38aba036208fc1910a4a047c5fa8173075537c60d4803a8c27219c46c83fd0c2537be1bb888e9393272445049a58d0626926f6c2f9110d35ee0ea827c9267246c29a86811af51fce29a89330fe537ae34281cf0c1137a625084629bcf237c49b88529bcb217451488ae9bc722042ea88829bc320b4326855d025215026efc5df07b5377652b890295ef177457b4ddb82d605cc08f4dd9801a003c334876c9ba323ec2ab8c209b970c04171493388b624ca3a6c2b1074d1cee4ae86d68e2b018c241809e8ccf195405e86088c7b003c008876c8913122445e45f7934e242a244c8fb084327e446d43d791160ede6a486d881d703ac01c41b782c613ea09fc13f11fe13340db89090cba241434b8dcb110e04fc31e820711a61c54492842107ae0a0c333849f0d5e0aac24483b70e761d320dbc905036e21546e588870bee37443d98567116200942ea8dd7025e301c2c184d3146623826eac7b30ace1ebc3744dd19baa24142ea8dcb110e17dc6e88ce71bad374648285d51b96221c2fb8dd11baf2c8444e4dd58bee0e744584dd39066131c24d865294e7091c601463b8aca318c37341b7827e18ec31e804711620c3448281b704522422516c91b0dba0ac41d442298cba249421081e5054628b41144241852a06b410241b7920a17546e58887106a1fe409f863d0c7617dc4588a7311ee134c4708dd30cb61ecc09d82410a3a234c0db85f2935724fc4d541b792a206dc0728a20848322c46e58887120a17546e9865b027e18f431d8697008e09026e9c13f0c7a18ec2fb8a73164222746738dd199e2246a539c30d008e156c37981910a46110c539859717e9373e32e88ae934b159437242418d5e12ac2ea8697048226926e6c7b30dd5372e2fb813f0c7a22c46e4c30106ba0b840e484d909b61e2257cc4d915f1371e22a84570835306660c86ea9b8b0d4c4dc8c199832032c3d94c3d987a2bb22fbc13f1a890b2e16585f69b87150c2e584ab0d5d329e0fb8ca6811302241144dc1849e06ba6dfc15102a60b8a6dec559098617226ddc21711a936e610b88e29b6f07740d58da298e30a5c19645bb8b76064463843b980220ee26dacc6907020eb26d9c01301a936c618081d30451023640c83d5011936be45b858711752eee0f98c148ceb19d45dd4dad83a63372650c6d718660602122c0171941071e0e3824504f936ae26d80d49b53010c2144da7861a06441d84da588b62f0a6d1ccbb08b6195a65dccbb00cd36866a383889b330ae435e4d9797862ab422d8c689b230e041c18bc09b1f31a46b94bc5801a2f12660cd73158e33026c6c7a70dd50ef62a883bc9aeb0d446b9c32d065604bc6b946a183da1a8460a4d73848e019a600c45b090929be1a18a6e948f152c60042418796291c1204c2b84d630aa6b8c55102861b6a339c3d70ce617ca6b0c1bd146d0c6618c80fc9aa3101c01e4d4b88b633ca3becd511ac104fe09f85fb0efa352c33c86091ae2072c0ea82511236116c67988b09ae32274458839d008a0d746b0c1d912362f3a6a8c2770cf207443d3845b04a1352e3be8d4a9a4302142cb83c88efb04fc690899306ae19e432d877d0c6e35bc46188b10f92281c47b477d827e348433c8d5082cf15442a789fe827f241434b877d113a17ec1bb8ab11ae618dc09f8167116208d61808d70827f227448688350f7232a44438d610422190c61989c1174e11bc32d813f046a195432b871d08ba1d14356827f047935ce48286970efa2274558890d106a1fe43dc864110de10740f787ff158a184430a85df09a6238420080e701ca1f0438186ff054e1d9c3fd8b7d0d621adc23784ba9ae3075c1fc8608974317f433d8ba09adb032c1744c898bbe183a5d3c33b05760c6a2fdc5fb04811df66908ba7105a19ec09788b118d2136c26c8331049e))) (q (q (ReplayFast.packedGroup 6 0x2a2c5ad83668f0306dc71087810dca1ba436489dd125626942108993029a0f240438d1d18fa24bc1898d3a925f26f417b83151116072c1bb892f035d27760db8e210d8e1b2437286e904f613642698a930d162504240847d013e021420d89dd15160c2c1848b1c93bb0c441878b1c8f0306dc71085650ace1e044c987828f0306dc2b28e2f13ba1e9c66689fb0f0222b2717ca7f1571331e32e8a0698ab127c4574ab9937a1af23d0cab9118d06de26981b68f0f1ce40eb8233045e0abc10241b79c42331c3c381b705d71bd44bf424588ee180a0dbc2eb0f0e331c18281b7120e238c59d89f9118a28cc5b88856836f38841758cc70f0e0c1439c81b711ba13c434b87e1103a1e8444886db067a0cfc52b86d711be196c33787350c0a1c6443181d9144a07a412285df0032027438341b79c420bac6638787131638ec71082eb198e1e1c4c58e2f1c420bac6638787060a262c72180f90d2e06dc5b88e211176315c1fe8c550c29262e182898a975b2b54463498b9c82231a39cc1d1175906de10885470b0e262c39c81b69c87390c44a8e4597322102721ce431276367a721c2c10d7a207c426837701be13f430682f49c83233c465858715aa38145b888b49a03155c5294c11965e214a3c3ccc71c42340459c878715a7227c471888910ae0bec09b47879c422ce44de8787118e224443d8849067630e23c3ce2116721bd43c3889910e6210417d80df14b6223429086d1061e216c0f782f08f0f388459c8787110620fc70d8c110a42296c43b47879c422ce472089bd06ee2b4c42888010f0e1cba720c8791c7f37bc711cc17108d34066638e23120e23e44718889167634046bb89f9061e231460b805b10ae036c293804709b633ea711c2eb1c42388c4478e3b903e2252711c2eb1c42388c4678e2f903e23ca711c2eb1c42388c40f87a9104a21fc397c37706761cba711c79d1032232c43c8def0676388c2a68c330ff61cac38f8e2e998f331c4594d498a4a38ea663c88b1c420bac6638d490b5222b4451879710221f544528b9105821af42ef85e116a221740f78ac50c2a039c07283fd08021f0438189cd054e1d9c2a784bb0d6d38f645688a51086296c4504b5183ae0c245d642d9817e280c5a882d89a93222c6a488ad11461e5c408887506ee1cbe36d85510a9e07143978c3297bf34cc5ef4e3b86261b42663ccc7116538e669986029c6f07444a64e359a66362e6c580bd0cad38ce2938562998f388417588a3198e2732718c30b16e138663ca831c9c17331c3ae49d786262dc2175ce2113ae0bac70589891165382e175890713ae38847058d050dea148436883051c322222705c8b305d7275c71082eb1312341a2b1c30b0d990bae4eb8e211a0e158c47d88971c16225c16082ea9c171bd429086d1060a0c3c7054563842e233c4eb8d070ac622fc1ea8e211c622ce637a8525167138c646786f51c422144501897f1105158e37a8e210a421b44182830f0622158a683cd0711551cbe386871d0e5e1d14717c2c1152a1af418d80a3034e07cc5624e2d85f6210a6fec5150a4e298a672cce511f1275e6fe89d69c570aec17d8c3a9bfb134c6fe889f1c2624026ddcdbb119938a613b80669c4f02a40a580d49c4b0c4c366493992720b8a711c6db11a93886266803e94ef0ff425c8a769c2b1b2c08c852a93bb159448d87a70abf09e4373403f827e157c01f89dd0dde156c51789a50dca19e44c98b5b829a054c1e48541092a173a4eec55f027e00fc2698443925618d46be8633125618d42fd8443115a27266b78e150bba2722221c6791c0d10864ee89a50f4d00fe09f855f007e1084377855b145e1b9413d8a6d15160d9c345814d02a615042e7845d08861312536ca2f0ab6276c48e894108fa089404f442189a600fc2af813f14da18e421088f3117e1d4c4564421884238846934a6d807e157c09f8b5b175629b461187808ea7336437887530cb635bc5034e2199b21bc43a9865b19fa35bc2ea8e21140e26bc46c4e21964222325d5c04511312d6e220889694db29b40228a1312a6216a01fc55f027e38745d586390612134c67688cf11f623cc45f88dd12760f5425c84e70852367c51085b3016600fc5ad4ced9c3e33b25d5c13f0abe2eac4fd88ac9c3b1bbc2ad8a2f0dca1e9c23b847d044a1c52676ce1d19d9387e61e86ef0842387634b8e13112226bc4464e138baa286a706cc011b19349e34b88a1135e22925d5c13f0abe1e044fdccd90de20c141ae89b50f36246a3c0c8ab198a21722afc4cd0abd184e18287808abf157c30988830abe226409f89fb11f618d402c49fb8abe241c6c388988c27157c44c813f0c26240c5988d270c6a21ac4568b4314222144160837713f52cc6483865f119e287c47946138abe226409f82c106ee2cc469386330c6a134c43588dd0c2638345d588509a4f157c09f8b311a4e22b409f855f061231fc5088dd1802634ae0e4892c9a4f18fc70188ac9663157c09f88f30aae349c59884d3079e2372693c55f13af3744483455f89a6157c09f89d70c6a18cc0268d2b1c26385c6934e139c360164709888c9c3726f442c88729c2f1bd429281910622314c0428bf49a57011469588950b0e33a24ebc13f13ae18e470b4e19913e24042ea8b209c2f157c2698d05137a0bae5948217117a236c34b837707fa) (ReplayFast.packedGroup 6 0x229445983770b061aec5e585e10bbe1e5c3ea88110a02039437f8707152e153c2a887188a0314043068ac48bf714843ed425b915a34e450d405d807e01744698905110e23dc09f85fb0baa177447f890904b6207c48645fb80ba286c44e45c18602315a2c9c63718ad110e0eb87390419096e33c877d154a17ec304420d846608bc147820480bb00fc22185c10d763764308805d11e6233c106890709c21e5450f88fb0796196c7038ddc80bb110c01f8611060a17046ec81b70b0617542ee85a300ba238c480890b15de2cf431987391596096c64085a502ee05b41d38269146636c442b405d807e110c2e086110bba175402e8891111e22542c9889680bb06dc5778dd90b4617746fc875d09e2237c36b865b00ba29ec33389130caa116c05e8b448ebb262c0db85830b2627e445d86331c62390a2c9c1b715de168c2c1875d13f2164c40f8d5f0bf6196c333475d8c66207a308c5c11bb206dc2c1888310f621e443f8de31112151c4fc8e1f10ed17062e08a1b113117060db8583157227ec50d88911652223a221c8ad0b82175435d803f10ea18444558443154a2faa308c5d51146229445588a91166303440f86331141170650d888a8b6f24fc308453186122aea1edca3d127103761608bea807f001446987b9106a241444e803f01ba2c842ea85dd11fe1edc397890c807f001444e890511a600fc1ed85d50bba23fc48480dd0b46313433c805d14f614c46a543db800a375a06ec8b1000b00fc2c180051b321aec06e88911132175444b888b0dea27e444685210c660da459c86d110b6210417b8a0885b3156c37786790dc903762ca858301ba376416c890706760f6c02c86d901fa196c334890314f623ec69986350c050b666ec85dd07b6122416c833b00b218d459c8cf70db2196c71c8a7a8913175471788da87b71bd4290805906d30c3c54d41d5832214945fa40dd8b0603742ad86ef0dca22b42ea85dd03aa22941b4867902590da62ea8e2e83ab1bbc455867900b22aa467b40dd915a160c2ca85d50bba037402c88ab0c6a075416ccb3d11c5075616383b70cb6180c6998a7b11be04b64fc88c081bb175445182c706d21aec2ca852100b218e406e85c10b6e16f469c88b3058e0cec1db865b0c0618141f3877107c206c40ea81cb089a0b5c0338037016604b40ae40dd8c7214843688aa905ee22ac459833b05b2210a002c03f19d2001406e8dd91159037600288991a02241a002c6bb0b0617543ae8dd9000a1f4c4488793111e22540c0841e800b00146ce88e2800b17541638045140617842ef86bb0b0600146d884890c6a2cf440f8e04800b0b1c022892f0c6a001472188f8800b0b1c5d487bd0ffa215c4fc841f0a8a362451083db01ba0012501c583118e37846ca492f9202337c529475d9116229416380450bba17543ae8a031b6224bc31a8ced0b25280e1638045115618d450188ae8ebb1d744514e0593f222ea3aec75d116537664958c2314fd1d7645482c70a8e1d7269cc5d5115533a66748b21113133a601f8dd919d22c844484ce98b0638145908b2918460ae469c4b29913e06045948ce91c3f18cc4e64e05858e381445a8d531bc336c471f4b81801a00445c04dd99642222a6d8c527008e18e458585a502ea05b45514d27801a00440078778953f0c4c54f4b81801e1f12143c47d098d00fe0db8905007e0a1c5c0889d0baa23fc2ee87b7121a234c41a87b90e5d29b615881d51025276653689d899e7148c0c385cc997b0f9c033403f836e234c44e8905007e0b1c5c085d50bba23fc4848287189a1b4c33c836716fa011430183e703aa246c6794c4d91ee2ea44864b81836e375a5aacb1312a2249c5aa8b8092a319b40df895096fb243467688fe8633197c18c4a9784222df2371c6e3157d27ae1ad8c4c87cb13341f247c98de61f244f5891c8b7f2b2454b45ab880216aa2ddc5bf0b7528b63a78a2c996f004465e4c5f849e317a64bc159192d321e5b88cb68dc71b8c6434c5980ca3162001c2c7000532ce0088dd89877165c6f049f1870227c25d8c01719652d6e15d8c3a969b0f945a64b09856236c23dbc6f30f6d27263798bb08f470f043d1474f84f62c222c4c5890e9d204e186881286cf19e43024287836e22c2050c0a1050d06de0db83671c422d6c26989c896b7308c377855b1c3a28bc3728a8b0f6605340a986c70a82173c290845d098927260db8367184622b40db8367184627247108ced1c3e2d6a497c92f1a4e2bf4717c9f9117933b633c86031c6a18124e4ce21139238cc0db836718462e664528ced108527260db83671846388471789c9140719e430183cb1846228c4528b991406210a4e4c9c91af938be0db836718462d6e45589bd0d7a17544564aa58cf21df430249c986262a921b3c1b71c420d9c37886ef16b627244df8b1d86260c2c6be49c9836e0d9c37888ad16b638bc1858b1d16e22c7471081b706ce1bc43778e2f1c82075c4e44e4189b2253258ece21036e2d6c58e8e2f86ce06dc37888ad06ce06dc3788c11937a2faa5adc4d3036e0d9c3778b5b036e0d9c37888a5036e0d9c37786f1058233b4608885099db037c51088a8973321fc5cc883e96b722547228890963b0c2c5528cec93bb0764302492f91ba349c46d4781915222bc66388a086cf06dc3c0855b1c3a28bc372827b14da)) (q (ReplayFast.packedGroup 6 0x23c445d8bdb11e91d4e375848518c51c5e3c088aa8dc7379445643e38c061bac1f18c628aaf159c48d8993159900a62698028880309dc0f143b384f2078a1b8c27b06e10666288817b8c721b1a0b1cdd50c7501764c589708053058c0bd88db11b22374014805d1b721bc46118cd9069a02643a988df0aca246c45b82751452218c1878c8515520ec41c1877e82f7058c014805d02f624ac47184f1076625cc43184191aea2a8c1b9884905fa06620bdc163005224ac278805d10f624ac471817b0767295c46f417b8832363c0bd837310c60be40cc417b8832363c49683830702347464e416382f600a4182805d068e0b8c059816313f60ecc59e855709c90ece0b1802902f627ec59e8ce5060a01741a382e30166289c014817b13f6058c59e830512022cec5318cd312ae37fa0cac6e3013105ee0b1840102f632fc6728b3d143e0eca0bdc40102c600a402e86f119b20d3404c89db123609d40bd88f311e2250c69789af061e28b445d83b107062aa40ca417b80520174200817b1032233a0bdc02900ba1bc404c8cd9123609d420086f10132150c2c3817b0622367c188830f0b0e1c5c07d883c82f71bc404c8543069a0ec40bd87178b0e16ba200c1630052308c6728b3d0766151c200888311f60ae427044018b0e151c10b87ad0fda121c44043b382c62cf46728029120e222448087bd167620e43fe869713f223145198857062210044388639167a2c8436641638052058c182805d068e0b8c57181d112e624ac38b83b30f62233a1d9c029125601740b18ae303a20764182834705c61c5c58d8135076602cc51384d90f090ece48387bd167620e448587bf0b5613ec1d9893f12491c5e0598347083235cc1c183811a3a209c1dc8a27170107a6188852a82c7058c014892b00ba1c5c0f4881981ea1ec646889cb12491c5e598890283d300a4495816303d221fc164cccf11e907a62f48587132a256c0f485470e2e357427282c9083d07a64448ccf1215058e02e802902c6233c3ce881901ea21e443089cb0d2e0be415c82ed06fe0df417881e91b2618520b1c029125617a40b187b10fe223cc44185571276121e15c841e82c700a402e841918d235cc02e802907020e0c1b98a5102c621fc3d487e9104a219c1dc82b905f2121c52e441993722aea0b1c4190b0e151c60689cd0c6626542728a21143e21dc06080bf0ce2058a577c12f1059294602e8029125a10645288aee925b093c0e589b9125a34f2577c02900ba2aec6348d7307060e0468e83b8957719ec22d8d1d14f5294631a881e937319ec6d2492d905a31a45e64419805224ac59d89f9118a28cc42b83db86222dc2014c0291149066646e81ef0d2e2944176402980520f6c496841900ba06641a989b90026159c48d81cd020126e61ed8419033201741a980291156004c53f89b90cb62a4c08081b10be9106601483db083224b665f8ce5167a217e50f88b28833136c02e819906a600a41ed841910be04bc08081dd04f214dc4dc485f96360cc4032806118560c8a20cc05d06a60c2466682e303a6246c42f8b1b137211dc713847d00ba04cc26c8d170a7a1dc420c402987b601740cc80290026093c55d86fb15de06bc496820305360a74344492d967a0c24172892d01662ca44ce4b3d9b76233a594cce5144e2c866fe890095df01740cc83db00522aec12781c9039a36dc65d865b15ce11dc4a58aef0a8204cc00d8aad15970cd4563c6d911652aee127801306a62f8c6708331025e1ecc0808d671b6d00a602e81990052136426d8bfe80530d4c563802905c20c2c55d4ac79596077413c8d67158d2b2e1a9830903a60b8c48d8dc51577389c4cb84d91a2e3682501c06314052ae6302860709020c8c501c0610d1925b60e88dc090bf0d44033812f16350f6e501805d0332217c1ed88a8907b33dc294ca2910790f6e1ed85870a510f6e37d830b0d9e25b469288a90a8e0f6a501c19900ba280c6aa4aa38616282254dc63516a128261a88bb305c6076406580668d9f18cc3674a0383a2093c69e867d0cf632ea42fc42106a626ac50186dd0ace34a442f4a0386a626e44c986830d0a04bc65d89970ed209241c48177010a0f224d5c6791a52269630480570c0906660cc88a4931714e41974199833222b215ec2bd08cd06665c8819892a31dac12946a1862a1b220ccc6a1115220443cb88750b0e28844fc84f907ee066442e81e905720be407381ef01ca0bb41be87c08333228431980db01be210c18980470a4e2a8c0dc844d03320f9c04284c692730ffc644492f825e0cca489c1a904091ede4d28c628d431edc45544018b0e13e41ff840112a22edc5aa8b8314421a840f48719122a038c38347b7914a22b4454858709f20ffc20088110f2e26ac510463b8c761b923cac1330efb0db467c47718a4e1d7631c8e248ccf259c573461188be093c03e44898a4218cc368427f836e165c2ca89fb060a1bd42c18cb704fe237447d89070cd228cc36c8851066a06441d88291075509fe13f89fb091214066dc88da891314042448a1a8a031bd42908369143617542f088290f5a21a434b81ef0a0218540738d928c1b096c37a81b70b06220c43d860d13f221dc290863306d22ce470d460d9106096c44082171112308c69b425b911621d412d86110c1a22b2308c6ef0841183650d81b71146) (ReplayFast.packedGroup 6 0x2bd42a184710712021c14b8d6b0db20cd46018903002e344c20d8863039e04bc03384c307ce11122dcc5b91a1e196c416812f156a218a2dcc4190b711716014863b0032045c29088b30b8a2bd42a184710f760e22238c59702d611c22e2c7bb083200a408b863b116616e61c480850b2e04cc35685b90cb619f46618ab5180d16e66b38cc30b7114a629080470626376c1c480870b89045e08b8529024700a400c812315b514a608b852915b517162908639008e35241898bf10b8e2fd2294c02900321bbc0b18aa90dc504d6294819282471484377855b0dd20d5c63184c30bcd045e01480190c6618ec08b812309b62262091c117024600a431d80190c6604d410185c5012e136c45f4135826a00a208bc1170f77136c041808709b201fc0fb81cb1a191dae5fd8978822f006401481230c7618cc09a85c5012e34743b581cb14061a24303843f07ce045c033476b950a3472344ca0306e1171631985210b2e04cc26d80f302f21b1c2e285c71a42346c1f38dc7088904d63ca80970b2a233a091c0290c76006431985211016048c46e8689113204d43b587bb06652266481824906560ccc44c812f06e21812344c087049a1a2414e88fd136e240a47ec8fd1559240e5ac83e100fd1a26126868891fb226468648dd91ba0f3231dc55b0c75237610186330a421bbc09180970b2a136c45f88cf88ba276c2ae8883198522fe46788dd11fa0f841f38601117e020247ecd430c0d23766a18604919f233c303860314060ca2467c3e107ce020444c8605117f045c34648998fa224bc19441238b2e1e54091480b8c6600a429080470626202c04184db01ee33ea405cc99040a072c21f827304651eee1248d3e8f3f1e7c47e47858b2a165c156477b940a0572192c351064a1d3c23b85408eeb0cb4195812f026a30ac080432384f20c8a2dcc13309b6346c69086110ca914a62ca8597012d0e4646a8901118a22245f98856855b2a4431e8d2717022fcc405426982a20caa0eac151066506de00b8b5882a3136c12480d789b201fa00cc0290032001412d860d01ae09fc4fd812d912e226410b889e81af00a4002825b0c1a0c1437a81b70b2e16542c18151009620bc3c280d71ade15ec0968a330a52367a06bc0d703aa09a41488d0f0762063c416426987560ea40c78293051a20b432a41d587161ab413483a881af32041ac845b0cf6094200cc029003216542cb83910dea035c2dc85590ab6157466181d5196e003404d89d102a21eec51341d5855a36d206bc029003216542cb83910dea160c04c80d7196e0e044dc850103aa28cc51641d58dea2ce418881910a4a2fd431f8227075d035e01483910dea00642cb858301ae07544f8815119fa1dd46cf41d58b2e1654622800d0ef5054659c8311032214945fa86350099047e18881d481af00a41c886f5083231a406b8ae3060a25cc4f881d919220b8c03381510761035e01483910dea10646348019131a013408f853b083231a42ca84db14f6035c29e882d031e057208fc6f50622047a441c247105a195a435c525145618fc36347b78dde058a096c12d12050e461c88d228c771bbc3db86e8872300a400c859709b2136c29e853b0f86252c00d836c803300a431d801910d6064c59e89b9072229fc65f888311f627cc45f48838a0228b410b8a5b117921ae37a8b390a4a28ac31f48518fe6180c23b8066803300a431d86f5131a01341c884db1c2e00647078a2711ba233c4358883117e214417c8a5d817e037c07fc04101fd289e67e877585722cbc46f88c114b6214a00cc4d918fe1de400c8a5b0ee90e460148193144e0e444dc8543198621146b3865b0dad211621d8cc2872300a40c98a27137218ec37a84db09b22ffc422837307060e0465b845d0a82252c19286910936173c0c883911c4e28b41718501182e21dc44089af1105140628088dc908b136c26c8bff00522cf44dc8d8f1b2e2ab423e8335068e340c2928a2d108a294615c8c38945b214410b884e944f00a431d89d113b6117420c86f5131a013470b8d8f07060e0464e8d270136296c54849db89b2136c5e38aef0a81274620c855d198620b41238d6712e214e467547bb83b20c8a31dc029032618ec68389b88c77348c014863b0aba330c4168cf08c77136c26c863b025e14fc4168bc68c7700a420c84d907da18ec2a0845d098a1eec1c48d0f10c620b40a985cb0a4a38f23ddc36d1aea1dac19986510f751fce30382790c0518ee0148193026618ec4dc87f315d229fc68a86d7066a150c26d8d1b1a42115c031807d066206ac08086bd05722112238c13308e2346a3f9c63b010a020c356802903261e543f984d90266136c6848d470c22317c19849cb82d602146848a790b9526e668289068c7738f404280290a4a061c31d895b009a26e46ed81730616046c64b84db01b126e601485250247061c09981790ed6330c09184718b9611c4690495b86261d5a31dc08501061ab420c84c50b961574661882d177d064e377855b145e18ec04c835718c611f44a085cf0b92346c292819292af274444149438f5a1fb44148722927f120c346492d840a08c2492c4830c050656378819490c731c4198479190862174455879110e9212636d86d90bee199466f44c7889a112c23c84c6907b2ccc44548198c721ec618989be8f0b18d418484428f03))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c20eac087094209a422a849d0c5e31a45fe862482c7136426d80050c4e04b46f8843f02c6181c1f38c68832f006404c84db000a136424483ef032e1a1c2dc862d0b8a10e430d86ab0526361414c81d5065614fc1a38c69069210d40f1830f046116e600c80990912065c34384d909b6132420a85b8832f001426c84db09120fbc00c80990c4e096c2e2843907b60fdc355829906560cd40cb80fd0a5f2cec49144898032026426d80050f2a129406bc4d9000a345c01e87f701ae12220cbc8f51376237a06bcd4d0c4e10f204cc6f1013100662698019000a021c04281970c5a025424d86a3081a035c26d84d90102251c62583cb07b222ac57988ae87b3373c45541978032035c00281970a86017429785c680bb0f6402e8666832f13640cb80d7000a00640a8863a8c930cd4424463b960632fc664427f973e23020cbc0050032054406b83f1032e323c24e827f0ea5184643f8877174a331a2ddc2b9110109fe5498b9b0e2d065e26d80190102035c0028947032e0d4c3ba41978032021426d8005010203dc2dd8947009a035c308861709421504097874b032e18ec13f86e88c770d541938c128c23006404284db000a020407b85bb128e0134312843f18c60d5c22a819701b212a423e86e50c1b1afc08d8b988b77001400c80d702a2106430e415189b61a8c26c89790101006600c84db01ae00140a886670b7618b42f385c508120fbc004c4390a6e002435545e789b61e5410a8011001e00f424445bb81ae00640a886670a8616ec2e3ccbf0dae2c0a2ddc4db01ae00143ca82150a53004421e41518032136c37d80050a5216ec31686c90b8a10241f784390d5636140ea8151025e0cac16d83288b8b188c30e829d0d5516ee60284c90032035c294868709b613642dcc00507de0fc423886ab03aa05446c2812f0a7e0cac2428e288a53136c06b80050f2a136421e862d091200f4252c9790d4a003a244cca500f510f620a807b0d4a2e0469383b9104e30b431e427f8d7e046c13f40198a5e00621d9c69511a1006600c80d7000a136c21e83b30c5a13641f784390d5605446c2832b06aa2f8c0f144398c3e07f40d684390c410ece002843d09b6006406b84c909b210541f883ef08e21aac0ea81511b0a14fc3a98be3076511c6312807b035a10e213fc79111450066297801880bb1594631891b0ace1ecc123805c8033001413f862f09b610f426c83ef03f2187c355829300322e62232c6cd086e08c221eccc10cfe116c375843d0a8109fe13f800488331a4438b43c991b62bf427c427f89b6136402b41178c461aa430e40578c5e10544a3805681af134c0028627022e1bec26d86c901ae0214043812d04fe10341e68d1d012a251c0d486a315720c5213fc0050c4e058a06bc0050c4e045c37d86c909b609fc1e680d7062a13641f18d7507920f9c49243e38c4e2ae40e883ee879335d41f3867b13de300206bc1170df6001426d827f0c4e14c41e4896715c2035c49f86050c06072c1f083ee81af136c3ca8aad01ae025a1e4c0050c4e0f2412281330f76025a1e4c4db0f2a136404b876b00fd09fe002862709b2096e20a825b1299045e0028627022e0214043812d02c61034633849b04fe312c1f38d1d18c610fa13fc1f91a3909a6250849d0c39058e26d84d91be23902096c61f094a188a08bc0050c4e045c13f812d1356058a096c6270a5e091409789930c0604b4375416382c619e41b382690dc21f444c5865684ff155c134824502661eec69a42698cf22f3c301812d87ce318a08bc0050c4e045c2978269135604b2134c4db048a04bc4c986050c060f8c668825b9be2188a122c541079211cc122412d8cf20d9c5ef8602822f00143138bb109b6136402bc4150076188a00cc6390626203a002c4d30052006402b800504b6183437a830513f6122413f812c80af00a408b86f5003214841b4805715c60d1c18289f1192212241d882e318560644091ce270661015e01481170dea2b6400c852100ae0e0c1c08123196e16542608d570d95048e1c0838306e61bd4290836909120bdc091859510062f1404d82b91269048e1c083831aae2e5c26089d10022003c0068d4080af048c01482690b2e045c37a80190a420da40ca8595196e106434386c70d96015c188804915f216ec22384c318d236d4191c28d065509a608b80290032148437a8dbd18d20da40ca84db0246106465f89570d960c4419180f30a862a842e484c104d232da20dca2d10ad106608b80290dea00642908369032a048c3ca84190b2a32dc126841b0d960c440248d8f09b2130c24089ac883726dc6cb892117fd10660148019022e148437a8dbd1b1d0c8e59e83230e0228b2191c465120d04d637a81a0824700a408b86f5170e006208bc029022e048c56d86ef0ab60d4c37441238032045c091841b00521edc20c813508e20d44347806114e60c8a238c55908b6346c00d8389052e196220cc419026a19f46618cbb049a194468d8388826b343c6b38da30712330c26d86111a35048e0918117026a1dd41a98ada826b045c00c8135083511162ee8648883718cc26d80290c7635540e88ab8826b10646ba4123822e00a400c85211335045e00c8029022e106c091852915b61bbc2ad86e9026a0d540f18d131a2d048e091841b822e00a400c85210c6618ec2e288b30b72) (ReplayFast.packedGroup 6 0xdb40d686ab12d509f600782490666054414f862d04e7105457f40f389a6136c26c81930012001468b819712aa0fbc03e862f0c4e18b41c480f2849b254419942438d4a093432c89b708be00f210ec597188a003400c41dd85260a3c30f41cf852a0a6430f4193801200141fa8087010a347429e8c088013001400481cf043a02140c981dd002e134c18e86f5131e0c9c313862d056a1a1c026838d06e6047c139836b04862b8c0d581cd1975090e3438cbf0722090c34a879e848731a42d486d71a2a1abc358820f028e12ac23482a304be27a40c78067048609f40d885b9159209fc2a942738ab2330c29b8c6904e50e36422836b18d210ea193c6f5002e001409686c90d8e06a40d685211c820fc43438327071a0e3c13e833119860f8a193c12d035209a46858cc308690c760ee8017000a00240e7821d010e02140c9831d0c5e189c15a868707b20c9c1b5835107121dd21b5c455097d0c9e0028009039e021404381dd07b2064c10e831d0c4e1a1c00b82b50c5e0e241b5843b080206bc1938541093a1284312443b86560cb412183e3825e14fc25f806686d70dac21f43d999860e2421d431d83ba005c00980050012073c10e8087010a064c09681a9071210fc1b583e30d12181210ec5bb1a39073e0048005063a14d400b84d3039e1bd44c785810c4e18b420a8471001e08744f8840107b111c600b801301060e0c35584708b03171436385210829073e2698535002e0c7400281cf0c5a10542c083d9043a020c09986ab1b020cc21ecc1a903560f643124581800a073c00481930c4e16020e7c535063a00140e785c7043a020c09986ab066206b430f45c7835206ac30f83d987b20caa0e7c0050012134c29a8017063a171420a8193039e160619a860c839f002429080170026064c00283e30d12181430181cf065210ac66181530b9509fe51b827e8a6b0c742f343258d2a230218ec00503ba004c00b85350c5a134c20a831d001e1a9403d431d800a00240ee853509a618b4313862f03260c741278017002604cc198833518be185c2e381af064a0d3c6db4535800a00240c981dd063a093c0a8838302660cc419a85810a6a18364598aab1155171e0b5817306e6001402b804d0b8e14944e58df30235171e1c886d90cd216e646d8881182e213a29ac005063a05440b584d3002e004c12d8c3b0a422f0c30286030a6a06a42e5842b0c451606127831d02a204cc198816b09a6005c4a5861d0c3e317c29a84150352181c290849f8856172a18ec795094907760048193062e001424f862f0c4e18b426c84db0fee1efc11587410f8a1db43b187790d2219a41ea8a750aa2153c5b586d90ffe0d12079c4d909b601f468b84d3009a1f0c6c7811f00ca0ab40ee8ae281af018c56f400981ae001407980170b0200242dd831d0c4e18b415a86870912171c57181cd035206ac1988cbb0a7e14dc2dc431d800a16ec2698087010a04b40fc81a915c618342e3840d012a126c62583cb033a0c722e3c5c7160617dc6fd85d71b321842306c4d31c82181c1ed83cb063b2fa46c4831d1c32161c5d645bb88ba1a8c4a5458181e6002404c8537087900260048cef01ad14a61ea8af2887b159448d8c6304e7090c19840f39a3a035e079800504e6189c316800901ae005c009843d07b22c0c269841500f6189409981ad0c920cc221ec00504e618b4313862f01ae005c00980f30012093c269843d02660cc462f8617035e09dc0f183251b4509ce00480d7002e03cc0028151070604cc37d84d30d8e09cc1ec85c50c3e105421681a9035a181c198836b997e2b2a139c00502a204cc1c1808306e6093c198827306d634243a7865686d71bec00286c905ee1b1c26980171066116c1a8852906d6160420a852717311606311894703ca312c17686bb0b760ae443c8a6b111114a636486c7002e004c12d83cd062a251c0fc81cb086e08b206bc0050a5203cc26c84db09a601f406b449f800a065e26c84db0031054608b8079128a187a079c009000a136c079801709a605441ec81970c5e18b4026841500f618941c1813302e605ac0d6833106ae0d4c63180d90aca15043068940832f002400280f302a20f6430f8079070604cc0cb43d9853e1aaa0cbc005001203cc0a881ad0662318c2b282450a82114445583d9115e175c34a864682f31a5424f4151988e24cc12786eb066204bc3d940f389b6136468b83ef00fa308c1c4405d81e6066c0bc4019807600f4311400989a6001400c819509b60544004819700ba34742c0812d0c5a122429b832c8b03005c4ef8195087e07e4634847b091207562068c4a832f021c4b38627025a065c49f86050c0606a423f82530b01065e3518979165610443fb400982a2001400c819512ce136c0cb893f03aa186c00b80090c5a1054244847106560a6435540098012001230dc1970bcf0014294c4db09b20fba0eac6270c0a180c2e283bf08fe00f4634894e832f05440028019032a136c3ca81970cce179c10a862d0a51065e31385e70cf6363a0b1c6f1131d054600c800509b602640cb815109b20fbc0b181d50a8204bc30d862d081a04b44a38df1087e2b8c19a8cbf0c762124480887112a6222231dc90b0bee1b5a30dc0990d0e0fc4244843f0656090c03385b9890a126c24b8624891319245814435825a10fc63484850936)) (q (ReplayFast.packedGroup 6 0x270c1518251197e1ad2057c2e9020e019c081830d008e18c465a83a5015e031c3c4840907be1122083c1030c62074a081c2e901d21474293830d008e0e841028637022a1b8403380c7021e2c240818e01020d045618689d306ba0c340878115055e0e9c14f8297189204e208ac0c702061e2409f830d022a021435681390f66116432941399212241411488fe822b031c081810f00ca0d741868139022a088c1d380b306ba0e2c07a8b1b16ea3062102c3a105d203a428e8047040a0ac403380af018e040c3c483a507be0f1c224420587420c344e9881303920c34023823107420d74074810f00f208121d2c35d08f611f437543a1808e0c343be80e90a4e3512183c3df002210143c842e980720c34065818b044105be1868047097e08c2074c039061a011c08e89d5019e03a4174830702de00a409f84c6860f0ba40748039086a0614023830d023a033c318830703f6004440b416f82de131a174c039008e0c3408e80c7086a06140748479078e00f20b7c63911d903a60b7803919160e941748047061a00e408e80cf01d227541d08029027e0f141588067097a113c1f38d44878b0e9401c804713aa0c3408e80cf005204fc1188813035234721d2c0e9008e18c4206844d097a019c0e9c1d30562204a1d0c087007210d40c2830d008e23b431c8aa907420e94670892c82df011c1e28b0b0c6205ba371c8ef11d2111e10b88e6878b00e421a8185008e0c3408e80c713aa169423c8d51008e0c3401c8435030a11e44ea85a5078a111a23cc1c9194e003a223c047061a00e408e80c7019e00ec4af84470c7204fc3a844478f0e205a1e2c4d50b490ba61748039008e0c3408e80c7019e03a408183c70f110ba6023830d0072047406380cf01d2040c3c4835d13aa0ba46d6806685d30f7c22384bd050e11ec37541b3890615e2074c30d0196062c568403981d200e40b7c639027e23b2084c8c90ed61392081c1c906ba337201cc0e900720c340238103010a03b40c28787184a042400b881a821300e41868103030a2b4406580b3184a03b407480470f0e02145f8816f02e6029c084820d0896074c16f83c500ce130c23d847d065a362c3758a7f167a139450d8180820703a401c830d008e040c3be899b0ee9040e0748039061a011c06780c70196040c0d980a70212112c20380f68367005c0e48739139e003c07b840b102d042605383df1902019c158875281d300e418680470c6207ec07481b3081a1b8c22680c7093626a407b40e98c620c340238cb5007203a40b9818500fa2b4420480cb089a112c23c810799021d340334039861a011c29387790c6232d43dd8047061a1de431881fb020e042429185270366103401c8c810f8a1e7c17447c59902274c3e1c6f7076100e63bc8631008e00e43ca41fb83f60abc11847bb81d201f43d3c4d911d91e7e10c86228f2b10343c8c4bd089100e63bc8631061a011c65a80388ef3011c18681070efa149c3bc82e906ba35123bec6370f0d1de61868527020e075c3bac9d31a8902be18689d280730f7c05780388ed720dc4774753925a01e60438083055e08c403c83a68dc70c340238ad1089a112c0c584790dc3320465780668d5303a434cc185044119be31486028ccf0c14068464986ba1bc437342838dde1b9c372825d8ade1e9a0cfc19f0506097460e461b8c4e04b46354475905a18240ec81d104a211d4033459d8f663832281c59d0a061712244c48911a5128e42182c1094518462608a668c1b18ac39a45e78e72065a2e3c2a70e4112362468a8d0d5d16ee3378bd48b3f07444d245818c5e28c229ec8a310be22a2080cd5b020114de21786ae8a6b18b400c44a3926e22920b3c21102ce2a5a1bac2c1156224e425186ff03e60dd407282f48a671a645dd44bf9226204a183c62b060d129e38c89ff0e0e128c07281c284731bfc38389ff0e5a08e419b831f824e0c7a135c1d1032d094e1358252894b13ec0b085b289471c8437f80e5092112760fc812c8913230c1ea88fe88e3232c48c88f088d720cc65541178c4e045a234c6791a220d9a1b7c3a9075e31a4640827b02a60dba21fc4cd114501be374806f0dc910f63c088ca887718dc63c44398c521fca21ac30d15b90fd644280fd11110e861cd83a117e90fbe30285530362051416b43ed8e421fea1f1c99300ce1bac13b8604860f0c1c62b406f952601ba1eccd7f11290e460c28a68869f353c1a7826b06610e3650388a086d70f1430e43278a36266a18ec6690e1105ee28d817a853318cc4b04295882a045a147c94d16b2076c03283ec84fb09a41e28116849b324c3f54243911e223444b85291135087632d8603197d07a63528658835b0c2c03a40f383d21b22004c009035a04cc0bb877d001206b40bb81330b3e020c0798005049a020c04286ab002e11c44b48438835b03cc0048005035a136426d84d3043a25542dd85a4843b14f426984db09b200142ca86f5043a09f44c786270c5a345c01b811f055a2b8c1a38c2b066108762ca8151022e12942ca8243043906b60798009000a06b40ca8099070214cc69a8c65087a128c2358192835b0024002828f0c4e18b426c84db09a614f41f7827d07ea16540d6848906610a3e0048005032634d40a881cf19fd064e25184a70c3903ce0c98009000a1364269853d01e609f404181770666) (ReplayFast.packedGroup 6 0x17542ed81f48e6715dc0ae46e18caa128432b46a989aa134c32a865908ee11822dac4d70b691a661c9830507360c445ec832c819f147c18580cf023919ae28f83110d990976188897683431bbc0d0422b8c5e18d435f866b15da0974115466b8a2e00146b788b911d226bc473446391ce118c45c466588c6239a1c4c331065605c41c4463d95261b9a2bcc87f0e02213207ac009114e00242bb80a90a8603d4187834d157e1bc4241898f0af205541d882a311d221f4472869717de22e455486218e02212a2f5cc690659163600288e88ad70ae461b43ed8b1a0fb2235c24f06610fe626884cf00fa0fa421d427983fa2c0430f40c78d2a214a01dc03b018e034413c867b00ca018c67089f50ad509e6063856906020b841fc82790d1d031e317803b0ad20344180865b06b620b406384db1a56065a063c62f12fe0cd437a80c708d6239a063cb0f0db2248a01dc56901a200e401d8335018e18bc3d88b390a6e1dac36d88ee8a6f18bc1d240c780760cd42b4890d0cb61b6201dc3011b96031c01d8c7700f900ee1e38dcb018e14dc30e86250c5e07e43d3803a8a6f372c06885690cb61a4418082e1018e02cc01c81c900fa13642f588ed16721dac27285368bd718bc4764297987e0a5c2e1c383006d16f6031806106b6032c5b2868e8b6f187c09686aa8b6b135403e456984463724476456189b6155626c807c844718bc29a40d186021344111835d01a20b8229ac6f112fd14a63798189167e0eaa111c08109021344530807f03f207240d786870c9e302c5eb40d1839201fe267807d80fa01fa040c30101a23204111407f810201fc01b450b8322148c21a44f38de624741d544938db62432245c01700ca120412843578c5e01620f0c1e1132615c41ab86e887bf0c1437a86d085bb18cc3ef83e905322de422785c305ba13d21dcc6790dca180c156c47f0f0509be00288a6849b1bbc115833514a108ae374857113c1048e1718c2b024502a611583530dd202a41268561001102a61a986e70dd2120c0bf801304de2784033876901523162137c06102b215aa126c3530dce1ba4241817f0bd609bc4988067020205640d5856a84571bc445386f1099a0f7a102cb0b098d05fe1a986e70dd2258c4c98685029e356c0e88b1a81372cb41e38622812f264c2fe8d6c807b2acc4664037801a2f02016c67917c1004600881e08033132460040118f5e0812006c097003200b41dc86f50d8e124c64e8019005a0ee437a800f001a004401e8b250b6a31d41878311178a2a4401b8d2714b6026c08b8917055900de008800f001a2a0c319809b0eda07bc60a4019805a0ee40078011001a00f428b85250a4200643628037022e18bc12682ac80330044007800d003200de01683b90a2e122a016c02d1a4e003c00680110a6a026c34b800d001e00440168d270a6a026c2498c9d1272161c016800f001a00443a0822b0b5613ec2db8d270b52124c64e800f0022003401e80370baa18f431984c70a4e28cc548402d892632740168c0d013500b6007800d002200b43b1862f003100b62498c9d0b0e003c008800d005a00f408b85b5001e0034008876d09721d04115826116de1abc0a085ad19661552016c00f001a004401e81170eda12e42498c9d0e8208ac01683d50b0e02ec5898b7302fe288225fc5fb0c6612fc363448b800a122a25fc6c10b7a113225ec50b081e141a251c15b0afd11ee2b48aae88f3103c1e1881688d70c2431786cd153a143428488b908c6017c453446391921dac53a4459881e2914398849b0b8910165958c430c450f0623f82e71ab613cc2bc43698dea14841b4426d8e9e056c304847f078209b403343df8012229a1e2c36b04d22fe21d2c4d909b600640fc8b2c8743005c59643978946222a00dc331065605c400d439586ee222a179cb0d1ab20bca1aac8e711de1994475430793ce235a174c8c507aa240216fc8e7119223ac29488b8845f2b14445422988fe019a111cd8300cd08663358c0e840b1ba4340816482ff12e40a085b302c2023c0bf8733124e19b415286b883c31b9c372835502c905de2f286bc822b18bc3644103912221cc55b884081d309a423140af94da32f203bc047061a07ec057851d0a4601da057c44d1bb6102464f407780720454023830d03f6074c03b8173030a04640b8817702062aa407480af02b21024235854111d9074e118822f0562078208aca6d02062aa46c88114815f01dc057803a822b011c08a830d03f60e2c0c2817302ee05c408c80b300fa0314033810707ce19bc42884830a820422081c047061a07ec01c8395072e08c440980771bb605cc29385230a3a046437b810303c2041c0578df1022b10241f08448820f019c4c9892882070184074c0ab01b102be18680c50d5100e6023810305d2041c0338631061a07ec01c80c70d5200343ca83cb01d2148c29380af0a3a336a01cc0af05d2041c0338103061a011c3188cb503f604545308795007210240e941158c620f9c1ef808103a500e605782e9020e019c081830d008e18c465a81fb007229843ca81d3060e045434c41d380fa00ec3df8621046232cc348813985461ac208ac0e9021e0ba40838067008e040c318844908fa12ac28e852314c211ac057830d0a4e18743118691022a0b7c10c87c2822b02bc0838103061a011c3188cb51026))) (q (q (ReplayFast.packedGroup 6 0x11f4269835f131e26d4200827904aa06bc0f280f1006e0894022810281e302140c9871480f71334002800900f6189c078899307c61bac302826b151503c6266800500f6189c02e800901e2077400b816d032604b42a081e51be2134c0a5814d072a0b9c15b82f282db134c266807b000a077400b825b0c4e03c4004816d048a04a401b827903a235f20b6c05d099a001403d81dd002e096c313827104fa16942d1816d025231940ae861b114602cc6f88b9484fb005c26680050c4e053436f85410c0a168c0d48c650c3509c6266800500f603c431384210d41096e002862709a61bbc162825a83bb189c0cb40f1899a001431381970c4e005c65881cb093a07e44a3843b181610c435581dd045901ee266800500ba002403d806f0dde03c454986eb029a150426984d90b4601f463288451af903c6266800900f601bc377805d1afa1334002862f0012134c1b58197093a07e43558c0a80f7133407880d500f6066e0e7855481e3018c5498d8c80f7155426680d5009200142698c6d00ce01ec37486eb05c60b9c240847d0d821b0c0d4844f074101ee26680d5000a01740048c6d00ce134c078801704e218b40cd82831c3a196c2c185950b2e105401b807b1b0a22ac0d888030be9066e2668005002e0024636806704e20ad431684d30092066c1b5839518fa09f424286df1c2a0bdc16d81af03ca0bca13ec4c915f6021404f4271899a001400484d304e212043a888a904fa02140c9809e84fb17141fb89bb04f90dae04185a3013d09c626680050012134c00b827108fa1b7c363827d06d6133402482e511510dae1628e1d044a165414a42e58b52285c4dd427d971209f2138c4cd000a002426980490ea212141ca82710d9a0bdc1cb427d94362242138c52b08661e542e2405d899a0014004827d0dd6336417280e900c6115c54580d500fa073c239876300b9073e184890e80bb133400282e501d2115422b807d04fa1d440048cd909a614fc29d806308a20e1402e8037039e07f4138869118aa22aa172c27d0ea233642668005001218bc6be827d0dca1b0426680050c4e18b4375875119b236341b2845708aa035403e82e509a606a420a84190c4909f6266800508ee03a431786270d1609ec37486ef0d821e6c37884cd001235f2074c27d06d603a213ec4a10d5637a4041827c86db1334004432986260452164c50d11ad0a8643a82b917d5092614d820283c3035c07784cb09a6292418889bf03c223a4313824883c3134c0778a4901ae132c26a85b503c208fc124c5a908c50786077860b062226fc2698a4901ae132c28a84d70b6a013431f8cfb01da0a841248203006e078447788b9151223aa0f0c24f03c10a862d487ea81af03bc28a84cb09a6135c26a85b50542182c06b8b6914920c4437a89bf19ca21fc11f804d008a0b2467d889501da09241278037040607860d785fd0dc1035e077851509a6035c0f08a2b0dde23920f0c0d709960a8430580ef0a2a134c47286ef10d60ca40f08c1086531b1c016863e81af0a8443a85b509aa132c1cc860b0572016442e888b03de0be459782ed115e0dcc1b68aad029a035c1948371168a2b6a1ccc23f14f90a8640980ef0996134c5b48a4906221bd43b588f9137e23cc3138c2111e103be26980ef11ca134c26588c909a6132c43e881301de212c45c87010a861dac37889990dd21b94475891d0d2a1a0c150423f8c6a32c20f1c88f0fee2102077c8130a1a1bd4365830f1312135c07787c90c7e078c11f8599106508fe1f985b5006e07f40d78ccb047e14140b28c5307322d9a0f1c1e30802157a077c50d10261bd41f986cb061e2624077862710910fce04281890b36314a077c63f09a6132c26b84d501de1aa42838417092e17442e4818f13c615fc24183f30c111aa626984cb09ae16d42cc8037049234ec41386a890a332e41cc84a31945092612483810666316c19548498996134c3e24833810a20ca15bc84310ea0bfc42e42a1998e239a138c2a1035e09c415b46a98b6a31bc354484583f2302a419c41301de141a413cb0107e706c442588c910fa0fcc432481b905e16d240bce2d10e91e1e40b8787099609ba40bc4cb09ae135403e8bb103f2257a409c4d3114d203e4598e0b114515be2b7891c9017133400248039712175c58247f7912e2fcc44647eb808a224a3e2c8c910fa239c4258bf311710ab615686e488d3064429185d282b719e45d1846902b51f0e17e893483671ba40d986e68c7b0d9431e47798de20d744cc877913c109b62c3887a805b00b413647bf8622017a2c0c581009614ac37a84c78612075c306823304ea131a3ddc7af0b69131e0eb8a8e840b08142638507010a314224dc5110c6629142078bd10936131a3d7c0171c6d1e9e37782830f4e0d944c944758c6a28c21e0c30518f505fe00288ee82b70f04375400782fe19e45768963000e056c23a47a78dce1ba434281648f3f032403e47918d0a2772208cb590d920c545c78405051e10446684789861614944c047878de226323c1c3bf08091df61d583b105220aca3bcc1591ac509b633c89630dca056c033827704da2d123bac62f0f6100b633f86e5128211fc016476d8c66041a3b1c62710a11d4e3d184a10ca906de0968623165a33440db4617802e004c6f886170c0903ce31380f312c91d4637786e48e83) (ReplayFast.packedGroup 6 0xc4463483a70efa0acc14686bf065e1a9c64340ad839a0c44416818b0252013412583730cf2003c064867d0cf62ce44df85770ed6096c63480ad074e1d2c159828d19d5096e6f789cd1a5905a64de8859112504a6319824b06e60734064800f105a19ec33c865b02d226242888ae50b6a0114363839b155a04a444a416987b6281431984dd16b20f8403e80b104b214842f5816884b318cc3ed86c707460e6c37a87328497073412586330a360fa41ed84cb0092208a125c67b105a073412c800f0495096637a856d0a2e09560c78b3484972394122c8b911d23034121c4cb11ad08963a1860683db0a3c1e18b5883d3033428f811a815b0574056811883bb210c17e885c83a707444b689791a26080a0e7c4e3119101fe268807e819303240e641838292060c4cf40f7849e07445568d130711032607b8a9b0cf62a8c1a88679001e19f4416865b0cce0c145718dbf105e0b8c01980c90d4e1bd403e8331065a19443278297105e0f1c2da85a1095212ac587876b0026235447c88e310ae03ec2d840f7905a03dc33381cd801e229a07bc679001e19f433d865b153603dc5d086c9114e320c37a81698026053644f890710e2215c6bb82c10f8503de18288a680670ec407b83aa80271dac36b400f801e00cc00984cd0051004e01980130c4e053418285e6829b133433c800f0cb614f2019c033001e196c0b440338cf22432009c4cd0cf205340198013121a227444388d3007e2152009c65b0cf205340078033039a004c094cd2d143e354a009c679001e004c01980d50252134c29541298cf2003c00980d5029a196c01981cd0a2204a456940d5801603544b241298dae151c09441cd912a21fc47c884d119600fe05f8e2a8067003c0a68033007e09620d7cd31032f2e3c0ce86fa807f00cc0a68d310066004c33c814d0c4e34b440f8d528067004c33c800f0cfa19ec32d8bed0066065c01f890c832f196c33c814d001e328201fc4d30ee20e92019c88910fe287c43c4013899a19e4007814d000a234c486889d11ee2ea4443400f899a004c17b84d3001a003c09f86790b520534416813b0cb624343dc8835113a234c48288e1007e1a5c44388b1006621bc0cb82110d5e16ac4e6854f04cd066e15386b0832f238434b87f907fa27e40cb81ed0c2900ce2de85930096110a009c4d3001a234c470865b0cf220b409d814d001a003c00980330b5224343dc8835113a241434b81f3032e27e42dd8211124e1d9c35785ab0975065e41a87b90b22163c3908166802705340068a191139003e2b0801308ba19340cb84d3001e07f40d741978026193422e84cd0ac2005c006867d19860534416867b0cf2060c2cb84d318d607e40d48197129a181c30e842b085a172a0cbc629098a173c2e586f90a5a320c69840138ac2004c006867d1986053426981970336196405e8799035e02142ca85410eee32b469841af802e31aa0cdc5610d4630ec0074197849607a20b6c16d001d04a64478c3310f1003626d8555032e05344168129099a0014313853f001a1a8c3eb812c832f19f4661882d099a134c0028627032e150422e864d078a2994595816b0a4206a400786070306127a0cbc5970b2a14ec006c00d02db31bc0f4416b802e07f430d4169899a23dc50f88d2829b20b4097867b0cf2196c2b0846b066a31a4563414b8606282204ac0370d46025207bc2911921033e02680cf0616147c527816909a2132c07b410f8a3e1b32081c965153e189c1e6851f132210445a481b6820318b42078ad681e30fec38540e98a122d7436680d5861e1bea03dc3a103a500f6266803c80eb147c02bc313001500f60028057062601d40028057007a0c4c292800a807b002402e8b031bf632fc01e85d70c7500f601e8a1f162a225418c88f480af136c02b406f8dea263a02bc4d9000a017465f806f0c5e01f424e81f9128e187c355829300ae01ec29e830f08c901ee002862f093a07e430f86ab05261a440258231061e1c5a02bc4d3000a18bc03e849d0012015c1b4839507ae3592037c0050c5e2e1418484db00f601bc0c985030b8a14ac21b8409196a01f2037c4db00de04042a08c9b033501be002862f01d201bc03180d501e1040626d8e27033503c60e7807c80f700145c2862f0a4214341d2406f88ae03a202ec05d0ab601ec269806f173101ee037805d0aca156c48d8cd90de2247413a807b060a01742ad86f1099a00144c7892b00120114509889710b6254c439407b87620ea40b5877e80df01742b2855b123613340028009029601bc03d892b19b21bc44bb891d0cb609d419483b1021e313c081407b80ba246c03d8363099a136426d8101039a01f203dc05d0ab6052c2668005001235f4317855701e101be02e855b099a00241888b1c80bb1334002800900ba01ec377852512ca1b2c4ce831100dd01ee269814c807b00f403d414d80ba1334002814d029614da0a6c05d02961334004814d12563364378865b136a040a0a6c05d02961334002800901e2189c44580450f5e065a0a5c4cd000a00240ce81ad0ee235f2078c8af0d2a1c5a03dc42f07661aba02ec4db099a0014004807b12563364378898f0cb61ba44da840109b201f402e862d01e2040e022824281e3136426989d90f0a1654580827280bb1334002805d001201ec4958cd909b201f437886e9123a)) (q (ReplayFast.packedGroup 6 0x22e45a786ce83a71bd44c640d1853203441ed86fa821f0c243ab40fb84e2181a068c2990fbe1bec18780490525031e15a80c701a20ecc08783111715034634a84df03a60b6446f80c701a20bcc16380fb14250bce15a856317490b6634a84df018e0b646b782b50d221454398832517162ce418885f7130229d45c941d383a6134c17941d3818e1a5446f80d112b600f447540d189be031c34a82d90a4e14941928b150bee28e2063c2b50d2a034447a80c705d62e2a07dc00905e5031e07d83b30d2a034447a80c705b2242c5d280bf11d600240788b8b03a600f45ad82ff10d9074e37a898d142503ee34a80d111ea0ad416d8b8a81a31a5416c890b01a22e9406380fb076602fc17d8b5b03a623aa07dc695099a23aa068c0c717161a546b782b50d2203ec191886d11d600f45308b2b03ae0efc068894c81f70ad45c583050d9a16a434a82d90a22146c46f83b30bee161c07d85ae8647031c192804106450aa615486710e110c8e34a89e5064a0ad46b78691157a109a15ac2b505b3017417942b58d2a35bc31382f3172632fc16c890b064623d426683b3065e214c15a88ae865f002407888c110621ed43fa80b787aa02dc0b3432385e635bc3138b9312160b6446085a9064613344d3432394ea133446842f38d2a23aa171c51716490b663168d6e80231bbc00842d58c4e180a050c5090a1a134c41b400181860004050429387d218cc28d844f0896125c14942b3914a161c454836d111604dc36685251086282c06f83f717ee2b1209bc2f7061604dc4214295808a074e00480f0819316d40e8824f03a62c0406486ac805b347c0784007800e00b20fec1b70566021c04181fd052a045c1df8b5885672d2c0db418983120eac1d7835905650b0e42580bf119102de2f984e7016e2c5a146c7270e9109f602280f082ef0b0c0bb4225922216d210cc9ff043206fc2fc413f8c5604fa0f1c5ef05a9060637782c481e303c4447828d030218b4446862704fa225a0c0c88b030208944bf418181e2223c0f1884103021c04439422583c608946ac889111161bd45108894844b222c0f1828d044a0a462888b9d081e1bd41028049051f0c3c0054225844a225c44680f1111e09f60c08a74844b0a340f1888b131209f407887bb051a222c0f1898904fa2104078888f10e60a3c303860509020892147c1b10ad509f6572849b061e01220f1c1e3113e1efc44541e39116078c44b80f1111e0604146819d14ea22320f1c0f1111e222c59c8e3a81e3222c13e828f03c60a3444f82910c4e0b6c078830f0fce261416c40f1851a0a4431382db051e012407886270a360fa4225844f081a0a4a16dc517130d03c644f888d051e078c26580f085b303c444642b78c5a187a147c28d0a3e06044458b2306221bc44c0828e83c7078c182888a83c7078c15b828d0fce1b2c2848891111a225425c8181079d0ade0f1828d0fce223444a84b90302222c37882910c4e26141e7889085230604147c73b113d078e28b8b251115070e28d8a8283030604148888e81e3356444888950b0e21043c9880d0fa621cc4de82fb038613fc0e280f083b706a40ed418189be078c2d4828f03010a9e3138cec83c70a3444a81e3054e18b429083df11150a9e0f188950a86222c37a82a7136a227a153c88d112a222c37a828d03c60c1450e889707aa28444ae889709be1e2c0d885f883c7225426f828d10e60a9c313862d03c6222c15ac5250dea2c7a153c895054e22444c4888a854f0a9c15a852511161bd44398841017e037c43982fb111a0a344c780ff10b50ad6153887309be222c1468b390dea25940f142a7851a222c14bc6f505890a4e14389b285231334449428f912604ac445425d8a4e0972146c80b11250a0e6c589a484fb04ac44942758cda06ec5cf42738a22266c024862d081e112c265847884e3074403f426b8b3603b425e426789021a32068c0d10e69096e25c88f8847f005c11f424b802e32c20e6c4d3074905a63db805c829b0b6402e413192661582095cc2300b901f6095807c81b304c403e40c5818a01f2058c0b100f902ae055807c813b027403e4015802a0362064c82d0dc1004e007882d0cf2196c06480ad029a004c0b488ef0c6a073459c88a6839b07340f6c6f5114d07360e68373114e0c3c0c78ab50755073643e884b182e235a0b4c76b0bd21b5c587876b0f7a1ff444488d511f2121c4714013801e19e44778679001e05340b4865b002505a60568635001e2624453415391d222e460688d6829b02b431a84d1099e01f40e5860709da1d5c18781cc829321f402c88928253219449a88e8815b02b400780c910fa23a443282b9166d02b60e6800f019219ec1b9824b0252052405687eb18d22ab40f640ad829202b4094824b06e60734064800f105a1bd40c781690cfa19ec6348aad075a2d641598b6d051a34cc32c4149815a04a41258373039a0324007867d105a19ec33c865b029a31a40a98cd502920cb20a9c323056505361b9826702a61fac0c7877d19aa1b141598087098a174c2a186d70299054e13384a302a6096c1d786c50fd621442e984990b99096e15182b3010e020c262826b0ba627a428685a6815b04a40268373039a0324007867d105a19ec33c865b03160c44056825b04ce0dbc1d582a302ae2ebc135ca231755099e37a87ea84b7) (ReplayFast.packedGroup 6 0x3a42dc401f802e0cec619865b0c4e18140d885f105760b5c00f86db0a9a11bc26f80d501fa07143fd870d0e3e1ca4000c2fb000100fe619865b067623c431386050cd606c442682fb0be1005e19d82bb058e0c5c07b80050212005c01f8d87175223c407e8c3311ea196c16a89a50362362c16b8d3307b624f201fc01701ee232c6c3833b0db630cc32d8ac30a961e7400280d505760b1c18b88cd0c4e18140d885f105ae071426c8d530e1a072c394809d05f6030a00bc10901ee001416386f5002e361c4668297131e189c4c481fc802f361c08486f501ee001400b8a1d058e00fc3178440807f1bd450e8b39007e213a00bc33b05760bdc187831112b20b4c08b81b1017e213c3138607052e005a084c0f70da60b1c18b880f1b0e0014305833b062e22ac5b18c3301fa196c45782d50c0a06c46c585f11a660bdc2fd40f7914e03dc08a8108802f253400b8782822f0cec15d82d312b20b1c3f78b610edd045637a8115062228746c388e6822b232419d82bb10960b0c4fb82d310ca0bdc08a410981aa23a43d2872f119103de369876b14a50376038812681ab20845da8a5309be151c4128821106a001406a80bf1002149406e882912b6016206ec2c701ba201417c87ee81bb18bc59c8669076d035626f800500da01ac0348053009e014419d82bb05a60b5c17b803f100214944c08943037a20143178b391021022e2f6808a815b180c3f9868c815709dc0ab8066812b025400681ad04e6006c31680ab114d025600680050dc5006e701800d003618b400286e3004f0d7437887790c7a06ca00dc00d0a6a0c1452186cd0a4e006c002841b161e28cc280401b860a1b342938a43001a14d400d8afd16762c3c33480090dae03c427885870129006e182801b0ac2307c311892307ee0f2427c8669004d006e3b581090166358c19a86db1245003631980dd001a004c06a801b060a2b9405680b1161e1dac4778a5719ed02c629083de815b18cc00d800d060a1ce457280dd002603540028009052e2604078840507ee10b410e852f004e26ec04ac86717922132013cd790dad006e006801b01ba004c006802711de0a5c3b5807d94ae23aa013c01310fa0ae42c68b2f11d5004e00680270026006e0028009003603c2009c00d0026009e31983050e72009c05686050c0607641f383e119020a8403340278c660c1439c8981080a102421682b50cdd004e009800d033a03743198291003603c40a684dd105a2d6420283e1085a01f436389810d32096200dc04505360b12009c633015a0532006c00d004e03743198875062a01640788009003605340098a1d0bf61bea00dc0dd001a009c18a8049003614844c0826e801b009c0248633001a229c0028095015700141598618812b18cc22c401b8c661bec3b588ef052a2c3c1028a5711e9003631980dd001a00b4459801b114500b6007859f0ac1006e3b589cc801b18cc01680270092148400d80ab03a209e404a8085001a188c08b84bf0a0e079406d822e801b18cc0e88605001a103c26e40ab8ac2229a00dc633004e012429080bd005a00241a880f7080a102405580b1003502f626183e7089d006e1a8834f0036218c196806703fe060c5ee815d0c9e150c33783cb039d00b605686330c0a180c0ec81d1017a0f9c03383e119de00b41a8811b80fa0cb2016c027005902f600287a314f500b607881dd072a21745a088ac804f037431980d5004e06b405680050c0a180c1f383e115460a4c6c580bd010e1e8a013c0dd01aa18cc0d08197004e13040c98269081a1a8c2544027834203740ea80d50c66046c5328b57005a002426e87a3004e07fa08dc1a10c66037406a81d5032e045c20485270d4a00dc0c3802d001213740558b59150210c408d4117880a188c59581170c2e30ec26e41d581aa18cc14a86fb0e62103c13586a31949068606e80d50c6602b4002814d8c0a180c3e883e707c20a4a06ec63301ba05340ea82dd034209c418a8ae4834305340d082e511ca235c1838a2085cb18cc06e814d05ba09c620e827085bb0d9c33c87d10c061d4c32b42bd89c6265454383b516f60af420f4205914a16b427c84ab07ee11241e584e31145075610281a1029a037431986f1157e06541a6809907720a54342899306e60e041c1854302aa031c58780370efa0c4416e85ad0956075443c8e23118d075602484e30796113c0ea82e50af50b762bc88ca852b18cc4be420581ba03c402281a18c6606820a6c0dd029a0a5206ec63301520374552805c81bb18cc3c8876d06ca0814054860707c20b8418282e70f3e0b740788e3100921e9c26e849b01ba23a2102c63305fe14d43d386331c6201241798511080e081217fc6330f2207443b683651c621e7c6b181d10f4e16d4179cb0f0c310b761b386791b16180c3d183e707c2021c05e829285b32ab403f414b86da03c2064c515062226040a5806301910ad633d882d19020a863cf8d6285371bd402242938caa195c250846080370cac00d83890536187a0d7c0870106169a06ac3db01aa137c4eb826f035a229c0b5c0090059035631980d5035e2ce445187df0626149c3198b3907d20b74319829300b203c44d98b590c0e132c34481ab05420e2400d816b11590a4e16e8874835f034446540d58b5203444648527000a00240d680d5035d09c602e8be500ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc437a80d10ed623bc07b801b147a30c207bc099114e1bd458786f101a21dac4728a3f117103be0788099114e1bc406888ef01ee21f2068c099114e1bd447286f101a203bc313824481df026408786c301de1ce403f40ef8132229c37a88e50de20344087850902a609b404c88a70de21bd447280d1021e14240a980ef036d043e04c88a70dea239437880d1117223bc00f86cd060a0e4c1cd814905b235a447540ff8fe6180c22780ff13de1a3207fc603089e112c33d8bbc81e708fc0eb810f01e6012c0898c3481e7075c31a8309098e083204cc099114d03be2768b568133263407980ef16460262079c29900190266425809911d222e40778a5b048503be077809911d103be45c88ed01fe03bc182882f0b6a03cc42540ff86222da436588d70a4a2c3c4fc40ef9172212c07780f394b6235a077c0ef11d90266476898d0c4e28744bf82f7062221f44258099008a03c400380f3053223243b5870081e72634313897f143a0c44425887d01e62d7446b81b701eb079455b40f3931a189c4bf8a1d05ee0c4404c80ef01e5026643e884b0c4e219414b82db131222e4161830701fd001e47688e501522afc43e865b032a0dcc00388eb0132283c45c4099857223b412e884b05f6305c46b8199173a04a2003c099157e06541c08383006e196c054887d069a001c2b989e10d02239c07a814f02aa21943be846b14960c440ff88e90f8a1a8c15b400787ca001a040c23507d60202141c3e91045035606a87730ced09e6007828284ef1a8c32c42738de20c52138c35d16cd09be27a89311bd601fa136c07f04d707e41d042698bba1a5c307848f15ed09960638264827f051c09f42658d2a242212cc765067e015211ccded10dd08c6068800c800f2d3431a800681870da404a402f822a0282009c02f0026030a117c0131631087601782bc8433004c322420f8026086205bc013005e02da102c02f00260fb20f8c02f0026247a0f3c013005e08e20e0c0130381077e017801306e907560178013094d059e0098166839f00bc23341b380261c120d3c0130e5d06860098344832700bc58b418780261fea0c1c0130f81053601780130e1505160178b7e827f004c2a9408f805e023a093c02f0e05045e0178706822b00bc37f4109805e004c48a40e9805e004c39240dd802600bc39040d580261c7202ac01300a902c600987188147004c49340a1802627fa048c2c11139023644e89051c2623fa036c35d13d63732035c0b313a500d618d8321027a028a017c02f0ff100c6318840f044900be03687f100d61f64316802f00621f5401a836901620b6c59c87cb0f9e1f743e382f903cd00d604887e10fd2161c01a84f880d701ac01780350fba028404687c700da1fc431387d506222ce43f4806d0fe2189c3ee805f103e1ff2046c41d012201b43f880f901ba0bdc06a8981143a023429540d581aa1fb206ec7dd083a00bc01a87d501ba028605087ec81bb03e43ee809100da1fc431380dd0f9e0c14175852b13010376017803103cd03563ee802f006a02861ea8424812718b40ce82908123134c3f2408d8dea1f52036c7e50ff2182c405406b899a1f92034c69f149a0eec323405384da21fa028c39f046208cc0fc8c5c809f153c588401d8026007401787228027208441a880b0026201441a862f012620e406a880912ea024441a8013100a0354404862f12ea0284036806b00d2014c02780510a4a148428b8581011a250a06ac0931072004c40288350c5e204418780d505b6024400540d5812620e441a88210012005c40640a1906a004c40280a1104a18bc4c488108143024c41c88350b52024441a8013100a0a3c40840938026201441a862f0126017c40840938026201441a830f1021004e41a801310162082009c8350026031c1074013821220e406a8013102220d418282eb0d9a02464128575168e161c050881c8027042441c809100da01ac0348053009e024c028801301d2250a009c01301aa181400788208027081c036806b00d2014c02780510026250c0ef81a9021220e406a8091012619a406e4013840e1f4400980d50122024c41a82d516ae196c06ec0dd0c3d004e3008835040e208432b84cd002634ca084c1091069035641a80d502132044095882081ab20e4028805300d201ac036804f01aa250c048809301d319a435c408d902a145c04640dd8d221aca06ac6271069030e358848d0b8d02761588066807f1bbc3644001862e0b1c00b8c330cb619a419d86db007e137c23781c501fa035415d87b911da23fc698813f0c0a06c42f882d7028a1c3438e87290e8a000201fc0d5002e1ee446981670e3e1cac537833b18660aec001803f013a0b5a01fc02118660cec36d846f01aa0aec01f86bc813b02e435e809d06f20dec0d3831e813b2e9c4e080dd034d022e33488cc807f099439b808a803f0c3c3ab4017803e00fc37a80170a2e1b2c1878058807f005c00f8517186619a432d88ab007e0bdc3ab8058807f0b1c4ac81b10c0a18d468f401f9b0e005c583833b0db630cc237865b002e137c06a82bb003e1ea447881c500e618d41f7401f803e1b4c00b803f01a201cc31a80e9099a054a01fc33b0db6153406a88fb0f5a03f40e287fb0e561c7c19d8a9506ee028c5d38ac503e207cc11e401f8da6005c163803f003e0ddc1ab80730cd6) (ReplayFast.packedGroup 6 0x1a037c06f0dde210c003805d099a30f4451824d10e901be00386ef0a4a1b2c1888df50ab601740b48a2f0ea22a2c3d9818d0b9a174c2ca84c480b700740c08098803b007403e806f00b605fc064c0930df62e72037c06f00b701f40038009003a016c04a8d2c80df01f40038005003a2cec0cb892280af0364196401f9772064a00ec01f00fa235417488c51202015c03788710192149428a88e301760072064c00700fa215c037887105fa015c064850d11c6037c0048b3301e1032603e80570a5602a6269800680df001c04c862f0399016e04c806f1165015e02d80990152015c43840a980fa00f405482070132016c459831101e20b1c14d83570da102a644488ef00fa007c46a82e9118a240426988e30176382400ec8e311f2096c59d8b2704ea2c4c21485890282007203dc1eb05d9016e42b88b300f6016a04cc07d00a501ee187807d001605fa02dc8c5003e240403e88d505d221c40208bf311122c9412d8428803f007c459403d8012001a00fc007099a016c471803d118a23540028627003e074c37a82eb167221c4364888910ae0bdc52e401f800a189c02d88e3007a23e400f88890f5e26ec1fb8a9b0809007e01e88c500b6001412d8b3b11f2002407888d500b2007c29580f901e20aec01e88c500b6238c05d86270bd21ef46bb89bb171a0fdc2a285490c462cac2d9858903ca1a44047822f054a08dc145405b89a623ba029c005000d00f601e8511005222ca01ec9fd11c618cc00689d710ae037c459813500b623e2014c633026a007c118401b99ae01f400d8b0f007a014c0148627060a1ce42b0403d80fa01ea00dc01b007901f62668006807b00f457e401b961e133400d805300f72c3c016c009000203c200dcb0f005a2bf43348ab5003500f6587814b161e00f403d8cd70c26011200dcafd042e24ec66b8305003618b41708daf03622e7c403401b80520c141708561039206a400d809a80f733d447a40758ae62f5a01fc4b50365004647680078022001c472803f029201d44258a11114d01d603d807511ad01ee008803f0292001c4728b43114d01d600880f1007e2f24432405f8cd202da01dc69d0335004602f8335007e219401d88e700ea21f40de801111de19a417c82d080bf001c472801111de00ec47388a70dea017c10b88e900f60dcc556807d058a01d401d807f0f8901f637a8191105501ee00888ef00ea21f401f88650076239c17c82b9042e23a4003807b0202035a03dc01111de01d443e803f0076239c00388e5114e1bd410b88e911ae305c4258b3903220c4431683ab009a0e0c08f40758076001c472803f114e0c141a38ae314220b8c091405f8022001c472803b06aa017c43e88a705c6030c16f405f91d600ec473803f12a62192008c00711ca00fc432803b11ce02a4008887d12a623aa003c8a7007e017c0a4805f10fa00ec473800711de085c474803f004e2324432807503861f9c1c9839b05b2358447540759172009c464800711de12e402f887d0076239c334803f0b5221943d284cb17a6235c50380bb0d3a13ec1448341158616cc0a68161045d017e01d88e7000e23bc10b88e9004e232418287e7117212e401f803b11ce001c4778669004e23242d488650f4a132c5878a07164e1a6c15480cf029a212a025c69b0211001e01388c90b5200ec47388a70de215cc00388eb01e2197402589a3141e2952025c5a9007e0112013c04b00be137c2d4803b004e229a02fc04b007e16a40a488a7000f1bc4003404b8076239c26f85a911de1dac610403f914e01d402588c9007e150c01d88e7061e1bc402f89990c7223ac5ed88b880eb012c01f876b00ea23a403788a680eb0324477404b8096212c03a88e9062603bc01d88e70daa090a025c24300f621f4025807d064e13dc0a9404b81f201ec43e832700960c243178cb500fd01ee01d80f9058e0264474862f0996235c453830f0fce012c07a807a8133132c46b803b11ce1b5404c80ee80fb23940f6851701321b2a01fc0d10c5e23a401f88c900fa05ec45c803b11ce229c18789830daa235a068c07d01321b2203ec07d01a103be45c8a55153103465f288ee807f00fc42580d10ee222e2068c0d101de137c01d866481df2f9401f884b0ee222e406888e50076239c1948a3511d229dc46b40d1807e212c29280d10dde28aa068c03f10961494189803b11ce23bc10b800b11d100fe380887d061201f447780d111ca1bbc01f85310d9608ac16440d18e0221f403e88ef01a2088c45340d18e0221f403e88ef061223a407788d7153a22e434b80d1140d03be07785a909ee2c3a077c8e900fa23bc01d88e70e0221f41848a3311ae2a7445c83d51076034632d8649114d032601d844681330c3c453407d80763084473403b8132229c37886f501a223243b5803b00fa25cc43e80c907b61882064c8a7007601f44b9810e80fb00ec04c88a70de21bd4068876b11de003407b80ef0226032403e4113914e0344006810f83c203da077c0d1114e003407b830503c10326064881a8077026445380ef021e044c1828ae50de218d40eb87b1009608cc22182b114c21cd401d82668227026445386f511ca044c2c580ef060a043c57288b9097203c437888ef0f4a219459382048227034404c88a70dea23940778305021e2b9445c86f10ed628fa087c099114e)) (q (ReplayFast.packedGroup 6 0x660028854801f0014320400d800a2412004c00511fd001e4e38010800b0044266800d00fa0074004800f118e016c00d8019083a00144668669085e232c3ce800701e2281c34e869b030e129406e400f803a00245534005800a010400e800900b6006420e88cb0022003c6b488d08083003402983050a6a0d7404b8648800b0034022800d000a007409588c8800b004402d8019083a10bc42388cb0f3a014c00380f1000a061c269801b118e14ac2d98b8502fa218402084ad164e037202dc00d00a6001c078805b16862844004884700ba21846f782c10f420bf4177405d80b60024369800d00a60bac31781d31679014e006807d00fe001c078801d0012000443c404d8412067a00cc00d00fe006445a8045801201f400e401980fe0064006800700a6011400e8009009a0da40618d52809b01fc00488c7001a006c0ce8ad4808b003400380f10302058c1e08044803300340498052801b017445280b5012a02ac02e88a5000e03c4006804d003221d43b888a10972335c2d98141072a03e43cb89bd150e162405d822f011e0cdc11b831a80bb132c02e860b00a50176265858d009a132c02e8019013a00743c387751156228c43a88a117e6210a02ec4cb00a60064006800701e2011440c8817072a26f4080404d801a02a400cc0990032027c4524019802201fc05a800d09ee006400e86fb00123324081808a803302ac2c38007001a01fc27b80b5035a02b402e8c3d054e158409884d909f213ec1f883f701b6251c02680190d7e057c08e8085019613242ce40198ac2251c02e8131035a003405586cd013627b450a861d185e0e3435185ff0cb6006205ac4f70156161c30c40ad800e04dc07840ab801a22a2054c00704f9027e2698010813b002426588a2801b003402d409580fe228a041c1ab04a501fe266801080df03c444e400b8016114a02fc043024e1c4202cc6f3123a13cc1d4818f013901261c085c2806703940c14029861a031408c402783f2072c016838f0459007e1f484390c52181c4d983f9006613343e8801f005209bc27a8c410906009c2be40298a362f5a013c65b0a8631043a7814f008a0cc436b889e803f13bc1fc83e90c52181c01987d1136600a400f802717b201641998d30805313bc1fc862907d2133401480ff009204445b888ec805313bc314803307f226cc5eb80290fbe017c18a8111021a04140f4882c80bf13bc1fc83e9087218a4303803303b62f741c384cb099a01fc4d986ab140602b40d780d3017a042c23d405989de0fe41f484390c52181c01981db17ba0e1c4d98151053e01642278049019a20b4355405982e21f444f780ab066234c2019c3e901f500b60e5862b1481009e3f382730385001e1b68006803f264c066826e802f0c34560400d800e002421f400b822e1d82004c017001a137c00583050dea002450e80528013003400b800b16861bd450884df003e236c4278007000a00244c780f1179221a200fc0070016005c00684df003e1bd4002898f00122844182802705c200cc0c78dab1ac5009e1ac8c8106b6330c22d806f013e020c6848188803f005c182802715d209fc0d889c4801702a4016801709be003402c85250616001c002800b09be002407888a5004e22ac33488a10f2e21741ea8a75017600ec2a8854f0db20cf405080dd0b22007a02cc00709be00240788027005a22ac42188a10f2e017a016c0a9114a0034013801701a21e2426f80f303ba001c004800f01e20e5416086bd107a26546f381670bca178c0728114802b00540754017801a00b437a8095001a00b437a84df002e263c0294017802e137c05b8059016902de41f802710ee2204334878f09be001c00480b701e100b60168874802f005c00340958a4a2c7a00bc00d004e137c0028095002e05aa04ac6271312033a00bc4df001200340e98d9b01e2009c00786d3002e0fd2013c6d309be0034290802700520254003800901e2005c43a40278da6137c0068521012a031c43a86d309be00342908095004e031c6cd80f101921d7442182bb017e205c16940c78da6137c0068521012a009c37a8369018e032602c80f0818f0b144ab40959336025201ec2010406092414e8978804f137c01e4013947e22dc10e8876801b137c009800d004e0014313881e801f003c0024013800e004c3c6800c8027004c0068547117a28fc269801a8027137c00986d3012a00f413e40b5807a03c2009c01309be00343b88007001203c4269801b0a8e02d4519884f0582138205ac78d11b5004e31c881f001b137c00980b50c66031c43f800d13ae213449e82b905f62d4a063c0b5002618cc26f86d3012a11d40eb830912de1bec5678c80816b137c029800700261b4c06484df001223c4334801311b2006c51983d9035a2132009c00709a6236426f800901e2004c47884710f5213dc00d801f8cd217cc273801f02cd004e00988bb09be035c46c801b13f2001c479800f8012003c13c8d3305a9004e06c88d90f02137c00d88f511761ea4063865f000e002407883d907a235c427d80b502ce084418c8a9b01621794433811701c6004a06cc4df087a035e06b851511520c4426f898100a5035e003884d09a6236400d8a32805b137c016800681a3137c029406f8ac216542cb853b02d9016e00e805b00fa01ba067c1d30c4e0b6c0fe407d8256) (ReplayFast.packedGroup 6 0x2fd46ed8175010a1d3c3a68ae6810b18c42e685cb00a2130c3a6868e80f31bcc01f868b08fa02ba02ec10108d60362016c1650de602bc069847d00cd009e0238ad1086a00b40538409018900562898047010a030c0908037002a055c03c401780360bec00c80170cb6001404982f7004e033c02e80d1030a062c01b882d055e016c36c80a9066a01241d440d1804e033c02e805b0036005c32d809305ee000436c806f066a044a067c02700b6006c17d8019002e196c002809305ee06440678037055e000436c806f066a0e041d340cf804e016c32d8ab50126006c00b802700b6033c045c01b0002022c03740cf80920336000806e804f006c17d8019002e001404982f713261a0c1b080cd004e1bcc2b88da7055e00dc29481730a161312013c679002e0334132865b012e0a1c0138a0700a5009e00d82fb00320ae40028093008e18dc087802700ed033633c809300360bec00c8993031609941b0865b05ee04e41d340c381da02162898434807f0ac413d8da6802f17a4002809305ee005c2d4801b05720bec00c803f00a6011c31b80d1003a033c33c899300fa062c04286dd010e011405f8a21043a05dc06d80e50a8a2bc411080cd1401021e023840b0a262b442268b0b0e961254061408583160d8404380850bd20eac1c58c610a86056409a851315a1033e32d8a1f00b500fe00b865b000a00fc33c805b0972107406787e30019033e31586d70a8e032c00e403f802e099432d8a06802f006c04b82b9002e20b403e810d0126006c17d8019000a18ac01f80c701960184002403f800a18ac00d82fb0032019c24080cf007e0186315824b01b100be15c8a570aa22bc40bb84fb038a0394017403f8c56032a00bc0970126006c17d80190322021432d800505ee018c030801705461f24346805b007e04b45fa8519003a03cc006862b026503ce04a81a701e603d40758148825b0a8c113821f025a288c006403f8126001404b87c900b6006c17d80190322143c2cc803f001a1a5c36b85430b9612ac35a403f8c56104c112401780360bec00c8005012600fc3798361002d00fe17b809300c6006c17d8019032204dc030813b0572025432d8005040e1a3402d803f0c6e2fb4029800d0d2e071435886af096a06cc0f9861505ea0fdc1fe80db008a143c2cc8506807f024c00d82fb003204ec04a8087000a081c0978045026605bc00680530d2e0ff430a81c50d621abc0f9803e8267006c17d8019000a052c29181328297024c00d82fb00320644042800505ee2fd40238132825f143c2cc814b0d4604ba0a5c191001a1a5c6e186d68293030c080806e826f0dcc1bb83a718d201ba099c26b01b104be65681f90b69034628e84cb01a100566138014825303ac32940af8de605942e94029808e0f8401480ae823b006c17d8018823703bc0798066822701241d540ff806e022e07f832c80e7024c039811302221f2402d40838de60462039c11d0012196c03f801d00e6006c041808b18e607441e5811100b6024c3e68b768117047403f801d026601cc00d8083001204bc04b865b09c60f2c3378a3f00a5020e04b865b0a86151c02d86eb06ba024a039c07f003a047432d807300de044402d809f002501ce039811d001204cc32d862b0222016c301808301160ab2041c11d001204cc315865b0222180c098805b010601bc04d847f0022019a041c07d0cb6047403f81330222016c04180090c5618140d88603079604c454286610cc6183400d801d0252025419c80b10e26046c2b58087012a02c4389862b040e025c00c8043061a07ec02380530972108c1fb85c4823706c400e8207012e15ac021801d03620024315856b00320f2c2db81e504360bd406d811b1342014a08dc3e1020e00a60c5802881070024098862b0c0a180c5428373023604dc04380830292026c3d58228826f00243158603026e0efc4f1809b02930ddc0374137801218ac2e2411b86e618ac1f0810706c20ddc08d806e826b025c04a8045017e2e32099c129021d04ae0958c60826318ac566412f8b6a02fa08fc011023d04ae37380f718c5004e16380bf008a025c04d8543002504a6049809102460474004865b0572006c1a38303141204a407b86ea8253044402d40138026107410e41278572006a091c019013e011405f8a32823f03dc033411d8bd2044a08cc6e70dca03dc48e411380fa197400441118cbe01f2087c07d021b2cbc006410b8d76078a082c061110500462b38010820714e40084101825e004207fc133002103ee29f801081ef159400840f58b2a0042079c55d002103c62ad801081df156400840eb88ba0042071c45f0021037622d801081b3158400840d78576079a03dc37d00f501461cd805080ef18c403b403381ce00ca069c06304a9034600f8282815f18dc0574023804607c2010c0210381033e2918610819b008c0e740cb899609b2064c4730915031e31b8a6c818b0f840dc40c38a820042002c005047102fe0028ce281230014048408d800a023205dc0050b0902de0028492816b001424440ad800a2df2055c0051a8902a60028ca8813b0014698409b800a339a04cc00510dd025e00288f6812b00143dc4093800a22c2045c0050df901f6002890880bb001437b405b800a2432029c0051185011600288e080830014296401d800a234a00dc005110d))) (q (q (ReplayFast.packedGroup 6 0x6c01c80188007018403a809f017e025c3058009008a02540498a211466039400c80390036001415c801100de0ddc50d85db0bb2051408b873d14321cb40018285006901d603080970012014c03a8b5f00f901d6030807701f201fc04b80530972027c0048045012a081c05a807501ca00440378a1b03261c3c6d4407780c2048a03ac097013e2884022406180aa006c02880ae80bf017c04e4037806e024c1a689930dba062c080815c80bf19e4049805f023e03dc0304071979e047c0ec815a80c301840758104805b1ecc049809b005a03dc030806680cb024c1a6805c8023004402fc093069a01746e640118126004407b87b300ce091c03240558ad2024a018c05509cd000e00180311431015610780b9032501461ce8092809b03c41388092809703740264047812e025402280bf165e13ec2d580a5162613e4222864707fe0694005403f86a61b9a01bcc61025600444c9402789860f9c0134031834607d2013c0dd090900966d98e270ed1005e04886bc802b037432b4007805a085402480fe800b001400b805e800b005c03e802500b604740028007008e024c17b80c70c6e0fe400e8a570a8e025c0c88523017a00540548bf518d20e0c04540158322046c0438014802f009402d8007083a006c15c8095002e0474002809305ee009c01880ab001a17a41fc801d0002071453785bb01621d5404280970a8e02dc16786bd1bbe13a2013c02500b604740028007008e024c17b80370322148c2858bf502e605d401f854319e6009c055863100a2022a013c007023a009402d801b012a005c002809305ee009c1fc800d003a069c042403f823a00dc00282f70126009402d801b002e023a01bc07f012e009402d801b003a151c27282cf0db500960498017007e24743758093000a00fc00880670562012c48e811d002e001c012804705ee017c0e38037011a0154032c6e100c100de023863103f600b46e9803700ee0e42025c093007e2474002811d002e001c063806700221baa01fc06500c6001c002804b0c6200fa02fc0af0035012e07b8093023a00140038017009618dc012809b011901561208088809701940318007007f041c049805501ee0194002811d002e001c02382f714760e7c37540258de600942b7846909862472003c03f000e025c04980170105001e0538007007e014c00b80050096004407b806700be01f41328cc702620022030c24712e201240818cea80bf001404980f7123a004403380170562071c06c404b800e00fc00b80050126012c26f800700a6001403e8265198e0184004404b89be16a404d802d09921bac48e835f01ba121412880c917620fc2003c03f00a6005c049800d00e21bcc04b804b00de0d34003801d01361b4c00d8095023a03e400282070a8601d434b84b904c22fbc4bd84e516f62ac4060807908da095c02f842880eb1a5c3218073140d001e00b80068097014c25c800d0d2e1b4c00d82b9012a0014103809306ee1abc039864300ea2ac45f7826100960074190831b027a0b3c03c854508da13aa03cc1b30a660352038c03f00ab005c08c809280971abc35b826100e60a041558643051a08f201fc01b002e0014049803f0d22099434b800d00aa002402d8669009630cc03740558c56194c30180cb1a6500fe01f805b00a6006c0e2811d0126016c00d8017000a0bdc000806f00f2016c00d800100de04740498017000a0bdc25784b500e2025402a876500b6006c15c8017023a0014103809305ee015c03e807315e22bac22981b30502192a038c34300e21b62053c07f0039023e529808580ae01ba03cc6af00e3015c039405985620d241238d7a80af064402b804900b20d243a64059809a0374634805d00cd015e075804d9786036201fc05b003604740028097007e027c022404b842a30a432980eb01c60374024803718d2015a021c69d009500fe029809501f2081c2c38141097216cc2c384b9038a28fc25980a30162151c11787110e921d54038804305560c741ee402d8d4604a2013c1910a46009a012c6f31b4e1bb41588164802f005c08e40218be617e42ed82630041005e04f8093000a081c00b8009003601e4022808500a60ae404a865b004a016401f837f0b22039c17a8c1b011e1a5c0fa873d0e3600b43a386b90556013412f85f505ae2ee40a2408f8126001400b800900f2014c103801b010a009432d89af0d5e07d4016873c80b312bc34d86ae804b196c34e8a070d62025c15182810de625246d3802500f900fe0498005040e005c004801b00f2021415c82f7021200b435e80f9040e03a439f8109008a025405d81450e821ecc33f80e50276023c01f805906e60bd201fc097017e16ca016c093002e01e4029801b012a002432d8005097212d404b81910de600fc0168519003a02d42f980bb0f6604ec5cf81bf0145021602980950cb6016c14486d70db20b341a185f9173e0f4c09f80a3140e1c243a4869d055501e6002801701260bdc053852300f20e7404280aa80f3064403c8686814f006c00b80a7015f02ec6cc40a78126001400b8009014e196c17b87b3004a1a04023805d013e01bc04b8095008a023450d8631147628842c482a301ca1ae4358814509621a7408440a7812e016c20e801b012a196c14486d9143e291c5618055059a1d642df40858062011c0c885230a16) (ReplayFast.packedGroup 5 0x7dc00a802b005e0e2200ac67b0029008601480d9049e11ac55680fb04ee0122002c005004100066398000808730c400040418f5e000201fc60d000100e601c8000806f25b40004035800a0682019cc8d000100c66408000805f0d44000402d8e720002015c973000100a61a38000804b0c0400040238606000200dcc830001005e000862b0b81002e0008dd101b1001e0408000800b0b1c000c093000a027c022800100fa004c088801b012a0ae403f801d14de001c2c886d715e205dc2a781c503a9001e52b854f005d00060058001005200cc6348017000d000600d807f013e0004037800d000600940168031008a014c1fe86970046384404c402380a6007402289f90b06004c011802b0082046c0198067031e03cc64a40338cf6012a016c01b005a00c603e8ccf001900b600d807f013e00040378045001a1a5c0018025012a00b404c82b903de01ec35e85e105e200cc30a402781de009a016c0230056046c0138c6900ce063c080877a804f19ec01340018002004a015c67d00b100a600d80cd0025009604b801300fe00742a3800b0bd2006c04f82b90269008e1868057002f20b41a5805c8007000c05540138006016a005c07f000a000c004805b003a006c04a85bb0cd21b5c537800b021600c2008c0430d61002e11d86bd051229bc15f80230596139a001c09300061f24001804d002e0144001c07f012600441ae800b00e20044005809700060264049807300fa28a4507800d00a618a43c88107013e018c02280bf190628cc00c400b813e02fc008801d0016024c009806d0606150c03584e48027006404f8a330089002e05d807d00e6002404b8003013202540088013012228340bc84b1096e17d4578802b036a002a009c09306ba17d40d8821305c20b9c7138997072618f4012803e802301fc014801100fa01cc014801b0572025c002809f165e283c00680530c52004a014c0090006026400b809d00ca00b4662800c802f006c001807d0132254c004401180be000e001809f012601fc008807d002e003402a862b003600143e480138572011400e85e9012a025c05f8a21171a039c07280df15e205dc5a985450a92006405980d700de00dc00940178126177400b8b2f12e6049a008c07f000617a404f804501261b4c4e48679012e02fc01a800d0c56297c5428a211466036c00c8029002202b201ac0030126272404f80bf012e19e40228a21146627e406d801900a618dc54280290c05000e03f8003001a00d403e869300e600242ea809f003a011c0048003001a17540268d99003500d600180110119000e0308075000602ec04f80450126025c5108d9901be)) (q (ReplayFast.packedGroup 4 0x2ec1328318800f000403e400580e6000604980030042024c0378007000a026404f804500fe2f2400c80010cf619f400d40018046007400380d900022f9c01940078126000c0108013012a01fc00e806f001219a400280990c86027c022803b01220ddc35e85d90bb616ec01483bd0cea1c7c08a80a3047a03941908ac505de04941058010800b000c002801701250016003807f003a02d40098009001a081c36b854f0aa2001436c40078126000c01080070026027c02280390032037c20e800900de01fc048801d0d7a124427e84030eb6013c014400d8026000c32d8669007e0022003c60b0007024c0068697000e01f42ee8003144a0262001c013012a003400a8053000e01f408882690bba1a5c001802b00de283425a80690c8e114c07e821104b1001e00a8003000e003c03f804101b1001e0098095001a00540298697000600ac003806f003a024455885bb077a084405886bd0bbe045c04f804501ca296200ac00d0006005403e8d1900de00ac5148098802b00340018037013e011403f801d004e00c4021809903de005400980950d2e01bc048837705ea059c07381de806f004c04a809700fe00742a3809f008a02fc36d86d7028619c46fb402f802602542a78551014500a6009809500120ef433a80a0802b036401b824f007a) (q (ReplayFast.packedGroup 3 0x7400480030056026418b826501fa295c2dd81470ffe00d2001c0010026001400380950012099403780910dae084407e833f001600740178af10a9e059c058875f001a026400180530d5e00ec57584af08a6042432385e5022e0384562820b1665000e001800900de003404c8629013e01145e48019004600b406c400d802e000a005c0010026000c0038095000a099407e833f04221b5c00484df003e014c50782190d5d002604980010026001400680bb001201fc00e800b013219cc2fa81bb000e00040098095001229c468a85510069002e003807f003a00240058bdb00a5002e0128039001500360008013000e) (ReplayFast.packedGroup 0 0x9300020254009800700fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473536 : (runProg 6 (evenMask 217) (s2473536,get4 s2473536 0) p2473536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h56 h58 h59 h61 h63 h64 h91 h105 h120 h122 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2473536 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3979,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z948 u91 91),Z1763,Z2586⟩,⟨⟨(R u71 Z310 71),Z4056,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1113 7),(R u70 Z1950 70),Z2788⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4151,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1412,(R (R (R Z2196 u41 41) u59 59) u171 171),Z3318⟩,⟨Z768,Z1562,Z2381,Z3900⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3997 u45 45),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z989,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z373 1),(R Z4090 u32 32),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u71 Z2000 71),(R u63 Z2824 63)⟩,⟨Z579,(R (R Z1454 u61 61) u157 157),Z2266,Z3382⟩,⟨(R u1 Z802 1),Z1629,(R Z2429 u127 127),Z3919⟩⟩,⟨⟨⟨Z161,Z4018,Z161,Z161⟩,Z1032,Z1841,(R Z2698 u120 120)⟩,⟨⟨Z440,Z4108,Z440,Z440⟩,(R u57 (R u27 Z1229 27) 57),Z2042,Z3096⟩,⟨(R u6 Z648 6),Z1499,(R Z2326 u125 125),Z3517⟩,⟨Z866,(R u65 Z1673 65),Z2471,Z3940⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4037,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),(R Z1900 u69 69),(R u56 Z2756 56)⟩,⟨⟨(R u27 Z486 27),(R Z4129 u60 60),(R u27 Z486 27),(R u27 Z486 27)⟩,(R (R Z1317 u89 89) u122 122),Z2135,Z3200⟩,⟨(R u7 Z691 7),Z1523,Z2361,Z3665⟩,⟨Z896,Z1722,(R u57 Z2503 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z1775,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4061,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),(R u7 Z1962 7),(R Z2801 u120 120)⟩,⟨⟨Z560,(R Z4159 u60 60),Z560,Z560⟩,Z1416,Z2252,Z3324⟩,⟨Z775,(R (R Z1585 u91 91) u127 127),Z2389,Z3904⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4001,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z998,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2676⟩,⟨⟨(R u65 Z399 65),(R Z4094 u32 32),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 Z1176 56),Z2005,(R (R Z2854 u120 120) u127 127)⟩,⟨Z610,Z1468,Z2270,Z3417⟩,⟨(R u65 Z821 65),Z1635,Z2435,Z3923⟩⟩,⟨⟨⟨Z188,Z4022,Z188,Z188⟩,Z1041,Z1848,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z453,(R Z4114 u45 45),Z453,Z453⟩,Z1275,(R Z2062 u120 120),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z661 70),Z1509,Z2342,Z3546⟩,⟨Z873,(R u105 (R u65 Z1684 65) 105),Z2482,Z3944⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4041,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),(R u6 Z1920 6),(R u56 Z2764 56)⟩,⟨⟨Z501,(R Z4134 u45 45),Z501,Z501⟩,(R Z1321 u122 122),(R (R (R Z2142 u41 41) u58 58) u170 170),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z717 71),Z1529,Z2366,Z3696⟩,⟨Z902,Z1733,Z2541,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3989 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z974 u52 52) u148 148),Z1784,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4080,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),(R u7 Z1976 7),Z2806⟩,⟨Z567,Z1420,Z2257,Z3352⟩,⟨Z784,Z1619,(R u63 Z2401 63),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4005,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z1829,Z2683⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R (R Z4099 u32 32) u60 60),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1200,(R u56 Z2019 56),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z618,(R (R Z1479 u89 89) u125 125),Z2304,Z3469⟩,⟨Z845,Z1639,(R (R Z2459 u64 64) u176 176),Z3927⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4026,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1051 u69 69),Z1852,Z2736⟩,⟨⟨Z466,Z4118,Z466,Z466⟩,(R (R Z1291 u58 58) u154 154),(R u121 (R u105 Z2100 105) 121),(R Z3104 u122 122)⟩,⟨(R u70 Z670 70),Z1513,Z2348,Z3613⟩,⟨Z880,Z1704,Z2486,Z3948⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4046,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R u70 Z1935 70),(R u56 Z2768 56)⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2154,Z3303⟩,⟨(R u71 Z726 71),Z1533,Z2371,Z3810⟩,⟨(R u27 Z913 27),Z1743,Z2560,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3993,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z978,Z1796,Z2630⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4084,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),(R u71 Z1993 71),(R u56 Z2813 56)⟩,⟨Z574,Z1433,Z2262,Z3375⟩,⟨Z790,Z1625,Z2413,(R Z3914 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4011,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1013,Z1836,Z2693⟩,⟨⟨Z431,(R Z4104 u45 45),Z431,Z431⟩,(R u57 (R u27 Z1220 27) 57),(R u56 Z2028 56),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z628 u69 69),Z1487,Z2311,Z3495⟩,⟨Z856,(R u1 Z1650 1),Z2465,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4032,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1060 6),Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,(R (R Z1295 u58 58) u154 154),(R u121 (R u105 Z2107 105) 121),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z677 70),Z1518,Z2357,Z3641⟩,⟨Z889,Z1715,(R u57 Z2496 57),Z3955⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4052,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),(R u70 Z1944 70),Z2784⟩,⟨⟨Z527,Z4145,Z527,Z527⟩,(R u27 Z1377 27),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R Z3312 u120 120) u127 127)⟩,⟨Z735,(R u63 Z1549 63),Z2377,Z3866⟩,⟨Z928,Z1748,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3973 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3980,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z949 u91 91),Z1769,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z4057,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R u70 Z1951 70),Z2796⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,Z1413,Z2201,Z3319⟩,⟨Z769,Z1563,Z2382,Z3901⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3998 u45 45),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z990,(R (R Z1821 u44 44) u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z379 1),(R Z4091 u32 32),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u71 Z2002 71),Z2844⟩,⟨Z580,Z1456,Z2267,Z3384⟩,⟨(R u1 Z808 1),Z1632,(R Z2431 u127 127),Z3920⟩⟩,⟨⟨⟨Z162,(R Z4019 u32 32),Z162,Z162⟩,Z1035,Z1842,Z2700⟩,⟨⟨Z443,(R Z4110 u60 60),Z443,Z443⟩,(R u57 (R u27 Z1231 27) 57),Z2048,Z3097⟩,⟨(R u6 Z650 6),Z1500,Z2329,Z3519⟩,⟨Z868,(R u105 (R u65 Z1675 65) 105),Z2475,Z3941⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4038,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),(R Z1901 u69 69),(R u56 Z2757 56)⟩,⟨⟨Z487,Z4130,Z487,Z487⟩,(R (R Z1318 u89 89) u122 122),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3204⟩,⟨(R u7 Z697 7),Z1525,Z2362,Z3668⟩,⟨Z897,Z1725,(R u57 Z2505 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,Z1777,Z2594⟩,⟨⟨Z315,(R Z4077 u32 32),Z315,Z315⟩,(R Z1132 u151 151),(R u7 Z1965 7),(R Z2802 u120 120)⟩,⟨⟨Z564,Z4160,Z564,Z564⟩,Z1417,Z2254,Z3325⟩,⟨Z777,(R (R Z1586 u91 91) u127 127),(R u63 Z2390 63),Z3905⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4002,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z999,Z1826,Z2677⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R Z4095 u32 32),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1184 u32 32),Z2011,(R (R Z2856 u120 120) u127 127)⟩,⟨Z612,(R (R Z1476 u89 89) u125 125),Z2271,Z3441⟩,⟨(R u65 Z824 65),Z1636,Z2439,Z3924⟩⟩,⟨⟨⟨Z189,(R Z4023 u45 45),Z189,Z189⟩,Z1043,Z1849,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,Z1277,(R u121 (R u105 Z2093 105) 121),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z664 70),Z1510,Z2343,Z3547⟩,⟨Z875,Z1693,Z2483,Z3945⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4042,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),(R u6 Z1923 6),(R u56 Z2765 56)⟩,⟨⟨Z504,(R Z4135 u45 45),Z504,Z504⟩,(R u27 Z1330 27),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z720 71),Z1530,Z2367,Z3746⟩,⟨(R u27 Z903 27),Z1736,Z2547,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3990 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z975 u52 52) u148 148),Z1789,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4081 u45 45),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),(R u7 Z1978 7),(R u56 Z2807 56)⟩,⟨Z568,Z1421,Z2258,Z3353⟩,⟨Z786,Z1620,Z2409,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,Z1830,Z2687⟩,⟨⟨Z421,(R Z4100 u32 32),Z421,Z421⟩,(R Z1212 u120 120),Z2022,(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨Z622,(R (R Z1480 u89 89) u125 125),Z2306,Z3470⟩,⟨Z847,Z1640,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3928⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4027,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1053 u69 69),(R (R Z1874 u5 5) u45 45),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z468,(R Z4120 u60 60),Z468,Z468⟩,(R (R Z1292 u58 58) u154 154),(R u121 (R u105 Z2102 105) 121),Z3158⟩,⟨(R u70 Z673 70),Z1514,(R Z2351 u45 45),Z3632⟩,⟨Z882,Z1705,Z2487,Z3951⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4049,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),(R u70 Z1938 70),Z2770⟩,⟨⟨(R Z524 u91 91),Z4141,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2161,Z3306⟩,⟨(R u71 Z729 71),Z1534,Z2372,Z3816⟩,⟨(R u27 Z916 27),Z1744,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3968⟩⟩⟩,⟨⟨⟨⟨Z35,Z3994,Z35,Z35⟩,Z980,Z1798,Z2639⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4085,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R u71 Z1994 71),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z575,(R (R Z1450 u61 61) u157 157),Z2263,Z3376⟩,⟨Z791,Z1626,Z2415,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4012,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1015,Z1837,(R Z2694 u120 120)⟩,⟨⟨Z433,Z4105,Z433,Z433⟩,(R u57 Z1223 57),Z2033,(R u57 Z2927 57)⟩,⟨Z633,Z1488,(R u105 Z2313 105),Z3498⟩,⟨Z858,(R u1 Z1653 1),Z2468,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4034,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),Z1886,Z2753⟩,⟨⟨Z474,Z4125,Z474,Z474⟩,Z1306,(R u121 (R u105 Z2109 105) 121),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z679 70),Z1519,Z2358,Z3642⟩,⟨Z892,Z1716,(R u57 Z2497 57),Z3956⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4053,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),(R u70 Z1946 70),Z2785⟩,⟨⟨Z528,Z4147,Z528,Z528⟩,(R u27 Z1378 27),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R Z3314 u120 120) u127 127)⟩,⟨Z739,(R u63 Z1550 63),Z2378,Z3868⟩,⟨Z931,Z1751,Z2579,(R Z3974 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z950 u91 91),Z1773,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z312 71),Z4058,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),Z1952,Z2797⟩,⟨⟨Z556,(R Z4155 u60 60),Z556,Z556⟩,Z1414,(R u105 Z2207 105),Z3320⟩,⟨Z771,(R (R Z1582 u91 91) u127 127),Z2387,Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3999,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z995,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z382 1),(R Z4092 u32 32),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u56 Z1167 56),(R u71 Z2003 71),Z2845⟩,⟨Z592,Z1457,Z2268,Z3385⟩,⟨(R u1 Z809 1),Z1633,(R Z2433 u127 127),(R Z3921 u45 45)⟩⟩,⟨⟨⟨Z163,Z4020,Z163,Z163⟩,Z1037,Z1846,Z2707⟩,⟨⟨Z448,Z4111,Z448,Z448⟩,(R u57 (R u27 Z1232 27) 57),(R Z2060 u120 120),Z3098⟩,⟨(R u6 Z651 6),(R Z1502 u32 32),Z2340,Z3524⟩,⟨Z870,(R u65 Z1679 65),Z2477,Z3942⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4039 u45 45),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1905,Z2758⟩,⟨⟨(R u27 Z490 27),(R Z4132 u45 45),(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z701 7),Z1526,Z2363,Z3670⟩,⟨Z898,Z1727,(R u57 Z2506 57),(R Z3961 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3987,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,Z1778,Z2610⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4078,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),(R u7 Z1967 7),(R Z2803 u120 120)⟩,⟨⟨Z565,(R Z4165 u60 60),Z565,Z565⟩,Z1418,Z2255,Z3327⟩,⟨Z778,Z1614,(R u63 Z2392 63),Z3906⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,Z1000,Z1827,Z2681⟩,⟨⟨(R u65 Z405 65),(R Z4096 u32 32),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1191,Z2016,(R (R Z2857 u120 120) u127 127)⟩,⟨Z613,(R (R Z1477 u89 89) u125 125),Z2273,Z3445⟩,⟨(R u65 Z830 65),Z1637,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3925⟩⟩,⟨⟨⟨Z190,Z4024,Z190,Z190⟩,Z1045,Z1850,Z2729⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,Z1280,(R u121 (R u105 Z2096 105) 121),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z667 70),Z1511,Z2345,Z3550⟩,⟨Z876,Z1698,Z2484,Z3946⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4043,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1091 70),(R u6 Z1924 6),(R u56 Z2766 56)⟩,⟨⟨Z507,(R (R Z4137 u45 45) u60 60),Z507,Z507⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u105 Z2145 105),(R Z3210 u122 122)⟩,⟨(R u71 Z721 71),Z1531,Z2368,Z3756⟩,⟨Z905,Z1741,Z2548,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z976 u52 52) u148 148),Z1794,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4082,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R u71 Z1988 71),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z569,(R Z1422 u91 91),Z2259,Z3372⟩,⟨Z787,Z1622,Z2410,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4009 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1004,Z1832,Z2688⟩,⟨⟨Z424,Z4102,Z424,Z424⟩,(R Z1213 u120 120),(R u56 Z2023 56),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z625,Z1481,(R u105 Z2307 105),Z3472⟩,⟨Z849,(R u1 Z1644 1),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3929⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4029 u60 60),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1054 u69 69),Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z469,Z4121,Z469,Z469⟩,(R (R Z1293 u58 58) u154 154),(R u121 (R u105 Z2104 105) 121),Z3178⟩,⟨(R u70 Z674 70),Z1516,(R Z2354 u45 45),Z3635⟩,⟨Z884,Z1707,(R u57 Z2490 57),(R Z3953 u32 32)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4050 u32 32),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),(R u70 Z1940 70),Z2771⟩,⟨⟨(R Z525 u91 91),Z4142,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R Z2169 u122 122),Z3309⟩,⟨(R u71 Z730 71),(R u27 Z1545 27),Z2374,Z3823⟩,⟨Z921,Z1745,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3995,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z981,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z368,(R Z4087 u60 60),Z368,Z368⟩,(R u71 Z1155 71),(R u71 Z1997 71),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z577,(R (R Z1451 u61 61) u157 157),Z2264,Z3378⟩,⟨Z792,Z1627,Z2419,Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1027 u5 5),Z1839,(R Z2695 u120 120)⟩,⟨⟨Z434,Z4106,Z434,Z434⟩,(R u57 Z1225 57),Z2038,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z641 6),Z1490,(R u105 Z2315 105),Z3500⟩,⟨Z860,(R u1 Z1656 1),Z2469,Z3935⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4035 u32 32),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1069 6),Z1892,(R u56 Z2754 56)⟩,⟨⟨Z478,Z4126,Z478,Z478⟩,Z1309,(R u105 Z2112 105),Z3198⟩,⟨Z682,Z1520,Z2359,Z3644⟩,⟨Z894,Z1718,(R u57 Z2499 57),Z3957⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4054 u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,(R u70 Z1947 70),Z2786⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,(R u27 Z1383 27),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R Z3315 u120 120) u127 127)⟩,⟨Z746,(R u63 (R u27 Z1552 27) 63),Z2379,Z3896⟩,⟨Z937,Z1754,Z2580,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1774,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),(R Z4060 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),Z1958,(R Z2800 u120 120)⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,Z1415,(R Z2221 u123 123),Z3321⟩,⟨Z772,(R (R Z1583 u91 91) u127 127),(R u63 Z2388 63),Z3903⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4000,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z996,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2675⟩,⟨⟨(R u65 Z396 65),(R (R Z4093 u32 32) u45 45),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 Z1170 56),(R u71 Z2004 71),(R (R Z2853 u120 120) u127 127)⟩,⟨(R (R Z602 u5 5) u45 45),Z1462,Z2269,Z3386⟩,⟨(R u1 Z811 1),Z1634,(R Z2434 u127 127),(R Z3922 u45 45)⟩⟩,⟨⟨⟨Z187,Z4021,Z187,Z187⟩,Z1039,Z1847,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z450,Z4113,Z450,Z450⟩,Z1269,(R Z2061 u120 120),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z653 6),Z1508,Z2341,Z3545⟩,⟨Z872,(R u105 (R u65 Z1681 65) 105),Z2481,Z3943⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4040,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1079 u150 150),(R u6 Z1918 6),Z2760⟩,⟨⟨(R u27 Z493 27),(R Z4133 u45 45),(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z714 71),Z1528,Z2365,Z3690⟩,⟨(R u27 Z900 27),Z1731,Z2511,(R Z3962 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z1780,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4079,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R u7 Z1971 7),(R Z2805 u120 120)⟩,⟨Z566,Z1419,Z2256,Z3351⟩,⟨Z781,Z1618,(R u63 Z2399 63),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,Z1828,Z2682⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R Z4097 u32 32),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1194,(R u56 Z2017 56),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z616,(R Z1478 u125 125),(R u105 Z2303 105),Z3446⟩,⟨(R (R Z840 u89 89) u113 113),Z1638,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4025,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1048,Z1851,Z2730⟩,⟨⟨Z463,Z4117,Z463,Z463⟩,Z1281,(R u121 (R u105 Z2098 105) 121),(R Z3103 u123 123)⟩,⟨(R u70 Z668 70),Z1512,Z2346,Z3602⟩,⟨Z878,Z1701,Z2485,Z3947⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4045 u60 60),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1093 70),(R u6 Z1925 6),(R u56 Z2767 56)⟩,⟨⟨(R Z521 u91 91),(R Z4138 u45 45),(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u105 Z2147 105),Z3302⟩,⟨(R u71 Z723 71),Z1532,Z2369,Z3769⟩,⟨(R u27 Z907 27),Z1742,Z2551,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3992,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z977 u52 52) u148 148),Z1795,Z2627⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4083,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),(R u71 Z1991 71),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z572,Z1428,Z2261,Z3373⟩,⟨Z789,Z1623,Z2412,(R Z3913 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1006,Z1834,Z2689⟩,⟨⟨Z425,Z4103,Z425,Z425⟩,(R Z1215 u120 120),(R u56 Z2025 56),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z627 u69 69),Z1486,(R u105 Z2309 105),Z3491⟩,⟨Z854,(R u1 Z1647 1),Z2464,Z3930⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4030,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,Z1883,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z471,(R Z4123 u45 45),Z471,Z471⟩,(R (R Z1294 u58 58) u154 154),(R u121 (R u105 Z2106 105) 121),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z676 70),Z1517,Z2356,Z3639⟩,⟨Z886,Z1710,(R u57 Z2493 57),(R Z3954 u32 32)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4051,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),(R u70 Z1941 70),Z2778⟩,⟨⟨(R Z526 u91 91),(R Z4144 u60 60),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1375,Z2170,(R (R Z3311 u120 120) u127 127)⟩,⟨(R u71 Z732 71),(R u63 (R u27 Z1547 27) 63),Z2376,Z3854⟩,⟨Z925,Z1746,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3996,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z983,Z1800,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z4088,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u71 Z1999 71),(R u63 Z2817 63)⟩,⟨Z578,(R (R Z1453 u61 61) u157 157),Z2265,Z3380⟩,⟨(R u1 Z795 1),Z1628,Z2421,Z3918⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z1031,Z1840,(R Z2696 u120 120)⟩,⟨⟨Z437,Z4107,Z437,Z437⟩,(R u57 Z1226 57),Z2039,Z3095⟩,⟨(R u6 Z642 6),Z1491,(R u105 Z2320 105),Z3501⟩,⟨Z863,(R u65 Z1670 65),Z2470,Z3936⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4036,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1071 6),Z1895,(R u56 Z2755 56)⟩,⟨⟨(R u27 Z484 27),Z4127,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1312,Z2117,Z3199⟩,⟨(R u7 Z688 7),Z1522,Z2360,Z3661⟩,⟨Z895,Z1720,(R u57 Z2502 57),Z3958⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4055,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,(R u70 Z1949 70),Z2787⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4150 u60 60),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1389,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R Z760 u32 32),(R u63 (R u27 Z1553 27) 63),Z2380,Z3897⟩,⟨(R Z945 u91 91),Z1760,Z2583,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473536 ok2473536)
