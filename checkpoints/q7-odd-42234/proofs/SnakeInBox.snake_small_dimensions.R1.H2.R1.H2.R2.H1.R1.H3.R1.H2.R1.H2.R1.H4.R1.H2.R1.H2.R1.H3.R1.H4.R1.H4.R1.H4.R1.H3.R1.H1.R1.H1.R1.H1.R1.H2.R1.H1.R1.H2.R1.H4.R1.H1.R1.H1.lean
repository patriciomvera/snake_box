import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754603065566) (lf 155653) (lf 155653)) (node (lf 3557072931) (lf 1187975) (lf 3557072931) (lf 3557072931)) (lf 4094107681) (lf 990912328639266970)) (node (node (lf 385031) (lf 3227941) (lf 385031) (lf 385031)) (node (lf 128654538801323) (lf 126454038577176) (lf 128654538801323) (lf 128654538801323)) (lf 7896134315035445444742) (lf 61029808136231)) (node (node (lf 117110136316053) (lf 3178833) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 128657491050586) (lf 12550840499) (lf 12550840499)) (lf 14027432139) (lf 109412288176132714901618730)) (node (node (lf 981886983952629915) (lf 3539315) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064487979) (lf 1531274456545771540) (lf 62129856716849))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 11745435815) (lf 14630838362) (lf 11745435815) (lf 11745435815)) (lf 13624713411) (lf 8389369885)) (node (node (lf 1187857) (lf 3211569) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 11275305000) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 131407143297191)) (node (node (lf 14429659287) (lf 3490135) (lf 14429659287) (lf 14429659287)) (node (lf 11363464596172608667668) (lf 139654083887216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966989007) (lf 8389484589)) (node (node (lf 10805813397) (lf 3506557) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 188022327492678) (lf 811059))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 11275477032) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5704851525) (lf 1144036915530088606)) (node (node (lf 5570224147) (lf 3178813) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 66527500754985)) (node (node (lf 10330428900450345582600) (lf 3424613) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12013854871) (lf 101553901283135817486237712) (lf 69826572574799)) (node (node (lf 10805829783) (lf 1187973) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 999917328870719638) (lf 136904835801273))) (node (node (node (lf 630813) (lf 3375385) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 15704662122) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687899719) (lf 6913024035)) (node (node (lf 46731190509587) (lf 3227973) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494582086001678942224) (lf 117661971955796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 50031738740763) (lf 3162479) (lf 50031738740763) (lf 50031738740763)) (lf 8120639513) (lf 6107586579) (lf 132507192058063)) (node (node (lf 270365) (lf 14630821978) (lf 270365) (lf 270365)) (lf 69823216705583) (lf 1794139) (lf 8255135803)))) (node (node (node (node (lf 548871) (lf 141304358969585) (lf 548871) (lf 548871)) (node (lf 3557138469) (lf 11275395112) (lf 3557138469) (lf 3557138469)) (lf 1441185969646010400) (lf 6241869901)) (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 10201563160) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 13208337187768711561254)) (node (node (lf 7822230220957683957892) (lf 3227987) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 139652607492186) (lf 12550824083) (lf 12550824083)) (lf 14832771277) (lf 129207851638955)) (node (node (lf 4093878299) (lf 3424633) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665754) (lf 121510599237829) (lf 141303419363505))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 15704580202) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14161600707) (lf 121510733455517)) (node (node (lf 663569) (lf 3277107) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (lf 114912455614601) (lf 1044962122311188646)) (node (node (lf 7895918115861830975622) (lf 3440987) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163571364) (lf 16040714443) (lf 8389533773)) (node (node (lf 14832345237) (lf 3408255) (lf 14832345237) (lf 14832345237)) (lf 4094124085) (lf 188022327394326) (lf 1859763))) (node (node (node (lf 79791760533807327459983364) (lf 3260687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 12483436602) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289283) (lf 23623073872)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 50032947060803) (lf 7584161833)) (node (node (lf 119307280507017) (lf 3359079) (lf 119307280507017) (lf 119307280507017)) (lf 101167016493206) (lf 941365585509941392) (lf 61030076833839)) (node (node (lf 12819095707) (lf 11275378728) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 136903762043081) (lf 136904768684216))) (node (node (node (lf 1417361) (lf 3490073) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 98530627489893313900199942) (lf 128658297348290)) (node (node (lf 46732801155093) (lf 3342663) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 131955623329876) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 132506789159081)) (node (node (lf 87421711769747) (lf 3309935) (lf 87421711769747) (lf 87421711769747)) (lf 12416622745) (lf 14295916739) (lf 140203773485287)) (node (node (lf 88521156264080) (lf 15704563818) (lf 88521156264080) (lf 88521156264080)) (lf 12819325087) (lf 12765696388745191374874) (lf 2089087)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 98967322140804) (lf 12483354682) (lf 98967322140804) (lf 98967322140804)) (lf 1597507) (lf 68725718605909)) (node (node (lf 1695889) (lf 3506473) (lf 1695889) (lf 1695889)) (node (lf 401453) (lf 109962437656616) (lf 401453) (lf 401453)) (lf 57729796874309) (lf 128108608643271)) (node (node (lf 47830836387863) (lf 3424597) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661834773) (lf 15436054630) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 129207784521898)) (node (node (lf 6241394717) (lf 3539321) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 990910679573217476) (lf 1153054011731804336))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 16644104312) (lf 31339370061861) (lf 31339370061861)) (lf 8338874188302428700867) (lf 140202699612375)) (node (node (lf 1712273) (lf 3473717) (lf 1712273) (lf 1712273)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 119311039013061) (lf 7584161895)) (node (node (lf 31337759301653) (lf 3408225) (lf 31337759301653) (lf 31337759301653)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 13429788193594112835628)) (node (node (lf 2214846491) (lf 3539327) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 119311441748119) (lf 25233924200))) (node (node (node (lf 7379382255801213173892) (lf 3195157) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 14228267092) (lf 128104447402121) (lf 128104447402121)) (lf 954873085387358340) (lf 193520221159456)) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 117661166649416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 66528037642313)) (node (node (lf 6789122479188201341064) (lf 3506535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639465) (lf 5839167571) (lf 69826438291503)) (node (node (lf 14966841503) (lf 12483338298) (lf 14966841503) (lf 14966841503)) (lf 103916332482716) (lf 119311307448473) (lf 8389615723))) (node (node (node (lf 1679493) (lf 3244315) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 17046839422) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 811045)) (node (node (lf 83418980840616371454885892) (lf 3457353) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (lf 5167996997) (lf 1080992019110232232)) (node (node (lf 120407060603027) (lf 3457393) (lf 120407060603027) (lf 120407060603027)) (lf 16711622809) (lf 14430134419) (lf 140203773485231)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 17114325167) (lf 122610379350219) (lf 210015244730430)))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 14228185172) (lf 56628003282983) (lf 56628003282983)) (lf 6644359235) (lf 6241820749)) (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 126455112319016) (lf 11879686315) (lf 11879686315)) (lf 12101532526851584983048) (lf 128108608413863)) (node (node (lf 10268893331) (lf 3359063) (lf 10268893331) (lf 10268893331)) (node (lf 11363464596172608782372) (lf 15704490090) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 1024107)) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 990909030104334484) (lf 1007715))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 17046757502) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5167947843) (lf 140202699579599)) (node (node (lf 3422724115) (lf 3359035) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 128106595131529) (lf 66528037642343)) (node (node (lf 10330320810210796666888) (lf 3514795) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819308695) (lf 5436448841) (lf 62129856929839)) (node (node (lf 4228112411) (lf 1106053) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 999917878962176198) (lf 206716307046456))) (node (node (node (lf 630801) (lf 3211543) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 14630920282) (lf 101716705222793) (lf 101716705222793)) (lf 47833655337027) (lf 811075)) (node (node (lf 7748434236364146507923) (lf 3359043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703087) (lf 131954818023496) (lf 7583703087) (lf 7583703087)) (lf 129206509478091) (lf 136905372803303)) (node (node (lf 7969822190145161576584) (lf 3195245) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119913) (lf 6107619411) (lf 140203907735787)) (node (node (lf 2214846489) (lf 14228168788) (lf 2214846489) (lf 2214846489)) (lf 4228341791) (lf 977398781112287384) (lf 8523833435))) (node (node (node (lf 918828892453732484) (lf 3522847) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 118211393151171) (lf 565285)) (node (node (lf 117108525670547) (lf 3195211) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 663629) (lf 7449960523)) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 51132995624981) (lf 9372026984762097385646)) (node (node (lf 87650737709102135901454371) (lf 17046741118) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228358193) (lf 122610245001371) (lf 141304358887647))))) (node (node (node (node (node (lf 286725) (lf 140754603065534) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 10200743943) (lf 29140078370853) (lf 29140078370853)) (lf 4094042145) (lf 999919527894007962)) (node (node (lf 647175) (lf 3211559) (lf 647175) (lf 647175)) (node (lf 128655344107691) (lf 128653061865496) (lf 128655344107691) (lf 128655344107691)) (lf 8486430125394151096454) (lf 13208364209916567371846)) (node (node (lf 117110136348821) (lf 3211601) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 131956025983066) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 131407411962059)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 1531270608053633044) (lf 13577312605488242360368))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 14161584323) (lf 68725718556749)) (node (node (lf 139273) (lf 3244337) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 1071984270166999238)) (node (node (lf 10671546515) (lf 3539287) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 16644014200) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 1024113)) (node (node (lf 12684894365) (lf 3539325) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 1540278906820018198) (lf 679987))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 12080021521) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5704884293) (lf 1144036915530023070)) (node (node (lf 3422773267) (lf 3277117) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 57731273269289)) (node (node (lf 101715094462613) (lf 3457381) (lf 101715094462613) (lf 101715094462613)) (lf 12819161239) (lf 132505178595533) (lf 69826572574767)) (node (node (lf 12819112095) (lf 10200743941) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 119311441764553) (lf 140754200363224))) (node (node (node (lf 630829) (lf 3408153) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 16107044881) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834057990211) (lf 15772475619)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526761) (lf 119860995244116) (lf 97318524526761) (lf 97318524526761)) (lf 129206509461699) (lf 128108608430249)) (node (node (lf 50031738707987) (lf 3211631) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 102157552558725185994768402) (lf 132507192058031)) (node (node (lf 270361) (lf 15435874309) (lf 270361) (lf 270361)) (lf 69823216705567) (lf 51133398278171) (lf 8389615709)))) (node (node (node (node (lf 286739) (lf 17249059064) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 12080021511) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969645944864) (lf 8389369947)) (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 368683) (lf 139648178307096) (lf 368683) (lf 368683)) (lf 1646665) (lf 13208364209916567142438)) (node (node (lf 7822230220957885309060) (lf 3277139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 130857656139978)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (lf 94905178124558541550600218) (lf 121510599237781) (lf 141303419314385))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 16107044871) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 121510666272924)) (node (node (lf 1187977) (lf 3375413) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 3490139) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 14966972615) (lf 8389533741)) (node (node (lf 14832607389) (lf 3441023) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 1540278906820018198) (lf 1728691))) (node (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 13422362641) (lf 101716705222823) (lf 101716705222823)) (lf 117111747322053) (lf 23623073824)) (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 12483264570) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 8121032777)) (node (node (lf 119309428007063) (lf 3408231) (lf 119309428007063) (lf 119309428007063)) (lf 104465954029718) (lf 1080978823360118928) (lf 69826438324303)) (node (node (lf 14966579355) (lf 12080021509) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 119311441666201) (lf 1153058409375531192))) (node (node (node (lf 1679505) (lf 3522841) (lf 1679505) (lf 1679505)) (node (lf 25841543503907) (lf 1015825) (lf 25841543503907) (lf 25841543503907)) (lf 98531217785703672605851654) (lf 860259)) (node (node (lf 46732801187861) (lf 3375433) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 136353669906516) (lf 797232803100295312) (lf 797232803100295312)) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 3342703) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 14295916691) (lf 131407411994831)) (node (node (lf 2617548835) (lf 16107044869) (lf 2617548835) (lf 2617548835)) (lf 17114325179) (lf 12765696388745191309338) (lf 69827243663423)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 98967590576260) (lf 13422362631) (lf 98967590576260) (lf 98967590576260)) (lf 4765294659) (lf 51133398294557)) (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 116559507521576) (lf 4094009381) (lf 4094009381)) (lf 44535120437257) (lf 128108608643239)) (node (node (lf 10256524826167014998022) (lf 3473749) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 29140480991253) (lf 139653412798566) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 1071985919098699946)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 8117540287063797563540) (lf 1085498367650955440))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 1015815) (lf 26940786647049) (lf 26940786647049)) (lf 1613893) (lf 122610245099679)) (node (node (lf 1204243) (lf 3506485) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 131953475846196) (lf 7449468971) (lf 7449468971)) (lf 128107132035269) (lf 8121032807)) (node (node (lf 18143619768329) (lf 3440993) (lf 18143619768329) (lf 18143619768329)) (lf 12819308723) (lf 1712209) (lf 1957999)) (node (node (lf 2214846487) (lf 57349) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 122610110881943) (lf 206716307046456))) (node (node (node (lf 7379454313395251101828) (lf 3227925) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 14362001425) (lf 97318121808009) (lf 97318121808009)) (lf 954875284410613892) (lf 1859683)) (node (node (lf 14161207443) (lf 3506497) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 66528037642281)) (node (node (lf 7969714099905612644488) (lf 3539303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825639449) (lf 6107603027) (lf 110620845065368920025317422)) (node (node (lf 8191210140627843104918) (lf 13422362629) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103915929829532) (lf 136903762026649) (lf 8389615707))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 92369177608216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393167559) (lf 6644342821)) (node (node (lf 99516071190675) (lf 3490121) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (lf 630859) (lf 1117020816129196200)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 14698569923) (lf 140203773452495)) (node (node (lf 3422871587) (lf 1015813) (lf 3422871587) (lf 3422871587)) (lf 17114325151) (lf 122610379350171) (lf 1720444884832075838)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 14362001415) (lf 56628003266595) (lf 56628003266595)) (lf 6644392003) (lf 8389369941)) (node (node (lf 1695903) (lf 3309867) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 12101532530700077023240) (lf 131407143526599)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608782356) (lf 139653681234026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 876621)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 990910679573102740) (lf 1007699))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 10200743953) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5704818755) (lf 140202699579551)) (node (node (lf 5570207763) (lf 3391803) (lf 5570207763) (lf 5570207763)) (node (lf 91277957943850287122169894) (lf 109963645616186) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769540) (lf 62129454243913)) (node (node (lf 10330428900450345598996) (lf 3539297) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416508055) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 4228112407) (lf 139269) (lf 4228112407) (lf 4228112407)) (lf 4094074925) (lf 999917878962176150) (lf 141303956185305))) (node (node (node (lf 237573) (lf 3227927) (lf 237573) (lf 237573)) (node (lf 128105521225897) (lf 15435874321) (lf 128105521225897) (lf 128105521225897)) (lf 56629748359235) (lf 811043)) (node (node (lf 1220629) (lf 3391811) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 136352864600136) (lf 3288703017) (lf 3288703017)) (lf 120410282221763) (lf 132506789404873)) (node (node (lf 7969822190145161560200) (lf 3244397) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 5839151171) (lf 132507192090831)) (node (node (lf 270367) (lf 14362001413) (lf 270367) (lf 270367)) (lf 8523341883) (lf 1117012018962530456) (lf 8523833403))) (node (node (node (lf 253969) (lf 3359011) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 116558433779736) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 1603338648525766692)) (node (node (lf 117110136283283) (lf 3244363) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 14362312790) (lf 3959840787) (lf 3959840787)) (lf 6241755205) (lf 7181459499)) (node (node (lf 120409073868947) (lf 3424627) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424494424216) (lf 46734814781461) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 139271) (lf 1351717) (lf 1351717)) (lf 4228358177) (lf 999920078253867210) (lf 141304358887615))))) (node (node (node (node (node (lf 155655) (lf 140754602934462) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 10201653272) (lf 3020234789) (lf 3020234789)) (lf 11806195463340117327904) (lf 1810525)) (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 128655344124075) (lf 131951596797976) (lf 128655344124075) (lf 128655344124075)) (lf 8486466154191170060422) (lf 13208364209916567371814)) (node (node (lf 6641530511650192507012) (lf 3260753) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1532083) (lf 136354072559706) (lf 1532083) (lf 1532083)) (lf 14832738507) (lf 131407411962027)) (node (node (lf 2214830107) (lf 3375481) (lf 2214830107) (lf 2214830107)) (lf 67624059232283) (lf 12544200348022960848916) (lf 141303419363561))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 15503532199) (lf 15436144742) (lf 15503532199) (lf 15503532199)) (lf 15235326147) (lf 68725718556701)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (node (lf 846773498580123812) (lf 102266661453876) (lf 846773498580123812) (lf 846773498580123812)) (lf 110514274869385) (lf 1071984270166999206)) (node (node (lf 14429642899) (lf 3359067) (lf 14429642899) (lf 14429642899)) (node (lf 103915996881045) (lf 139654620758136) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 925773)) (node (node (lf 14832378013) (lf 3359103) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 188022327492630) (lf 1666398938913718322))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 12080783412) (lf 97318121824421) (lf 97318121824421)) (lf 97926090784102505085681668) (lf 1144036915261587614)) (node (node (lf 5570256915) (lf 3277119) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 8121098345)) (node (node (lf 119307280507029) (lf 3506533) (lf 119307280507029) (lf 119307280507029)) (lf 104465954128038) (lf 132505178595529) (lf 69826438324327)) (node (node (lf 14966595743) (lf 10201636888) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 136903762043093) (lf 140754200363192))) (node (node (node (lf 9887797121271134814212) (lf 3424537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 16107315312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687883331) (lf 15504007363)) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 126458065109076) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 136905372803273)) (node (node (lf 10404224882845128286226) (lf 3244399) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11511308765289616048152) (lf 14430150867) (lf 140203907735759)) (node (node (lf 88521290514576) (lf 15436128358) (lf 88521290514576) (lf 88521290514576)) (lf 11732696719070832476190) (lf 12765696388745191374922) (lf 8389369917)))) (node (node (node (node (lf 548883) (lf 17249059056) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969377509408) (lf 6241869853)) (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 98967321215016) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 13208364209366475784230)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 131956831289446) (lf 31339638579237) (lf 31339638579237)) (lf 990906280989769924) (lf 130857656139946)) (node (node (lf 2214830101) (lf 3473785) (lf 2214830101) (lf 2214830101)) (lf 94905178115550791936065562) (lf 119311307415701) (lf 141303419314353))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 16107233392) (lf 26940786663461) (lf 26940786663461)) (lf 14161633475) (lf 121510263619740)) (node (node (lf 1319057) (lf 3391797) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 119310502125705) (lf 1071983720075411622)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 16040714439) (lf 1024077)) (node (node (lf 8117414157133615939732) (lf 3473791) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124061) (lf 122610110882003) (lf 15168323762))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 13422960712) (lf 97318121824393) (lf 97318121824393)) (lf 7822338331541218279556) (lf 193520221159456)) (node (node (lf 14161191059) (lf 3408193) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 139650460008506) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 8121032745)) (node (node (lf 119307280490633) (lf 3424615) (lf 119307280490633) (lf 119307280490633)) (lf 104465551376534) (lf 1080978823225868432) (lf 69826438324271)) (node (node (lf 12819095703) (lf 12080685108) (lf 12819095703) (lf 12819095703)) (lf 103916332548268) (lf 136903762043033) (lf 1153058409375531192))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 1187964) (lf 32438747504683) (lf 32438747504683)) (lf 113812943986883) (lf 7047241765)) (node (node (lf 83417800140907063963435012) (lf 3408201) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 14228095060) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1679437) (lf 1117024664621465800)) (node (node (lf 120407194837147) (lf 3375473) (lf 120407194837147) (lf 120407194837147)) (lf 12416524441) (lf 14698602707) (lf 131407411994799)) (node (node (lf 2885984291) (lf 16107217008) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 12765696388194831515674) (lf 210015244730478)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 13422878792) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 68725718605901)) (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 368677) (lf 117659019165736) (lf 368677) (lf 368677)) (lf 12101532530700077023300) (lf 131407277777095)) (node (node (lf 10256777027746147745798) (lf 3490133) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339638464533) (lf 131957099724906) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 925803)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 990910679573217428) (lf 1153054011731607728))) (node (node (node (lf 188423) (lf 3326217) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 1106044) (lf 57727649128485) (lf 57727649128485)) (lf 4899512387) (lf 140202699612367)) (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 114912455598217) (lf 7047274569)) (node (node (lf 31338296188951) (lf 3473761) (lf 31338296188951) (lf 31338296188951)) (lf 12416606375) (lf 5436465225) (lf 62129856929895)) (node (node (lf 4228128799) (lf 1105925) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 118211661586583) (lf 25233924152))) (node (node (node (lf 237585) (lf 3277077) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 14362484822) (lf 128105521160357) (lf 128105521160357)) (lf 954875284611965060) (lf 843875)) (node (node (lf 12013756563) (lf 3522881) (lf 12013756563) (lf 12013756563)) (node (lf 3288719401) (lf 126457259802696) (lf 3288719401) (lf 3288719401)) (lf 12175328519692063703115) (lf 62129453998121)) (node (node (lf 7969822190145161576596) (lf 3391851) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639541) (lf 5704933443) (lf 110621361578709332567638062)) (node (node (lf 1318945) (lf 13422862408) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 136903761928345) (lf 8389615675))) (node (node (node (lf 1679517) (lf 3522845) (lf 1679517) (lf 1679517)) (node (lf 10994736881380318609451) (lf 98966247473176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127007486189767) (lf 860229)) (node (node (lf 117108257235091) (lf 3539273) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 128657222615126) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 1117024664621220008)) (node (node (lf 102815008776339) (lf 3506545) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 14698569875) (lf 140203773452463)) (node (node (lf 3422904355) (lf 1089660) (lf 3422904355) (lf 3422904355)) (lf 1144019321196232862) (lf 121510733439131) (lf 210015244632126)))) (node (node (node (node (lf 106662426886276) (lf 3260675) (lf 106662426886276) (lf 106662426886276)) (node (lf 10846892702916925472774) (lf 14362402902) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 97322144410151951708749891) (lf 6241820701)) (node (node (lf 1695919) (lf 3457327) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077006856) (lf 131407143526567)) (node (node (lf 10671562903) (lf 3424599) (lf 10671562903) (lf 10671562903)) (node (lf 11363446580124630417428) (lf 136355548954736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448523) (lf 876589)) (node (node (lf 12684861595) (lf 3441021) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 1761367) (lf 1007667))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 10201735192) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 46734412161093) (lf 1144036915530088654)) (node (node (lf 1812127763) (lf 3440955) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 62129454243881)) (node (node (lf 10330428896601853558792) (lf 3375461) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819259559) (lf 7583965261) (lf 62129856897103)) (node (node (lf 10551816850933027127318) (lf 1187845) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 4094074909) (lf 972895731106496662) (lf 141303956185273))) (node (node (node (lf 368645) (lf 3277079) (lf 368645) (lf 368645)) (node (lf 6789194545579406164104) (lf 15436226662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 7181492323)) (node (node (lf 29138736029715) (lf 3490115) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583703085) (lf 13422788680) (lf 7583703085) (lf 7583703085)) (lf 129206375243971) (lf 132506789404841)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (lf 3825541145) (lf 5839151123) (lf 132507192090799)) (node (node (lf 2214830105) (lf 14362386518) (lf 2214830105) (lf 2214830105)) (lf 8523341871) (lf 1117012018962432152) (lf 8255266907))) (node (node (node (lf 385041) (lf 3522851) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 117657945423896) (lf 129205167055019) (lf 129205167055019)) (lf 127008023044291) (lf 1892455)) (node (node (lf 99516339658901) (lf 3260747) (lf 99516339658901) (lf 99516339658901)) (node (lf 11289668610479358230546) (lf 139652339056726) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 630853) (lf 7181262891)) (node (node (lf 837756402579759250) (lf 3473779) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 51132995510293) (lf 1974385)) (node (node (lf 29139809902627) (lf 1187847) (lf 29139809902627) (lf 29139809902627)) (lf 4228325409) (lf 999920078253867162) (lf 141304358756543))))) (node (node (node (node (node (lf 286727) (lf 140203706269886) (lf 286727) (lf 286727)) (node (lf 3557105701) (lf 11274616839) (lf 3557105701) (lf 3557105701)) (lf 1441185969646010416) (lf 6241869909)) (node (node (lf 647199) (lf 3326247) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (lf 8486466157489772093574) (lf 108202919607636519910162470)) (node (node (lf 7822122132367603810436) (lf 3342673) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466515) (lf 14630748250) (lf 1466515) (lf 1466515)) (lf 14027432133) (lf 131407411765419)) (node (node (lf 1946378261) (lf 3408249) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665770) (lf 1531274456545656852) (lf 141303419363537))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 15503581351) (lf 15704342535) (lf 15503581351) (lf 15503581351)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 401425) (lf 3227955) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 119311039013063) (lf 8781695141208057757862)) (node (node (lf 14429708439) (lf 3391835) (lf 14429708439) (lf 14429708439)) (node (lf 6936804533563976614036) (lf 17046683772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14966972619) (lf 925741)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 1540278906820018198) (lf 1859795))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 12482723857) (lf 92919941079177) (lf 92919941079177)) (lf 117111478853827) (lf 6241787937)) (node (node (lf 10134659219) (lf 3309887) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 7584161865)) (node (node (lf 119307817394327) (lf 3539301) (lf 119307817394327) (lf 119307817394327)) (lf 104465954128022) (lf 132505178579145) (lf 61030076833871)) (node (node (lf 10671579287) (lf 11274616837) (lf 10671579287) (lf 10671579287)) (lf 95509714816837451367415836) (lf 119311441764505) (lf 140754200232120))) (node (node (node (lf 1286289) (lf 3473689) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 16643981329) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687948871) (lf 15772442819)) (node (node (lf 46731190542357) (lf 3227975) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849705) (lf 128657088397396) (lf 132503030849705) (lf 132503030849705)) (lf 129207314768067) (lf 136905372803241)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 14698586323) (lf 140203907735727)) (node (node (lf 88521290481808) (lf 15704342533) (lf 88521290481808) (lf 88521290481808)) (lf 12819325103) (lf 12765561280206010400794) (lf 1711436586065559612)))) (node (node (node (node (lf 548899) (lf 17249009904) (lf 548899) (lf 548899)) (node (lf 94569275629700) (lf 12482723847) (lf 94569275629700) (lf 94569275629700)) (lf 1441184869865881632) (lf 51133398294605)) (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 40136939708425) (lf 131407277777123)) (node (node (lf 47830433718291) (lf 3391829) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661834789) (lf 136354877866086) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 130857655943338)) (node (node (lf 4093911069) (lf 3506553) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 121510330671253) (lf 1153054011731804368))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 16643981319) (lf 31338833174565) (lf 31338833174565)) (lf 15235375299) (lf 122610245099727)) (node (node (lf 1450129) (lf 3424565) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (lf 128106595147913) (lf 1908841)) (node (node (lf 13745439023113) (lf 3375457) (lf 13745439023113) (lf 13745439023113)) (lf 846776247694688404) (lf 16040845519) (lf 1024045)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 119311441748167) (lf 2039929))) (node (node (node (lf 6198790635083801870468) (lf 3178773) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 14227767313) (lf 128105521160359) (lf 128105521160359)) (lf 918844288368394372) (lf 23622975520)) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 116561655005256) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 7047028777)) (node (node (lf 119309428007061) (lf 3457383) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 1728595) (lf 69826438291535)) (node (node (lf 14966579351) (lf 12482723845) (lf 14966579351) (lf 14966579351)) (lf 103916332548252) (lf 136903762026697) (lf 8523849851))) (node (node (node (lf 1417349) (lf 3195163) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 17046683665) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 811077)) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026295952) (lf 139652204838996) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 5436448843) (lf 1117024664621465768)) (node (node (lf 102814874558611) (lf 3441009) (lf 102814874558611) (lf 102814874558611)) (lf 16711622825) (lf 14430134467) (lf 140203773485263)) (node (node (lf 3422855203) (lf 16643981317) (lf 3422855203) (lf 3422855203)) (lf 140200551866527) (lf 122610379350227) (lf 1720444884832075838)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 14227767303) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 499757) (lf 119858042454056) (lf 499757) (lf 499757)) (lf 12101424440460528091144) (lf 131407277777063)) (node (node (lf 10256777031044682629126) (lf 3539285) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538661720085) (lf 136355146301546) (lf 33538661720085) (lf 33538661720085)) (lf 5302214727) (lf 8389533803)) (node (node (lf 6241624093) (lf 3375485) (lf 6241624093) (lf 6241624093)) (lf 105015911276699) (lf 972894631594852500) (lf 1153054011328954544))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 17046683655) (lf 57727649128457) (lf 57727649128457)) (lf 46734412128323) (lf 140202699612319)) (node (node (lf 1812111379) (lf 3178809) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 12080611380) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 7047274537)) (node (node (lf 31338296188949) (lf 3490145) (lf 31338296188949) (lf 31338296188949)) (lf 12819308711) (lf 7583965263) (lf 69826572574827)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 122609976533143) (lf 206716307046456))) (node (node (node (lf 368657) (lf 3162391) (lf 368657) (lf 368657)) (node (lf 128104447385737) (lf 14630469649) (lf 128104447385737) (lf 128104447385737)) (lf 1630279) (lf 876643)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 128656283091016) (lf 62125695688745) (lf 62125695688745)) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 7969822186296669536392) (lf 3178861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 5704933395) (lf 132507192090855)) (node (node (lf 2214846489) (lf 14227767301) (lf 2214846489) (lf 2214846489)) (lf 4228341807) (lf 1117012018962530504) (lf 8523833451))) (node (node (node (lf 1679533) (lf 3408159) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 127008023060679) (lf 860197)) (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 131955757547606) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 1925227)) (node (node (lf 120407194820755) (lf 3359091) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 6644129827) (lf 17046683653) (lf 6644129827) (lf 6644129827)) (lf 4228358201) (lf 121510733373595) (lf 1720444884832075838)))) (node (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 10847144907794660253702) (lf 14630469639) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 13356277955) (lf 8389369933)) (node (node (lf 927837191354318982) (lf 3178801) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 127008828350631)) (node (node (lf 118208171548823) (lf 3473751) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464594523139899412) (lf 16107143280) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 8389484621)) (node (node (lf 14832345243) (lf 3473789) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 47834326425623) (lf 811091))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 11274616849) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5167980613) (lf 1004422578034032798)) (node (node (lf 3422740499) (lf 3522875) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 66527500755017)) (node (node (lf 10330428900450345598984) (lf 3391845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819259543) (lf 7583965257) (lf 62129856897071)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 8389107765) (lf 999917878962077846) (lf 141303956054201))) (node (node (node (lf 368669) (lf 3326231) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 15704342545) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151028807) (lf 6913024067)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (node (lf 7583703081) (lf 139651399532616) (lf 7583703081) (lf 7583703081)) (lf 129207314784459) (lf 136904835915977)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 6107586627) (lf 140203907735783)) (node (node (lf 2214830105) (lf 14630469637) (lf 2214830105) (lf 2214830105)) (lf 8523341855) (lf 1117012018828214424) (lf 8255266875))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (node (lf 102266259734699) (lf 119856968712216) (lf 102266259734699) (lf 102266259734699)) (lf 127008023109831) (lf 61029808365639)) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482931) (lf 126458467762266) (lf 1482931) (lf 1482931)) (lf 761933) (lf 61030076801099)) (node (node (lf 981871590655615122) (lf 3506547) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399003) (lf 1531274456545771588) (lf 7584211025)) (node (node (lf 2751766563) (lf 1105937) (lf 2751766563) (lf 2751766563)) (lf 4228259873) (lf 999920078253801626) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25246648bf90d62326c4eb85cf13a611843448c9d8f3e168264dc61b193a311a60ccb43122121be02d89bb000226cc465892f08160b640458845102e21bc64d816697f704340db81e318f2319460c8bfa999b1cec665c6550d0533263578215044a1bac4f189d3198f1184662c6550d112fee1a7802700420d4c1ae89cb138e2e9c11287c513c61abc37586e713a627ac230873b17f61262661cbeb13e53066632835306ba272c4e38ba70fe2272c4f9822513c6085460c4cc1988e275a60cc9ab104a253448e89a5105a24bc3f4805b00022034373864b17f2186c30589d702ce173c43789d3102e11844228c18997f195439d86b10d0930662d0879f18313196011802102822184432882d104a26944678c64997b08943524c4f804e00940108ba706d608543e286af18a208fc62789d2992f325c4e74b8f860a2e3a632c15d08121fc44fb89f318ca0ebc1f589ce9977009c01280210f8e1f0c1b786af0dca1b7c4e389eb13c60b7c32a82430cf632e6640888a98f3078c63c8cb186c232c265bc639196b1dcc4004cb388ee1a8a658c023004231fa657c225181931e602d81b7000226cc08b8859102e21bc0b281e3021a27bc63c83d506fe310c4e58353194932b63258cab8fda32a65f6892e994b0094011802102820c8464ccc8710c531e64f7805b036e00044d9811710b2205c437816702ca276c0f1810d193231e46524ca78596027a652c34f004e008c1a9835d1396271c64987c50b8a172437389d713a627ac3038ca38b0e14fc650c9110ca2327e412893298f33264013802306a60d744e589c7188631e44fb87fd13e62e7c1d7860b13ae161c64ec9150fce20a44d04c79804e008c63c89d70c0e1fc42c38b6f96de269264cc023004205044328825119e326264dc60b0c9532662048c97875e27ca64ac6d90f85324e1b587c69923321c4664c8f842a2e9a644c86910523222646c64f191714543f64c51804a008435786eb18a132264c787b4990f266c4564c858a7e27aa641c8ed1903266c49f4c7f8f6a31f60a0898f18f724e44344c79804e00842e2856517f216f435786eb08ae1fc44e98bc1135d30664dd89b318321a3263bcc690f6531d637287c298e7107c2c84c718e8a1a32637c825131131b644f8c6b932621b2634c9891316233a633c6eb17f131961d383bf075e272c4e78c6386020e7a630c99510dd2f3e02d8001179d317e62a88aa98bb1ed462dcbef0fe131662d0851b0fd9315e3a087ec98ab20b44d287f098a70c141a34c51847e271a623c0270046311a627c499138e31362308c4b844a278a624c98d129e1a12623c5510b0531162c189d698870bfc1b5834698830ebc3f34c3f904e223a61ec62f09ca180a61dc61b0b0d30e63af8802986f30c43da4c3588fa1702619c7b718631f9c617c987185b266c4cc4c2b904626643f34c298b8a1f225e9c36f17a5309e2e287c697a70894370834917a611f459a4c198e9e30625d7c02700462eba612c5650b79308e012802118432eac11f4c1f8c66170260ecc150631306e273860298331d4404548b5905622d2609cc13121d305e41689a50fdd30564568c13904630464c387b4981f1edc4c3899b115a0c72606c2ff06ce0d22605c8291229302629f849d11da208c49f867a980f160c4a189731225301648a8c03927222ca600c8ed17ff266c4874bfd8e7612745fdc7ef17da23aa5fcc3750f912fde18e8bf58cf62fce5c188b097e31fbc5f7c98517db269c4d24be58caa2f925f5c72313d52fa63418be7974626125f2c027004a19ec5ca87b697c718c42e04be18c161f9a5efc45f0d052f7632a867a97b723c44b9898c97b3273c3ea89f297af26944168bd5930a1ed25e9c9b5003e2f46183801c910b260c4424bcf82ca1f840b34bcd870e2f2e41688b8979326f44da83e907ce027a5e3c6db0ebe1aaa5e2c02500460c725e1c47717592eae5d5888e978312645dfc82911e52ef648e898b13552eee23b86a891cf260c4734bb98cba1e925dbc46109312ed62ac8bb388ce16825d8c4570d052ebe2a98582975b15942e185bc9757209c4c687b697531edc5c9cb9311592e9e17f836b06912e9617983b506312e8e4d389489743110433d4b9f8aca17142dd4b9d8a5a0b3c04f4b9b901220025ccc6570e012e5e4a489a711112e5649f8b939336261a4a7c973129d2e4606d8580971f0fac1cf4b8d87de18ec4034b8b8ad61eb25bdc83716f52e260d5839e970f0e7c0e885fc970b05ec2fe4b83904e250a5c0c79b16ff11042bf4b7d96de24625bdc72700c92de61f5880696ef0c141cf4b758cc61eb25b9c81500212dc6071858096df20b44864b6d905a24642d04b6b8d5e1f0a5b4c685042a0d325a8c01104122d425b3c30900392d96182839c96c721145b0c065102e20e25afc7350d092d7640980e316b720440084b598cce139c3884b578cce00725aac0eb16a700445a8c0651022264c41b4b4f9086264c4804b4d89ca18d42fd4b358f522cd25a5c4770b712d262708430968f00440458815132a21125a2c84501152d0e412899c968325dc4d38984967f1094210870a967b15bc2b8801c967704842de4b398d721eca59bc477166b08943544b338d8a1eca598c5690ad60072597c1010b2d2cb635c87b096572abc35c8ab296532ca458786b116392ca635986c51619) (ReplayFast.packedGroup 6 0x33b43e3413593de04d44e5805b13862fac2e9838497d733b409a89cb0f9227cc677880917d50e164eb89f3077e186c1c24c8599923212677c025004627cc40683bf19922fcc1904385804a008c1c24ced80b60dc44e14ceb877e2f82674c7f119cf2ef42d04ce59316247266ccb7d0b41320e4d3891897b32dbc3f641359906016c4e18377021a2f643e385d313ae311c489882702692f66641805b13860ddc08689bd136a007c66f87bb19b227dc6218ba707e608545e08bd900a605640ab81a103c933666418cdf021a33443f487f1134a20b449e8cd899bf016c4e1837719be27dc40489f313d61f24671c5d30baa275c4e98c470c36338629f890f104624c43244cdf80b6270c1bb810d19a21f242e989d7188e2dbc3f84c8f991e2f6266ec32b05460cb2641c9db00b6270c1bb85cd0f8e320c4fb88091985336e16f82429907276c02d89c306ee17343e387c9021a2e9c10a8c8298a32e8c49e4bd98d5e1b7c5ec8c5099071fa435780250042320c4e3823f1116208c49f8cd9901a332635786d9194b2fec4f14ca386ee17340808565173e05542ca863b034a07925eccbd913c5320e3f48c4f8dce2032460c84912ce231245cc65d0d72223e230868290d3159c3d6484d936a007c3ed87d90fae273c4ef89e706021eb45ab80fb02f60362410c8c10f61016e02d89ef06c2008c01087b5131e20a44348c789037009c0118c3a80bb022c410884c80b7043402e805a826b223c4788c4e80bb1e740128023004201744e58353063a320c456405b826a016c086881b1172332264bc3d50fe12ff61da83889173325c5fe8c43174e08541ae89c7044a278c4f983d5194a273c1d78c9b13ae173c4e98461194620b445c8949134a0e243f887a113ee1a2440486bb13d5328e013802111d6328a652c3d5004e00841f589f70fe2269441688eb121a311c4eb85cf13a61184651c6b509312ff65fe8c9786a6272a5fec34f0f922e9c5e0835d138d2f0635780270042319c37089d31782278a59ec949134e23aa40dc10d026a206c0f18b3c937726ec1904b3d804600840a08867104e223c4788c4f1679206e40d87bf03c60084011814110ca20944678861105a26945fe8c43068e272c1828ca50752273a5fec3d508121fc44fb83eb192d206e0f1881a97a71ea43864bc9911208fa40dc021004605044338827111e219441288cf10362cf64e58ca513770efc4f9481b804a00846218ba705fe0dac1ea82150f92102435783a7047e0ca412489c6826b04344ed881b17fa04d45e98bfd136a007c4dd85c50b920d4c4eb89d31396328c62182ff13ee1f6c3ec87d7167a273c4ef89e70f5a2f245ab862f09ca335e0bd86029907208c4318c7897fb1e743cd89b5004e00940118021003e078c0a0886310ca208c41288ad121e24cc18e85831396275c2b285c50b7a192c30285910b2a107c07d801c9037276c086881b026a2ff45e9ccd50b92274c1a7802700420d744e38bd30f8a278c35786e713d614fc5fd8c83093933561a787c697fb0d4c5fe89cb19a30f546214bfd937617144eb85c913a6328c4fb87bb069e0d4c1ae89cb138e2e9c17f8bd317fa278a651c027004620244f989eb0c36328a650cca10b0d32ee487899b12612ff6013802317fa27ac4f9861b0b0e24344878911105a208c41289a5126226743f786510fce1ccc29983a70f2609141944bfd804e008429f86bb17f926ee4de89b5003e0d4c1ae89cb138e310c5d38221167a16f42dd852b03a2027a40dc9db1376206a437c7a30b05206e08689db103621bc01180211976209c4338c7899771f0c35785650b7a115c013802111e2126465d89d298ff107c241481b93b6206c4ddc5c510df275c01380230042334240dc9db021a009c0118021103627dc4f981e30282218c4328823104a243c499886f173e30ec4eb486f8c62192c30589de903731fc0dd83d513b604344da89bb003e00044d983db07ba273c08b830518860d1c42d834d13960dbc40d8215138e211c437808b105a269466989e3167a16f434f87ac99a71d3c3f64c7f93b6009c011802118fe17144eb8cd183c605044318823121e161c30d89f2999f14fc3274c7f804e008c0108c7f13ee20244f989eb03c605044328867104a209c46788f1081a102416f83bf138e272c5fc8c670d5e274c65cc53f093932c61b587c898ff008c01087f1134a20b44308c7983c605025ecccb917f52f3e0bd83a4912720ac44948c1930e208c49f8bfa911b262c446486f804a008c0108889115608e41fc832090db074416583f4870b0c841bfcb430fcd016e0868023004206dc0f1837f00b621bc4f7405b979e21b440988c100b60d4c4e5805d988601744fb83eb17b101763e789f280b705743ce805d00b6009401180210282218c4328823104a22b4467831d1396310c1ea8409074e0e144e783c7171e1f3c4fb4c65980e2e821bfc1e306fe32c44f74bfb804e00945ee486f86c231fa1bfc1e3021a21bc1ea8c4306fe272a5a1cb43115d0dfe1ea815d06a632941d3837f16ee273a437cc7903c606dc0868c6517f627dc4378cc9869e009c010835306ba272c4e38ba7044a1f144f186af0dd6274c5e0ccc908c22f044a8486f98ca26f44da880913e627ac1a9835d1396271c5d38c43042a089411083f307d6278c04f89cf0a1e0ebc437882d1232)) (q (ReplayFast.packedGroup 6 0x1c0427984d09a73298438c8a6c9a6f252469ac82d130a1ec2699c0e50635052e0a585de9a63078c3274d2f84c21ccc696c2150d0934ae1aa82f307520c6268fcd1f14c134a637186a29a4f0044408871b1026349641b80649a4702c405787969a4318c452a4d1f8e2a299268ec79314c930de1df8355186d346e61787b49a3302c40578d178ebe1e4a68ac71914c1344e2a88d1181d21602687c6e306c62902686c35b0f69342e17b8b5b90262d6a684c4610b41341e4c78c0b0b0134161df87e69a0703a418d4d01897e293261ec56d187933fe0458753109624b44b447f387b61fca47bc99311ed0f3e210850308a50f361e78073079933f62b385fc99f70894132444d8a16113267cc50b08a533de3678ade99eb0d5c679c045028133c657e85c515dd33be6768ad50d9e2a62676c6b50d6e2a42671c5bb094e170266fc4750d4530962e38c2499ab1d7c3c74cc38db61a92651c215047d31363ec87f098970d543da4bb7972a1ec24ddc3d5068d22b641189310c950d964c387b0847b000411e89bb000208f41b288ac90431eac1a34365800220844ed836513ae311c4878823130e1ec4000810d181a089435989e29043000402d89c3021a2edc2e589d30d963034112882113c52ede000836513ae0434013802318962edc2de854f0b06243c4118987189a1ec25dbc9d308ae2edc626c6cb13a5312e11e834f00b6270c08689bd009a05640ab81a101e6312c2df81c503c9312e4da801f08de00721b2c23d000226ec11e800106ca22b2598c9ab104f31bc3d8436580b6270c59885d113a60d944ed8001021a30344138c4a976f009c0108c4c91e325cc4784b31800208f459888ac904f2edc35f882696630d3c02d89c3021a26f44da801f02022cc40aa85970b2a06942858079190b0834611c2ff06590d9661183651395313624c882791e2209c4c687b0984708f41aa800086cb043402d89c30b8e15942de823d069e007c08081570b2e1654026836493770d7c4e348ad86aa272a11ec001047a272c01280230f6a261c41188ad1375302636e879297ef0c045ba493f909a311a1b2c41f0a16113a11ec365047a000402d89c3127e1ed44c3898d1046209c48788f1188e275c2e889d3176e278c000810d05fe0d2410a8225138e1b5c6114bc18e32279a5dbc02700421afc5db493f80b6270c4ed85c713ae00043da89871046243c40d89f291e70abc20648b797fe261a426c91510531ecc414898e86cb08f4000805b1386043417f834707aa0d944ed87b5130e26244118825121e233c62389d70202055419581d5074e10221b2c10d05fe0d241a382cb00020d944eb8c13137a26d401380230b062ebc2a789df0b7a16ec319852b013d0d9602d89c3021a04041b28157048e0cb21b2c05b138604344de89b5003e04042b281570b2e16f42528052847b016c1b489c2826b0854352400180b6270c4f78135069e00043e288f30f8d00064f78001026a1e640138025004208f44e58351138e0d9435786eb0dce274c60489ea86cb04344f78001026a0d3c11e89cb06a2271c3cd805b13860d944ed87c90baa22dc67789d313ee24343ed882d139e246418285a1189a0d2211ec9ef026a0d3c02d89c3021a26f44da801f19861eec11e884d13b6310c5d38bc119bd213608689ef000204d41a78cc30f7608f44e986af0f36009c0118021109a275c6428582847b1abc012802118ce1b9467989c713d624fc16f882311162e9c10a823c826b00044f7805b138604d45fb88f3191f0dc43e34c4586ee1f1a5fbc79d0f36009c012802317ee272c18e88b310521f0c48a8c4497ef0ddc3e2413580021e743cc8027004a008c09a86af191e2fdc4e54c8f93de00043cc813519461ef43dd879b00b6270c08689bd136a009c011801f191e160c4eb810102ae014c1288ba699471abc01380251287244c41389430cf5213600089ef00b6270c08689bd1946159442689f6826b00043ce879b13de016c4e18027004a008c09a8cc313960c744598829122a1f24622c5d31889330e4f780010f36016c4e1810d004e008c3e485d30baa17344eb89d313b6160c486882d1232269445b89f719a21f5c4f385a10fea115c230873313c6330633186a2916f016c4e189ef0b9a276c40489f319c627aa09acced13dd00064f781350002016c4e188b711e6335265cc689193708541a448f38d5e009c01085d30baa17344eb89d313b6321462348b7869e1f12000c13513de000445b8351138e1b9c66148b7869e016c4e1836513b61f242e989d713e60efc64d438597da265a1b2c05b138604562e687c88003272c09a89ef00020d3c1c287bb0d5e016c4e1810d137a26d40128021003e310c5d38215022a27ac1b289c705be08f44458823121e24fc679805302ae040466043658f762f0208ac6e719e100064f78135069e272c1c286af00b604340128021000226cc08a8c43174e215c10a8813116e0d941158cf113d60b7c11e888b1122208c414893f11e633cc4e989eb004e008465c4cf38d5e1b7c6524cf18f76016c4e1810d137a26d400f86e519bf014c0ac81570342070c0f2438580b6270c3e485cd19be276a09ac9ef026a016c4e1838513b60dc401380210f8a1abc3e385d519de274c642c90f1226208c41388ed1286321424e4cef8ba633025f5c75917350e1602d89c30b9a) (ReplayFast.packedGroup 6 0x247a74dc0b10156280404884c3098a111c2444e9997de1fb2740ce810fe13a5e3b48e269d2b378c3f64e938e16389a748ca3d1c9e2912747c15314793a3605880af0e321e4c3ab8a609d17310461787b29d131ccc3f74e8787aa0d12742c73b14c937ce1ea83db1be53a0e2ac8d089d032fbc3d948299052168273fc4c70e1525c64b989709cfb118429f84949cf70c043d64e798f6239de45b857e9ceb1564739c4611b3a38f42d04c038aca16e248ac91518060c6a738c73b08c2339c3f64e6f8f62243e4c3899b121e2dfa68fc75f0ed2347a423c84701152fa65f487b09cdb30bc3d84e6b80ce01ac3154e69811621244b3885d02252d9e5b3827e9ccf14fc732c1e30ca1398e6e08a689cc30bfc3d64e5f9952192a72ec1e30c96327c3dc4d8b86c6362c5204e5b927224da2fac3eb0be939662b28b4a9caf006c0bd8d849b5312f452648239402270438287ad1ca62d9a2fac8231c0a17d46d48e518eb2201a6d4cb65011e01a4140482d89d21c2a2fac8231c0a023c0348807060a0e741cf85f51b5239443d645f58bea05ec41687ac9cab346c6824e538f56139c301839b16b1208e034806710460c041e9482380d2019c41183d29293388c536482d8122023c50089c11b8e2d5c3bb482380ce01ac316862b0ace29b41d38e050c0a201c3d687331ca629a4407875f0eb229843e887e7132e266441688231292261c6b38a5d0ca60d1410a86b30d09394e048808f140227044048c4306d60d1434e87770e0a2d5c06783a49ca31c141404e4f815a02ac1bb85d31c49393608685a89c971ea43854e478a9e1eb2722c79b0b4938de2b487ac9c0b29b47028e2298831f546204e059c6e39144048a690c0a38146e08a3d011a024431f85f31baa1fe43fe8e4714da01a4033834f06d21ed452283d3130e2e3c4118a49133239263ea8d049c8f29b452a8dc1147a01a40338e47130a261c4168823123226647248a4507a634145c787d51491392617f8101068e0cac08683a70b4a1e6c3f34e47816202bc6b587929c8b38dc721ca6d1bfb37f4720c7591a2938fe1f588029c7b320c4974e3b8dd2290271ccd9b1bf938de7028091011a191271ac73b0fd938ce3bc870a9c4b04040ad4e059baa38945348e071c0938c61c287e69c0b381471287b514d138167168a651c0a29b47128a710f9e02c405789a5930a20b44d287ed0e6638be40587949b5f02c405586af0d9636ba716c72314d938ae39d86b91c532cc43f64e259c0a29c45368dd50c0a171470c8a3d1c4a1f243e388251019389e38a8a60904b1f3c37386e514822934022835d03c6192c4978931126620b44118825134a266443287f10fce04fc1ea83bf021a310c5224e259c0a29c453687cf0c0a0244046806900ce0dac1e98a45077e1f9c4cb882d134a1fc41ea83db14920c1432185f3073d388e3918a649c43192c70fc7e71c3b30b44984e1b901a1f0a70cc0ad0156048470bc37102b1385639a8e138cba1a0a708cdc11479383e3bf86489c1b0f544014e0b88ae366a6ffc0db1bfd382607d832e9c0f02b4055834f06c228f409085c702b13816033806b0c6218aa701c121184938061fd864a9bff10cc2cb4dfd816202bc3ca4dfb9ba61eb26fcc2070cf537de38283a4988b17346224df5934a20b44c28d6e9be72ddc5244df1816202bc3c94def99f629026cbc7d71b2d37b63688d9d193e1ec26f5c0b1015637a623b86df0b92130a6f3c5c90f913796074831c9bc726ac6f0c98b1299377e103831917e62e82609cc130b013776331870a9bb7048451e4dd9824205626ebc3610f69375603580670c59374e00d86689ba3246c4cd89789b9f0dac5224dcd82320362456c8ad121d372e2a8846116fb11042d08b7d0afd204e05880ab0122280403589c10912114c25f4811802220444098dc9906e1c740324dc794022704332801c9b6312f46d84dc5815a02ac1a783611b87056451e4dc186c2078c3da864b193f327c4c44dbf874e1f9a66cccd91b1d36f610383209b770b7c1204db9923220b4497864a9b6f03a46c78db5921e208c6d9c9311aa936c62208a4c9b5f13145264dad990626126d5c6d70f6d36a6046806701ae05fa414c8291241369e1b4815a9b4b054c19c815a9b4710bc2744da1821a310a6cfc5510afd367629f86489b371ccc3414d99815e02ac1b78cfa9b2f1cdc3f64d9586de0d226c9c6cb176e2e826c8c3750f89363e2a885809b1b07643274d8b815e02ac1a78cfa96831e945a087b69a0302c405586af0d9e34026c4c1e3199d361e302864a9b0b13ac3014d8387b61fc26c0c3db1aff078c2044d7d86c21eda6bdc6690f5935e64d888d5881220ae41588d49aef1d143414d7583c601141ae81409ae707ec6114d7183c604ea6aec36b1ab934f605780ab1a7935be35987b09adb11843444d498d5e1b146a44d6b8d5e1ec26b4c7450d09359e1a787b49acb1b343d84d63845a101a6b0c43508b212626afc55b16b5357617f83289ab7077c3254d598c0a355e21985989aab078c3254d538b0e160c6a8c61d1a9f15542ab8b529a9b036c6114d4b860600726a4cd1914c9351e36c8d189a8b0774072813a9a870f541a64d418022220c40ac99510292dce0f1840e902f205c21d8b729a7f07845b1cb6301150a4e149828d081d34f61b782669a771d143eb87ec8e03))) (q (q (ReplayFast.packedGroup 6 0x422175c0af05d50bbe05782ee83cf02b40f3404f8076013a0f4c0ad03d1014601d8050973b01045ce4129807a04a2085c02b02150bb605782ec83cb02b40f24229807e08a2229c02f08a5113e017844e88ab00bc22a4f5f805a084a107c02d041d084601682109e4700ac7914e058a0638121e7c02f079d3d761828ef29eb7078c1a984089eb306ac3168f5780ee0f4a5dcc4e50bf525e64cd897917713d56272870a8a471e442918796904f1b2c4134f5389ca198c3b5870a9313262c4c48d6e9ea313942984f4f9952193a7a6c04d02b525565eb8b66915f262c45748459336255241cc7cf1e821d2c0458845132a20e4390871f00c93d2e0e5839e9e9315645704f47832a1f9a421c8430115384e2308e129e8b14cc3274f4383aa19427a0c6211e7f0f143f34f3d81ca0f1418d4f3b832a0c6a79cc5250e1520fe032892d107d3cde2ac85a09e6b182c5714f338fce3cc6616891a9e5f109c38548c19182022a40ac81500212f4e5e9839c9e5b0194222883b11c3260c4704f2b88ee3302794c27d07393c9e06d831a9e4b1bac3e247cb8dd617543e54f1d8dd63c72791c0c903360422790c04d02a13c7e299845709853c762ea87c89e370a6c1ce4f198e66201a78bc9190f613c5616283a49e271c645734f118dd617243e54f0f8a822d3e5a7808a9d4f0c247534f0d8c62201a785c56d0f593c262198f0788ae14cc25e4f058dd6379a781c6eb0f913c065748eff8e462bb277ec4e308613bee2ac8ae29c8b151c3c94919930a269c48c8989131626ac72287ec9df3198c3864ef7858a1c326fdc0d71bf53bd63918ae89de708941a24ef18d7e11843d88eef9b5a16a2760c99d1266188476087e69ddb1e743d08ead0fdd3bae240851f0a5a1e4a60ec79d18393ba63038dc09dcf193c28985a090430dc4090882102b212bc77387c6904306840f281c5038620842dd4ee78b7a16fc3d5834706921ff44364ee583a20fd2771c6b30f662f9c3444ee1865a0ca40d381069dbf0ebc5624edd8dce364276dc9790f49329e01f8ca69db30fac75b4ed78ece3b561f688029da700ac017859696ff154c5bf4c758b9231d2768c207088224da767c3f310093b3616087909d970b043ca4ec98aca17142ca4ec787e618ec4024ec59462027a735c1cd0b8139062fe85ff085a13aa71cc6550cae2c2a421c9931085381621084ea9bab2c142e78ad29ba31e946e885a09a9300ac0178598906f29b441b8e229333203c40048379a92297441b8a7114da208c5348e050c0a1d7c40087b1130e266c4cc8ea89a93297441b8a7110463524534483794da1f3c4118a6914ba02844de86051baa1ec44c389891336262c4cc893313561f9c324864b16ce1fc40c782970e461c643968c8b057201943a9883712c3264c4b04dd594da29a435786c51d1a299269acd6f16db2db44c2494d9a6a24624a1c2f3063124de4a1857e923b0fac1a64825825a363a411ce2d14ca37544118e5314ba181441285d30b9e28f45268461123a1abc3dd86551aaa24cc4c5894d1c7124762308a6d1c8229c43e781e30c9624cc49889371316266c49c891d133226bc2d48d050fe204346688a449c8302c405788090f2d20967168a651cd6375472988231c0a18144124b5790121f0a412ca6d0b3a2d5c52e86551d86293423088251c821a0a761c6e51d3539064a6898b13562d9c5388e4117352d9e3e787ec96af297435786b51d8520963998a5d016202bc3c98733173629c43a28a610ace023c03489c114022d9c3728b9b14e2159c4e08a0100d62d5c333844f0b2e03d44128a3c9d873a6c5264da9816202ac22b84611b513afe1ea834a9d6f0c141a64e539a72198c7358e0500ce01ac31685670f5a2f4427386031ca63ada488c98b12213ae6273870a9283262c4a0486593162192756cebf1359396638486029a2f262c48888af06361e8c2c0482394da29544118a691cd615b470280671382280403586050c5a17145cf85b91c32049468b8a711d5a04142cb841f17a21eb42278dc716ae128c53087c90fa23962756ce6b14aa15b4702882314d216e4046806713822804048806b19260bfc2fa87ad02fa2d5c2158d849a2f29b43e787e90b8a38642b68067138228040488ead1cb21f1c3e4880d0dca345a72cca5d00ce27041b5836f148a04145208d050b2e2674219898b128237e632a86b71bf1345e2418c7f0856165c730810491df262c477482394aa019c0358d171045381e2e18e589a2f381c31648239a2e208c3d7880a9b37115c6cd4eb5811e01a44e08a011d7137ce3c2870a9047345c5388a6d0f9e38b45328e6b0ada381405880af011e024430287b5130e26244cd898b133226ac3f38ec3074e1e543bd87330fde0f546208df314923ad4411839c9d8702c405787950eae3452760c18f0c952d9e3d6870b0e1a139c5b34ebf929e1a0a68bca6d1c5a29947208e0514da345c3d889871336266430288011d5331047544d179c5a299405880af0d5e1acc68b8a5c9d7b1f5c3f74ebb8e120e9275ccb5705013ade04680671d652f464e08a0117a13ad60468067060a3ace183817c9d631da44004eaf860a1eb26cdcd9b0e153ab64e08a0108fa0072755c4410b0d352e4e08a011a961eb2754c5f514913a9e067839e9d4b081c18e4ea38fb238a2750c4611d3f16843418e9d929e) (ReplayFast.packedGroup 6 0x4022817cd9d150940b62e68c8ea057158440c502987b60d7c74050278cf62d1427e8b60a04b211c42d811692bf1cc4032895ea0470f8c3f850218b8a1f0a80fca5b14462d8a80ec0452037078c09f50199902321c33d8dff0639405e2b285c7202b04842dd50138abe2372808c219042e2d1a807c1e10c95403674c87b2a0171824804c5390c91401e16f8406a00b04841a343b18762400e1018318a0030b7c4c94fff85be1e0a7fecb150a7e2b5a7fdce5b0c9132ae39d8cab1b393fe65de87ec9fef03a430385809feb1fc47ad8ff3905626c27f8c53516c53fbe16f8351080d21c618d83891eb610240c280b70362059c077885310e13fb642e81129fd719743a288dd1fd326a43f64fe785ae1e0a7f2cb450e362d827f1c3e307c22d8a7f0c7a9068d3f7e4d38b9318953f76096864a9fb71b643e24fd98ba6323a7ebc16316a53f56429883a9fa714fc24d4fd18b9e3f3e36f87c29f9b02a4052864e9f971f845834a5994b2006400b89249f93215c0894fc78baa323a7e2c2f311b93f0e38a8b1e9f633ec40b24fc186e21f127dfc8dd13513ee632d86590caa00e42bf8d8f0882038c7dc4fbd85e61e9445a89a69f7700e428b8fb988d600444744fb78c323ed6221857e9f6719545794c5f87b6317c4d34fb198c22d127d7cb4510a203b27d6c5590b493eae3258c8d0c322d8a7d4c35f06aa2a324d3c3a9134d3e9e3ed87d915813e9613c870e9f47182c5824fa18c7218ec00c4f9f8a4214ac2614f9d8a7a14dc5b14f9b896212dc3c94f998e3225ca7cbc1cb02fd3e561b1804504853e4e3058b089f231b345514f8f8e322c5a7c6c5270e153e2e36d86a29f131f543e88ac49f0f1b3472e4f858a56149c2184f83808200f42de4f818e2e2a127bfc52b09113df63e987d1160135a632e8d689ef7182c5804f79839605f27bbc71916353dd6391871916293dce29f804509353dc629787791edf02643224641805a00ac196463d8c82026c31e4f6d812e024c3224f6b8faa1f3c5664f698ad23d9e33387ac9ecb073c0944f63888e12f276dc6650d453336107833080a702ac0294be59aaa29da51cc667003928d6518862b0b2128c62cb81a90b2128b61818b8a94530244046863e944b04941a34a218fa61f545604a1d85321c3250cc60b124927fe18189fe942b00f401f834a942301d40be4a0d808200fc3564a0986e229d2502c207174928062f8870a93ff03ec4fac32d06562786151820e9383159c27384df0be2113c2c849b98b9e26d636f87c8934f0bcc1a8899b840e0c624cac4e70861264e0f1835d081d262e3588ccc93071acc5f2401d93da00724c0c9dd130125fe4ec897e92fb27d44be497b93e225ea4bbc9f912ed25ce4f4897292cf27544b34959939a256249cc9c5127124b64f2892c92572724495492793a2249a492c9e11249027e4e0809e92432704490490b937e242a01dc029007500c64db80309193007c4644213805a084a029c02900a5013e014804e80a300a4028404981460122023c0a3008d012e051804a809300cc02440478066011a025c0330095027e4dc809e8033006404f4017802e027a00eca2d0039260650e801c92ff286400e497d946a00724bdca31003925de51c801c92e728a400e4967942a00724acca0d003924e6502801c925b289400e492b94120072493ca1100392496510801c9243280400e490b93fe007204ac0950039024e049801c8083010400e403f807e007201dc03b003900c6018801c919326d400e4097812e007201ec03d00390196464806480232324008485f9192217a443c8c9110d20d64648834811724b4045483d92ce20f240fc967103d20764b3881c920b259c48248fd92ce23f243cc98310f1212e4c1884a9033260c40c48819306220242dc98310b5214e4c188529067260c4194909932a256247cc99511f1225e4ca889690a3265442848959326225242bc99310ad22764c5889c91bb266c76d441d9336107246dc99b124d22ee4cd88ba90fb269c43e4875934e21d2424c9a71091235e4d3892483f3235c0fc41bd91ae06f20ccc8d7033122fe46b88be90d7235c4354877927221da46cc939125522a649c8920857725cc15d47a593021e92453c97f0f4922764bd87a490fb25dc3d2487b92fa1e922b1c90b0ac521e64848562883b236c20e487791ba107243ac8d908390bf645482fc9097229c17e42bb913a0aea0fcc87d03f1212643d81f8837b21e40de484190ee06f20ccc8750331022e425808a907b212404540659082019241dc83b00c9207e41e80648023207c008481d903a004240cc8190021377e3678dde9dd701047754dfb81aa37ea72bc5751cad3b8e32a8ee29d87173c7614d4586a635123f9c7db0fe522e639a88b898e3197463847cb86f21f2a170c0a705c103be01180ee81e3008c078420b804a082a08bc035022d044e01a8112843b00dc10e421f806e087a234c03908d111ae01c846a888b009c222404980420122023c021008d150605485408097008402540ed804603b27b0c7cf0fdd084e14d82129c33173470c4c7f808231fa226c02f089936663708d9899f300bc67c448980821222240c041090112160208484890f010424344838082120a228c02f08a1014e01d80528a9b02c42a64549816215222a5c0b10a9504160158104820f00ac08341098056)) (q (ReplayFast.packedGroup 6 0x424c1be8f6b1572411c54690b5215e26ac4d489ad136221944778ce51bc225c4827861f0c4204e20dec3b705160e1a09cc82b1552290c50589cb1fb229d485e87c50f8e1abc2e285cf15562a9c02290e30e5e2d8441d885321ca3f9c5a2811103b206f409c90c301e13f9e35790e9156614fc3a18fe6a1d31abc36c8aaf08c21d4466550e587c60f845a250e38a6a117424d50bd869e42ee1ed9042a16b04f485789ab18de42d285cc3630f6942d655a8d65151942be09e909306fa3dac6c18ab8a12f03e40d6504f985a3102824c5010a91411e1ed90ad092d410e1d78d7e979b291400b801912b1125e30d8c40883741bc220872d03fe353c2bf413da12604f420d8aa3217a2bbc24b8aa31f2642ea20dc13d06fa424c7b58bcd06a2106a79ac61b1e69106e09e909306fa3dac20d8bcd952e0f6c37f441b827a0df48498f6b07b61bfc20d85771799346e2b2859696d706940ad441b88361bfc8588ae28dff182c857441b88362b8c30590ba88370bcc1da861b1c9226744cb89a1115e235c5f68e5b178a250c82783b1063607f40718b6b0aa61fb42f2889d0a321bfc20d8d1b13f7134c47f806513f6004268dc4ef0c912dae071861b1c92268472d899717da267448883e107c6287c52b9096827b42e48218aa315de04f424bc35906ae346c592413da172410c5778567154629bc4fb85e105e6424c1da837d1ed6125c8249059164a281445888ab116622d45c188f1179631ec4d18389070e3924145861f103e21cc7e78fd915162dac2e78adf008a04fc09e81d9208d3f3e0db80bd02cd346e7ec8a8a8dfb346c7244497a172410c5519093216a2bbc551856720b22c942f083b506fa3dac7248f410c3e1bf445888b3170623c463d872f15de29bc51b89f716c23f645458b6b19e2173c56f80451f9e0f5c5a2853508ba125c33a849a9f9f06ec0da813e892f14d422e849696d718142ca85911f9e036c2198adf008a33d43238b6b09393f3e2c884331f9e37e458950c18caa1adc33d46fd8c0a29bc51b89f705e6250c1d8831b03fa20fc06d889b1d9216542cc8afd0ba6173c2198a8b15be0374863855b08b21bf4860838d117a33942d050c18372430237ec2b104e61bec37e8877114d41661da8ba8993332640a04c15982a0c6a821d0b90bc20bcc84983b506fa3dac1ed9043152628fc4e390e3069e1fc44d589a9115e31bc61688bb1c923d041c483870c3e0a2c41d885321ca2a7c82c90e78ba61f1a872c35b0f62439c07790e4a1cf02dc872c677063d438e4e38a3f05e60ed482487f1135626a44578c2d1176250c18d8e4907120e1c14481ed016e187c41f881f113621cc0b38719010a09ca821c37d1ed6410a5e6d0ad20920bcc1da8e490c3e2f343f889ab135226bc43288af1176396c5e2894306360e241c381fd016e3f345b0883b107e438a824c2f3076a4122871d0c11206214c44d8085010e06dc0d880ef04e61c5c327813f008a1502821c351208541267a0899d132e22bc5e59048979b0bcc5e64fd59faa03ba821c5e1208543864d08e5b0c95402630f9008a1ab171c86a50df8b5216840608112a1bb02d42ae85a4a1b7002c07750d98e8a2c3a86bc5350c9d43560908347184a0d2c1838591083e00fa869c5c50ba629f237dc6fb04e54346011802100b604f2867c7a90d4943360908156a197322c32650c98ace1652863c943076243160fe8b52a187157405e85a4a1830bcc1d8831b103e02dc4398166a173424c85c8aa3217b0d4485e50bf836a192a85ec61b2177392485ad0b5133942e6849837d1ed642de1ed90b0a16b22bc5024bcd87620a2c5e688aaa1670d645d450b18c3642be72490ad98aa265a5b8c55716e142ae32a8ddea153146c2d050a799ce334a852c7231509425e8318843212e2d12849d093156d428e559873b155d428662d87b0a13f078c53a40e190862d1481c908f182615fc221843b1a4a038440a509d8882126284dc6db196542664218b45207242648478c12a133039c06f90979a4a10dc40a50958cb6196440a5093a07e2c9a848d0391a22423e2aa8557102942364598c7b181622c44788b8301d20114220906f19ea422e323849ca113210c5a288471032349481c8436a07f1f6c81f50878ada173480a508581d6038c692883b16b620cc10b8049047d420e1d49056a103154457e4915922a363a83fc12120f541f62b690790b8218bc825507b8b9611dc2de507988fe412a83bc4410b0541d605180a7048541ce1c4907182ba17f2837c4410d9e15fc3cf8ba0a0db0abc15b823aa0d31ed44c38bff20d141ae4218b451a4a40e42218586a0d3210c4238b451a4a40e421b881920cf155c0718c12886f155421b857ea0cb31bc45e506399161922830ca3d1c32295282fc5c91f9d417610a8d68a0b717547e7505986a629ca82bc0e91eb6324418d50558aa21692829c3a920a3076c204500f8c3a403a827c2f307664136075831aa097006400b803ea0930c6c0c38388a08f02dc0b35045808a1272821c8710fe1409e10386550ea2409a7f2c74d1fc92ea610386cd1752250a820c371151121c64d8882b135222ec4d588af05e60f6c1d48870a07f317c550503d8a4e381281dc7570d4540e630e861916c10ec617983b08af70c743cf857b0cf540de28884d2a06b22bc4d350338aaa155c5ad50318c32) (q (ReplayFast.packedGroup 6 0x276430d8c41133a2444457857f1a2227141b889a70882272478e8966a157005400986d90dce1b94496892b215627528fac0eb23e7110c8f8c43b16a547be00a80131882249c18089591a0a1f3c4fc880923db1c8c00e51eb90fa265a8f4c65d1d3d479e2938600a3cb1eac2e28ed2a3c707140f251e182020caa8efc2d5057241b420281fb23bb0e9c19751db8b4e476674e8688a3af2cf424d51d58dca13128e9c4290a3e12228e8c46508ce2d1a8e7c5531fed473620f8488a3970e7c14e83a4a3930b7c3698782a38f1e8418c51c586d62e9c1a280c707d204a28e1c3eb0739470632d82f511392d461008b509d0f0854743503b8cc640ea8dfc65b05ea23728dec36b068946ee1da8611180b0c6c6028580a37318e43b98806a36f19944b951b5844a0dbc13151b39e821e7479e51b181ba0bdc18d51af877e0d4c457894106420c6407280dd0f420bd433d872d0e5e10d45a951ad809a13025afc65d16bd46ae00c803ca217116422e910aa3531d5c35251a78ab620528d2c02b005e166a8d1c5bd234314ac63f519f886616425f9cbf32181467605480a3093a292a8cdc5530bd146661448386a32f03a4686919597260c6a144c1ed051209ca8c9c6d10f6146466d687b4a31f33942d3518d81c620628c5c13f10d6248a45fc8bf1345058e0b1815f01dd46262c188a79816229a681c3531a05461e2a88a92a30b109c2928480a30737846729176a3030d5c6f2517f980a160a8bec461159d45ee5c1887aa2f302a40538782a2eb081c83a51718ada15bc4165157807200d42d350c99086424e417804896bb0194483422f96ba3492116c3a9200d04e609c90c91572424c8ab917107b60ebc3ed8a8d0fe226ac4d489b112823784616882b1882181430d860b15522ab42b3822f154e08c453a85d30b2210cc8ba86cf1412444c1168aaea2ef118464ecc9d0d0545d653a86050ace174c2ca80f50b221ccc5049113155e1d145588b3f12b1444e36c87c884630d7485d422f935230b4620860b155a186c55485670c3e18143ed83af077226c441589ab1bc225041ed8a431396173c2c887190e5e10cc5588b610462444c55786b7045b19548608685045a08bc20351138eae444a118c3db1486282c3999113155e1d3c3a890c1168a076c20482310815444e4e69113137145ce39583b90e5234921dcc62107721f9a8b8d0c9212645be3918ab2a2db24cc76090091a4920966728911104a41528b5c9ab135e24446728e5b1b1e3f7482a5169935637844c5516786ba078c20651658f6a458e4c28bed1b0542660ff9098a2c3198410b8684a2bf1f6c814515d8842456e281844ea2af432455a8a8d0d9a455a8acc72716c1455e8648ab90fb640a454651558bfa453e85a8598a1931bfc551914f06a243228a9c723164144d670e864ca1932a8c82c8b25076a0df47b58a6f13ee0bcc3918207140a2c8445888ab116622d46438b83179631ec72d89a3119a39247a08f77226a31ac44a90c922a62a2a864cf930c362bbc2b3860513f2174c864859101ea10cc8608b130eae198c59f8a0ca2a7186c57789f70c3e29bc3978b61146e078c821899307ae0f645a291530b9e435c56f51539f26186c57785670e5e182c302837d1ed643242c880db0866050409d82371f9e19ec0fb838ca2a3438472450c98c0a43247c9505986b241628a7c6ff164d4536419883aa2970f5c1ec8b46a293078c0775137a26e12528a3c5530afd42de22c913ea16307840ca864aa107036c2cc503f8e2a2c6a81ac5650b861642438c5c70b291dfe3bf864e8df7392481a899c83ef07dc37d46ff8fb640fc85886ff216e2a4a37fd0b1207e420c3ed813906fa0f6c37f8723153a0f343f88a970ace15dc4e48a41076a1f6c17989ab135221c44578c2d11760d3c1a98e4907120e1c539860502ba09a42e985950b221f2406d80ff0f1a0c7c0fd82a500f2140c30050f78e462a72858d03f0fb60f6c85887db21ed45165a18e48a2871b943e4514196860c6a87bc6ff21ed3ab63a7845f1d5a334a89fc55b0b4144f6305913b9c92387432451398c1639227cec0a91f3944de64188eaa26b39247a0861f0e5e3492899c72314550ede1a983b6a263055c0ac912f83420792896c371022944ae0869054a25315442d051278dbe32ca892c123068d448e62a88ca936b17544da4e178242173470b51218baa1b7c88fc3710f91447681a88cf21f52d2e2e48b4aa237235c497511986ae34cc1d88b60a22f0f6c7f7c3a91fdd445687e8d82a227198c3de86a5066a1eb47b4856b007d44463ed87f0a1ef43dc3f8510f883e128c227510d9d9242d467e50eda1da17ea885c81521c91bf630d86fca2131b343d950ff8c3a03ac6c750839b06420c87f51079f9e0e22841d083135544162ba9103860e1eb2878c53f21e1440622b8e02a1ff2a7c62fc7db18bd43ce30690f2a1fb26c441590fb87b643e61d48f5aa1ef1f6c1a88870a1eb14fc6ce81910c9d43ce0af85e89b071f6c6c150f18daa4112877c04509313f963a58fe4a1db072c30050eb8c9e13dc32550e9844e1ab285ec033006e081c11f50b58336032408250af8a3612527e9c8bb11993cee01c80331fa6284a1d9c2f307663cea841cc6f209f3ea43da504787520e227f3c1fd063934ce17983b31a650ede1799082827b15b480a4139827a) (ReplayFast.packedGroup 6 0x434009801512b20c5461d806f00da16743da81291eca261c4c281cd038e30b46418fad124a25f41e98cfd073e181472489d0a41b004c00a864112b20c5461d802b005248344f292bd0b8e277462589851906051c0a8810d023a3eb4492856712fa0efc38c89730cc64afc1a28ef3044e24ac04f8207183a4ab295fcc4b132220ac4c28bed130e321c18a8029002a004c01683d50686101c169825d1256081c4d38c1d124e1fc41f589f8828f30ec036814703ca070c1a352bd80da00ac014920aa41b01b4015802924160c5401580290ba2171c4ea89dd08c23b8c10a920d02a20434778520d80da051c0f281c306950c5600a8013069e0c544bf920d12f619041aa8958a41b0d3c00a80130c82256490692b180da00ac01485d324150c5618a899d19ca31bc95e89f1257e004c00a834f0c8248344ac4315869e0054009864112b2483418a891b256227c495fd2bf258943362e690cca57f004c00a834f0c822564036802b00520d444e492c1257d4b161a78c3b24360d1a95fc06f005200b412e82630dce4a8a6a9c6b50caa30ec1a38345021a048410a89dd0aa211848ed4315a56227c46a989f9002600541a7864112b20d444e48315257d4b0e30d8d9ea5830d0c0a881c303c9354e1a78d52a57f1f1440492128c8330ec3204d5398760054009864112b249f44be4315802a004c95f892d0caa2ffc640834f187626fc4db801f0d5e1b9c375801d13aa11045d082950e4a19044ac8201062a354a95fc029005a46d637091b4a57b0d3c014802d1ade27946b289c9044a35ac13152b1869e30ec015802d256149169539244a57730ec1a352b9805600a41ea8343243a102a95bcc3b06921ab4086845708fe277495ac5510b4d4ace1128ef325460972958c355255f0cb44e652ad89ca1ed44c38c2d0fce1814955c5fb255314bc38552a78ede18d440341b5836a1fc2952c3430b814a8e16082eca543201c3c28804a3ff0fc48ff529f859608a294ec1e301d204ea94dc2cd04514a6661688cc8b6b153c61d86ad069a115c2da810d0b4e277294bc22906994a563e887e69ac70c2c4c8882b130e321c00a801312561ebc10a929307aa358a949cc3b068a0d34090837a9ac70fac4e883a91ac634aa947c2b5251d4a460f981eb06314a3e1558406a51b0d9c1a2528b939a30ec015802d23b94a2630892878fa61f9a942c5530c221602941c2df0a7e1e0a801c3bb20050a361dd8319051a101a940c3a7073d49fe3ac880e9a37171c68d527d8c36489a93dc6dd0d4949e63e98d04a4ef09f41d25275a29a011a939c5c7249149c64668c2d1a0949be13e8712a4db09f41f683a4a4d70efc20350c584064312826c3bd209949a63da926798d21022932c45d0b41498e37087c8a4c30efc074861b063622cc4578c0b133a16043cd8d049cab00540098e54a11b03a4846525f80da00bc01580710b2e46942b3862aa4bb1b948f6517f840e1b3c8bf525b8c0a1f9a92cc74b1085495e46f882f009203a42224e559caa286292ac7b524a736b42d352518ace1662927c7d90fe217a41ea815d073d230e40f88c2a49b25fc925c5c5249315947694e55802a004c30d8e550ace25fa268c41509a1491e6df839ea48b09f404f51bb8aa646ea921c5c10b86120a8b9c7d522e546ee07491baa48321f44c2523f802a004c30285fb1431414e1ec9052a4370434090921aa0471f6c811523d881a063c203523b89ea13dc6cf5239a46e10240c8818d1b1d48de0cb81931b1d48d62e585baa46708241dd8318a4630a545b1522f84fa1c3272ac0150026181430d8d4912fd30ee009801512fa30ec4bd87ab005e00ac17f830512b227441aa87d50dfa25fc2cc86051ca948b638c89e8a4571d5c84d522997fe2374337857ea44f1f3c6825225877e25f2911c47713c948864c28c8320a9487e086921d83aa054290dd05513b948660f18409119e31bc6eb52058ece1d9404f4c3b9876481243fd03310fe082a90bcbbf11a5485632c865b16b54236103908d0639484e0378029005a098c13382bf05d9483e72d864ea2ff11045d0831d0f3e45fa8f2c5cd21570de43e34c3b8026005461d897c9e3b0b7c11d4c3b877e3c748f289d9241e30ec1788015002642ac8f6520fa41e0d3c78e8353138a433601580292199483e61d8f1d002a004c2e6893906ae47dc4e44c3b9e3a00540098c3b069e1f242e6920d86a624e261dcf1d23ca276461d85c90f92483c074920ca41f3c748f289d905e20054009836f1256081c18e88af133a0c144e891ef8c36392261dcf1d23ca27644ea8441241e22cc6058c3b13aa483c457899d1e3a47944ec82f1137e26dc00a801f002603a407180eb138a17343e187c906f224ac1df91ef1bbe188c908c72f0cb2196c5a9520f9e3a47944ec82f1002a004c90780e9138a17343e4837912560efc4cd520f85e20efc18d4e1588c23852906c37113893c7600a80131e3a25f2905c15b02ae07040f24e738aa239ca904c7150039481e19a86a4a40b0bfc4e65203867a1ab28ffc3f3013d3c7678e860500da01c43d5862d1da6005400985d3127248048ff87d5060a249a900c9a11cb635528ffc01500260bfc6828958a3fb1a240889010a3f71d9c8fcc3f110053c764ee87ab002a004c6a489d90aa23c744be51f78dce47b278ec30513a2004c00a82ff12b2))))) (q (q (q (ReplayFast.packedGroup 6 0x30b495e839ea5030054009892b028e0c5461d830b040e4a4c1b8924b12722764074928106414b3e4df801f09fa10ec95fc4371a494a4e33e8c3b25263c5678a8228a57b0e9c50c87e6a55f30ec04c8127252d4926093834ca44725fc8ff8966a4271c644be520d878a0394190517fa2fe08a28ffc5c3249145fe1668ef69d7b081c8bf87a11741354e3a28ebc9a271b2c771848f047d190629982d30f2510d621a86590cf510de4db801f05ee0bd45ad4147987600ac016814713aa354c9574147802a004c689897b086e051c00e921312560c5436287b9131a25c44c8882b130a320c90689d9187619044fc922313ba154495e84570b4e4b3c08689e5068e11d48ff52bd802a004c00e802f005201c425f853323921c5439989730a9601bc04e85210a3a201c38783eb04fd488e00a8013003a0b7c017802900e2488c25f84c10a66172c8e4854b12721ccc8b38521256f0f54403522398760054009845708e611dc8ff892d068a08547714641802a004c689897b086e051c00e921312560c5436287b9131a25c44a792b708ae19044c5922313014ade0178029002a004c25f853323921c54399873b12e633044f24641a41a27642a880150026344c4bd8147003a0c5436287b9131a253c4c28c831876115c4c585a713ca043423a834724364af2193c533097d051e0a389d100260054320895907520bcc689897b241a276418a8c3b1aa6259c19392bd257e0d1c1a28987190e269c18d89c901d2088495b89c4a57b274400980150c8225641d484371a2625ec18a8029005a0f543da90b313222724415826725730b4c2034327886e00540098d1312f648344ec8315005e00a42a284bf08ae11cc23a89dd125a15443da8dad259d051e21b8c3b005e00ac0148015002600b495e832712b2051c4c08d5312ce4ae490d854508e612fa95cc0150026344c4bd920d13b20c5461d92bf068e263c63d929ca4370fa41f3809e9aa710dc00a80131a2625ec90689d9062a00a401686cb08821ee44c3899119022ffc643882b045e2724131822504ce24b416986551742080410492bb01d20c5c4e292b91aa5051e95e8013002a00b461d802b064e256421b8d1312f648344ec8315005215443da8987130a32045ff8c871906051c4ea86cb045e27241318225125a11849674147a41a276400a80131a2625ec18a87b5130a320c2a884371876051c22b85a7259e04344f283470692089c23a83e9013d051e2ce89d9005e00ac01484c10bb6051c90d8150a5a31d9c1f38806a59f0c5461d85a71dc6326e0868c9aa58f0854131529d802a004c0868121253a24e295ecc3b005600b4037806d065a0f4a21bcc3b005600b421b92aea56f047404f50cd8f361f8c73c4437862a00540098d1312f61abc3dc898d11e230fc4c38c8717fe320490689d9136e007c86689ed256e272437486dd13aa24b4220865517420a5410092bb01c603a407592bd09f213fc21b849d16b620bc02352bd937e26dc00f8b611a4a20c45ad804708b6126295dcc8717fe26fc4db801f0b06161c3d1903309fe413469252b78d5e26fc4db8015003e004c103822f12ce1b6c49690c1088610ec95982f705ea2d6c40c925706420eec1de883aa4af10ec2218207137e26dc00f80e924ae42141488242a567081c4df89b7003e0c7480180e9210908be10389bf136e007c2208ba120de1e7c3d0865b0cb213fc2c1904d200608ba866c315002a004c689897b0d5e1ee44c28c83131a30fc4c38c87241a276461d877d219a24ac377820705be1c544d3823b12e6249c10a8663068a0fa41f3809f0ed64ada866c77d062a00540098d1312f61abc3dc8985190626344a7920d13b230ec866892d0dda4acc95d83450caa004c10a82210d0a32fc39989f9100e073c90d809f0c723d92959c01500261df4866892d132220ac4c6894f00de00ac014802d07aa4a8c12e8215068632fc4fc83eb13a20bcc1d49197081227140ea8f20a19b30ec0378029005a4aca689c013002a19044ac920d13b200ac0148d1313f24b1c4e290cd257a17540a389dd13aa0544220811d12fa186c6cf8911133a1c8c72489ed124e20249028e3ea58f344c4fc8013002a19044ac920d13b20c5461d80e903c64b1c1a3810d0276218c5ff92cd92fa487e30d921ea58f0f541f583b713a1344e00980151a2625f2958c1e3136e007c7ad840d07760b647ce4d13802600543208959241a276418a861b244e26744d0891119ca396c6898981219a24e490fd2610f463442689c02b0052344c82a864b243e2712906c015002619044ac920d256224e496389f903c625f472a864b1c3a489a4ddc10d13754b2e00e92c98e4625f2963c0150026483495889390c8225644be92c5802a004c72a92010e46392438c89ed124e25cc40487591c7d4b064df89b7003e1564626861724ca0f7493cc3df16c5483600a801312f6483449c864112b2078c93c897d062a30ec1df89bb24d149e600a8013241a24e432092ad130235262b283151da635242e1860513aa1b2c72e523f930e30b4009801512b201bc03683d3247e249450c9278a57f0c5461d87b91ade1b344f28ef3139148fe1df8565187600540098987132230b441587191eb625cc95f8927073a09f404f92a709ca18bc4fc923f244d4afe036801306fa0f6c620817d13f218143188cfca55b) (ReplayFast.packedGroup 6 0xa49568fad0ab204446e085a10c9e183422b8533097e093c374801d1a864ac20ccc0150026051c09e836f12f635bc4c8882b06ce25641b6893912fa0efc7ad83d50332344c4ee92ad002a004c0a3813d06da24e40f1836f12f635bc4c78e5b062a30ec0178029069a08541278ee308ae3d1425f4d13802600544ac8991105625f41df8f5b07aa159c91f85c3024e18cc2dd4199802600540a3813d06ce25641b6893906de25ec6b78991105625f41df8f5b07aa159c33e8199247e026c093863313e3120c2e04199828e04f41b6836f0bba497a09ec013002a0664689897f0ace2494495814713e20dac4ac820706e224e42a7813d13ba1adc18a89bf136e00bc014801f03c63bb45da8fad0b423424087811108ae11944b390111da6173c49984c1111a1b9411d82df00393bb600980150332344c4bf8567124a051c4f883711272078c67289330c96182c4be4d13802a004c0a389f106e224e41b589590332153c09e89dd12560c546894b69842a04341a649f18332153c00a8013027a27744bd8d6f131a253c4c28c8317662644415898f1cb630fc0a38315005e00ac01485a11a12169422b846512ce04344f8897f0ace24945b489c50ba2469425e81530c0a14cc7a14b69802a004c4bd892b0d6e195461d89bf136e00ac00f812b03c63704088810f06f6183430490110d0a27448ef8b6293e30054009897b1ade2614641813d13ba06642a78d0912ce168422b898f1cb6263461f8987190200bc014857716d224e42ed81e31e8a12f20ccc13d13ba0054009892b005e00a40cc85770aa227c4776897b1ade261c4c68985131e32044788c831cb62da449c85db03c608bc4b385a11e0e193a776c13d13ba06642a88015002624ac0a3831506d60dc44ac89391a2703a40f18d1310c6246c4988cf512ce3b4e0a3802f0052168432784570a6612f43e084be83330054009892b0d6e051c017802b12fe06641b589590b323b4c10386050b9e27544be80150026051c1b8893906d625644df89b7003e4b148d789f9133a489a0ccc013002a24ac0a38315137e007c4bd8d6f130e30b4643897d033204ac1b48959040e0efc396872f0642307418c8f4105ee3f520ccc015002625ec0cc8938918323041f249f18d6e051c18a80150026222c61f898d0f7227c41b5837112b224e40748d129753044482a4b69802a004c49586b70caa051c18a837106d225ec4ac8d6f040e261c8608ba1190e2da24e8c2db040a08ea117c6b708c21104877413d975227e400a80131256051c18a802f005204f439d89ed13a2256411789f106e2492c49c89d903c603a46898863126233d44b385c91e8a4752117c015002624ac4e88959040e1adc0a383150f5e35bc1bd8987131a49cc6408bff190e30fc4ec90c1045e2da668984fd0876495c21b92b293a3051c00a801306d60da44bd893912fa066672a8dc0827b2ea44fc8147002a004c78c89d1033204f4317921b00da478c00a801312561adc32a8147062a00ac014895916d2081c1b8812124e6054c4bd89d90b9635bc4ea898719022e8209ecba913f227440cc856d002a004c49586b70caa051c18a813d07aa486c19c85c108ae11cc3418eed13aa253c4c687b913e20dac1b8924b12b224e484689d8827b2ea44fc8015002619f40a38315187604f404e8229069a0484902413d8cfa2ea44fc8199002a004c0a38315027a48165b48f1986d625ec4be8d6f1bbf1f3c74c413d8ada0054090813d0b82172c2414b69802600544ac892b0d6e195461d893906f6492c4ec80e91a26218c4a5929d16d1344e1038c81190e4304190831d052e0ef49674ba98332274400a80130cfa0fac31892af100e481400e801500264b224e8c199002a004c4958147062a274468989cd06d60da44bd89391ade26444158ba91bbe27e25d4cba91b01377e18a89d11752005400981471256066468989cd06d625ec1b489391ade2644415867d0c620054009892b03c6264c20482df07aa27b49579205100d344e4e883150d6e269c64389870f7227c400a801305e619545d4924b13b2377c4b385c9028e0dc449c88cd1162253c6898d8113f1344e2b686550c6216e42dd845706723c643414199a50227440cc8ba987524a2a0ccc015002624ac492928113a219540a38315175227341b58369033225ec49c82911ade2644415899283330054009892b124a4a040cc86b7028e0dac1b4897b127235244ec85530c0e39e20ccc9d10fc219540a38315002a004c33c8ba9139a0dac0cc897b05f2085c6b78987131a237461f85531a26488a5d4c7e1002a004c4d382f3175222ac43e89f10aa649320ccc9d10caa051c017802b002a004c1b5836912f624e46b78985132206644bf85650b324a4e3028dc083331f844df89b7003e154c221843b10fa0bec40c883b0c26057c0ee80e703314a060098015124a4a041ea83eb13f24af4009801512b21f644958147062a4a4c1b8924b1272276407492bf13521fc295fc553040e19544df801f19022ffc64388dd2182160419084fd0876184c1dd92bea527004c00a87d925254af63ec8147002a004c1b5929392f6316c6b75281802601b433e92af02fe0054492892b0d6e051c18a929312b24a044598c871816261c3dc89f106e2492c49c91cf13b14a4e0098015124a051c61d836b12f625f46b787d3130e)) (q (ReplayFast.packedGroup 6 0x3ec28d2c941115e471c33d514584461a9289fd0090c92192c29a818f16c543563518471008142466438c2d17fe0d5468283bf16e21e7460e90cd209a1a9a83ec671238d41e62b391e719f9412e075900f1976363a47ec4d311fa21ca7cbc0d31ec93e5651e8019002e24e229ec53d0c3219227c1c61d0c953db63d5834506923d0e0e681289e7313148e984c09e33069c082444d896e1132783c32d019a301a776c0af015609843e0825c9dc30b745b14ed3886616442cc8d3903c61ed44c78c7b01b604ec087859d0f5e04ac2ee848b130a320c4c38c870aee27f44de8dc109f63af422288df16b601b452280fb05fe3da44904ebd882644fa72ac3a7081d004e00991aa9ac7004c86a4d49802641e26a1c0132095344e009907c812b004c04a4c7980263db2049c013012500f6009803c942b004c50a40978026025a01fc013007d30ee0098f828083004c0204a0d80262832603c0131dc101e6009807896a327f405089bd13f303a40f1806d005e05048488831009527b60d5819f074127a63ec87ec93cb174408249d580261eac4ea49dd8e2a25ca4ecc50309d127562e28f82939b0d8490c49c9833a05f24e2c7ff0b8126fe14d827e936f0cac1978375041d247633186ac916f0f7c3fa46a7888610ec5a845b5802600fc02086af0d6624b421bc6630eae1a9a18ac655027a08cc8088b4504760a445b04233843241b434241478222169209ec20503fe2d4a04fc5510b06081c036843b063a0c8417b923710320a5c41d406f802600fc01e82f105e62474493406d84020bd418e402d916e160a014c0e9086d007e0938346802b45145d24013802a004c00f921313d1007e0098015028e007c4e2836912b20db4495820706e225ec18a86cd0f72261c6438d2b124e00a44f28663005a0cdc90d876b1e721ab2016c013002a051c00f89c506d225641b6892b040e0dc44bd83150d9a1ee44c38c871a56249c01489e5187601bc036802d1ea601c404f817907a60e7a038c6630eda48ba016c013002a051c00f89c506d225641b6892b040e0dc44bd83150d9a1ee44c38c871a56249c01489e50cc6263461f8c3b00da01c4016839f02fe026c08e84e9069a085411d82df027900b61d380150026051c00f89c506e225ec1b48959005a27e41b6892b062a081c36687b9130e321c18c87a3064202e449287d91a5600a44f28663130a2fb446d89bf136e01c43f887ed07be0f74399870b098e13a42f285ed0a1e06547d8402d802600540a3801f138a0da44ac836d1256081c1b8897b062a1b343dc8987190e34ac493802913ca30ec037806d07d600b44f6875f100e25f41e991c3171e3e5c0e5922d07d64912016c013002a051c00f89c506d225641b6892b040e0dc44bd83150d9a1ee44c38c871a56249c1f589851906263461f802913ca30ec16f8715047625cc10a8d630cc61da4356834d13ba115c726402b8ed2200a00fc01f139a30ec015802d23ba004c00a8315028e007c4e6836b12f60d9c49586cd0f7226444158993002a004c4be8147003e27341b3892b0e3225cc01489e505a60b7c4f687570466301c4b342338052279400a801312fa051c00f89cd062a0dac4bd836712561b343dc871912e60b7c4f687570b6a08cc331898d11e21cb433c849908ae1ab419b89d512fe272438549d5862a00540098147003e27341b5897b06ce24ac36687b9130e30b48668e550fcd272601489e5002a004c0a3801f139a0c541b5897b06ce24ac36687b9130e30b438c89730cc627244c28c8317da30ec03887ad0aca159c4ee892509d21f4c29387e7100e4b044fc45b58052279400a801312fa051c00f89cd062a0dac4bd836712561b343dc871912e6198c4c28c83131a30fc61d806f00da00ac016872313da1d5c4ec82d3180e2754022823f042a0cbc1e887ad0e1a0e3c2da4c07862a00540098147003e27341b5897b06ce24ac36687b9131e396c01489e50db61e4c29981e31caa19424ecc6cd002a004c7ca823b12ce085466149c9802a004c397897c827b27b43ab870a803f004c00a801f12fe04ac09e897c8777071c094413d861600a44f28147002a004c391871913da25cc3ab8663027a066636e8cbc827b198c3ab806f002a0dec92586d920761a9411382eb0f263bac253925e803f03a418a80150026007c1dd802f190e23344c3813d12560b6c4c9401f81d20c5400a8013003e081c0cc8917116a489419044378d9e11046038ebc83330c5400a80132599007e18a89c9027a261c4c78c7b003d04f600a8013028e0dbc4bd83150f69007e07489bf003e2ffc6438199063a41341008437257500a60a38315002a004c09e822b06de0db41b3897b127225646b78987131e2ffc6438c7b00522764074802f03320c740098015028e04f41b3895906de25ec1b689390052276418a822b1ade261c5ff898f18f6321c074802f0332413410092bb137e007c21bc44308822d84418804b18f1066607489bf003e1e8c2c18443088210ec21b882f1a4a012c0ee8140805f0eec1048320805300540098147027a0dbc4bd8d6f130a320c0cc8925005227540178e8313b900be00a8013028e04f41b7897b06da352449c4029802a004c01491ff130100a60098015033224940a3813d06da24e40f1836f12f635bc4c8882b131e396c4c28c8306ce256418a8c3b005e) (ReplayFast.packedGroup 6 0x372c52a871914c2199c49084831c854a2e0f18e5ea443198c69c519f884a114a721c1250b79388e0bd86009b9f29b47118e4314e21f0c35787c710461e9c32980b1015e01ac37386e514822934776859114a2110453687950e663f9c33d82071b9d442e6f187ee9fcf24f45f68b669c8738b47218a649f7f1d645304eed884a113a752cc8112353a3e0348edd1ebe3bb26f7c5591f7e31326e1c5fd14b1369e05680ab06d20562639c2f51fcd167e6418bed24ca1d0427bc79b0fd90bf66f782fd0b3e156c2ae87a30f3e153c8cf8a5d18e61abc3d8898517da20dc6e18987190229345ff898d187e23c464184f714a24a743f887ed057206ec643808f011a02446d38bcd1d1e14543a0849514ca10cc36e85931482036c7524e8f93fa02844de8b45108e205442d820121be19ec1ad843300da036c2c942fda33e297463986af0f6226145f68dc3130e0bf45268def19064a743f887ed05721ccc0dd8c8713fa0284047808d137a024493285a1108e115c22c8da70d5a2f3411291bf148220641ac8207016a0bdc18e4da7a33e297463986af0f6226145f68dc3130e29346f78bff131a30fc4788c8309ee294494e87f107aa263c63d810d05fe0d341a38215044a0d3c1b48a41147a369c022824101b60ffc0a044f7821a02b40558551088249942bf85831d1e036c0ca8a4502a628f40988111025e127427b929d05fe27f405089bd0fe21fb41ea82b9069a2d1410a822516c2274452042fd98e61abc6f7810d1b8629348cf8a5d13fa02844de806b0ca61e9c33186651b8e298441b844f01661f5c2c887b114a2261c4c28551088232045ff8bed1906168446e8e8f0cf61fc422c81ef2216207417e4c739bde04348cf8a5d016202bc91087b5130a2fb4639866314c21f5c3f68d970e663472639cdc3149a467c52e8def021a48843da898517da320c4c688f1187e261c5ff859d012220dc365928b14a24a743f687330d4612042b48c72a53b1f3c536528b821a27f405680ab014226f42a884410b4215fc2c1845708b2036c0ca90dd02a628f4097849d09ee1aa410a8225148204f411f523f89021a8a747c0ad015615442c180db01d23a3a910c0ad01564a2a6f7cdef14a2370c5269221255937be94e8dc3149a467c52e92b10b4a16a43cd854f0f3e157422b8def12321b2c9598225247e2902959c7330d5537be6e18a4d233e297405780ab0f621ed436b834f1bdd4ac66e18a4d255f22a44c792ad8d961ec294ec6af1b86467c52e806b106e1ec448c89850e66320c2d485a520aa1e6c2a7879f0aba294491f8a410dba299439b8a610b224a4e59f844ea47f467c3d8898517da20dc3f88987190248fc2c84ea586b23a9291fca4d13fa02844de806b0866113c33d8425040e07fc522910b1cf629226e1d19f14ba27f405880ab137a122c94986af0dc61b6c3d88a4114ca261c4c28c811906370c2d485a51232115c3cf855d0ab61d0425e846b0866239433d81ff1029370e8cf8a5d25261abc3d8898519062fb44c68c3f130e321c5ff8c810dc6290405680ab021a48fc1a783631b8548fe0868a5d247e28f405580ad02a6036c0ac86e314821abc058808f011a02449578369097a2f34219820724bd48fe0868a5d0db629943718a410d5e122c4fe80b1015602844de806b0222043c95784bd08664ab494e8a5108a615fc2d085830822065491f87990cf61c9409e523f94ba365c530866313fa02844de87ed0fe21ccc3a086ad042a48fa957c4570d3211c42d08bd10f36325c1a652ad8db629946cb8a610cc61b8c52086af0866111c95787ed0f324ab2957c66313fa02844de87430e822d1484a92ad924219ec1038a2d14894a764fe80a1137a1e6c3cf855b0fda19ec3a1874103fe2d1a949d19f14ba27f405880af015602844de84c3098a115c20f843325261ed44c3898519022fb464185a10b521e6c3cf855d0ab604343f687f10e660f5415c81bb17a20d341128a410d9a19ec0ff8793102a29943a08b44a52702b4055834f1b1628f40ac815b018e2482945c34f02b2362c51e519fa33e181485f8a6ca33f35bc4c28c83130e2ffc3f4859d011a024432284232502467c6b7898f1cb626145f68987190231bc359865513fa02844de867b052a29b43e78b670e463b043968cd30fe21d440328b61120e2d140dd81b51de236a62a0864e8847023c046809100d629442a885a11b5210cc22983cf0afe108c30385fb14b142fe3e789fd014226f46b78985131e31bc5f68e5b1d822d9c66987f10e5e1cb43a890bf16c5369e6d38a3d25024a4c2ca52818ad615a44904da7815a02ac6d352738202165292fc67b0f420c7292bc4c3239a1312926c4331b51492e373924586de1f1291fc46b11ca23a440a805d03fe0ab411d515b967e456a916c349253e0d1a912c01b020d488e7e98386a4370f241e58078a4331fb42d0851b08d548161f68771100d47f65d18c83193a16842d4874f0f3e156c2ae91fc993b2e8c6418c9ca3ff0c4c33888dca3cf0bdc5a9502b8aca40aa8efc5750c6605dc2fe502b8b8a16422afc55f2055477618091e0a3a7236c3ec85e523361fc428c81b9016e061c15c883d108e2d144398819212a059417c88dca3571f643d88987130a263c7518e7911b62fb472d84430882466c3f890630c9206e415c8f0e9f6317b42f281b90316))) (q (q (ReplayFast.packedGroup 6 0x36c26e1cd0114d230444d286a70f4e16e421585bb1a5e28f42ca8a510c36023c046809117fe248406785fd14b2154c2bf8d110e3219d45228ed314c134be4d280ad0d4e1e9c2ca8a510c3602ac0ad8153069e043408c8dc714ba34bc52a85b908562482697cd0114d21ed44c38bff0aa249549268d9e9a33214c07646a7934a3404534808f011a01a40488d191a2a198c3338a5d124235bc059898717fe321c691834f1d6a2f347af8d2f1e8e294439686a714aa370c51e80e9250a29647058a4905e60ed418d4dc38f4e172c08d89f08d4f34045348d6f130e1cbc6438bff1fce03a46808a691ade261c5ff8c870e5e3f9c0758551131a30fc4fe80a1137a4334220843b0d4e370c8428a40a19b32046808a690ca619ec86691fe9fcf15444fe80a1137a01b46c785830c4a188c8f84f478122023c0468eb5179a01a468a8f5f1a5e3404534866314ba35bc4c38d191a460d3c39789851906321c3338921016626943d3859901b60324063814f00da33f451e8a591fce29543968f469fcf199c33187a724853d1e6438c2d0ab216844fe80a1137a11945ad91b31a4934be6808a691a2a198c52e8d6f131a253c4c38c811a32194c05880af015601ac2198eed0cf612dc391820714ca290469787929d6b34045348d150cc629746b7898517da261c5ff8667124234643d380b1015e01ac75a8ed30b323bb425b872314ca1e4c399875916ce29c2769c66712423404534866314ba35bc4c38bff1d6a30b44d287a9011e02340348067012201ac528919f1e8e083c7694f479a0229a46b7898717fe3ad461689a50f52023c046806900ce02446e181fb1da70cbc1d383d11c164a2452c4e0b8f4e2e126e1cd0114d235bc4c6894f130e320432980b1015e02ac3918ba11c162992691cd0114d2198c52e8d6f131a253c4c38bff1902199c49087a90f4e194c05880af0156348c6e18eb5065a07ec391867b14ca10cc2cc8a511742382e52686e9097e382c3c94eb5934a1e9c047808d0122036c06480fb0bfa29449428a589b8726943d487a7011e023404889ff13ea294406d80c9250a370a691cd0114d2198c52e8d6f131a253c61f8987190e32044c88667124202cc37b89a50f521e9c329808f011a01a40488bcd1ebe1c8c396872f14ca348c520822906b22814103867b046610cc7218eb5087629442cc80c706913ad64de80a1107627f40fc82171031390e6438c2d078a0c8460e8f4683f327f405089bd1076349440c889505ea09d40fc4d2394ba24843d38653015e02ac048826704ba1ba410a8a4d09061a242308a55024a170268ccd01197329a435786c50d66299452e8d191016348a4d2ceb51a0229a465c8a710f9e02c40578a5d0e4635bc4d28a648d37340453480b1015e02ac35786b30f26130c34d8a5c9c23261c4c288db17da1be62f286f90fd9348607a85dc99731c8c5328e431c2232e46fe87fd1a42297475ac6631a2934866808a6909161abc047808d012219f43d88dc1130e261451e8c2d190631045248eb50fce1e6c3e98d091a42296275acd010f5202b405583a7077e0e7c1ce8a450de63ad41b980c91d4e054265cce111fce1c8c5328e430d5e1e9c910861b14a216442cc8d0114d229543d8898d129e122c3d486530bba053c07a81451b8e29742308cb89c233f9c3918a651c861abc6808a690f4e023c0468091149a1b6c3748a5d14823844910861b14aa29442c885990ba234e451e87b10cce0d8c4c38921190203ec5e682071da64302708cd0114d23f9c3918a651c86293436d8a5d0d5e1e9c9598a510b22174470852b39a0229a4050808f011a26f404887b1130e26144c78bff1906396c39786490c964acc52c863114aa15446c7923b176606345aecb5d0a814ace6808a690f62263c72d8649130e236c63780a1137a1f4c2a98ec11cf2179427e8b610a224ac64818540a443023c04680910c62182c52c4fe7884a10cc6808a690f4e194c035919f089e1c8c5328e430d5e1b6c37484b714ba29042ca8d6f130e320433d8207148a03ec4904e43816202bc3c987f90f2d373e6f086829a03373c41187a90ca601ac7168a651a02488452e8fe70b8a173c7218a55149a34e423086671242031c95887c10dce48b2958c0b1015e1e4c39987590d0629c4536929d929e26b45b34fe7a44238b45328dcf016202ac0358a51233e3f9c52685c90dca4a727f3cd391c5a29949588dcf0f7602c405787951c5a299495886e71482373c220922114ba27f405089bd0e661d645388a6d0f9e186c39787ed1b963f9c4d58a55122217342c3841b01ce28f2750c5511d414ac69108a5d1a0238b45328653256229542a884611be21ccc74f52b19c5a29946e780b1015e173451e8d390f2638b453287330eb229c4747ca6d0c361f3c0f18cac9a03373c0358e8f0b9e293477686b51a022972747c6af1b9e02c4055806b233e340452e86b5149a172494e4d018d5e38b45328dcf015e02ac6f8869d0d3634045208e8f0f7e099294ec813085612fa721c7a70b9e3bb42cc4dcf929229b43d388231c8629442c8842500d6113c3728e8d00d61e9c4118e4314a21644212844f0dca373c4048a6d0b2a3b0c3d380b1015e023404887190f26298438189210192031c30086430b75390e3d380b1015602440358577233e38b453291d514da293430d922114ba) (ReplayFast.packedGroup 6 0x23cc52684771966426c35686e314ca085478e8a4091e70c145ff8c810d36023c046809108822e843cf87a10cae48a42c18a610c0e036c52c870d0e1615b42738921257a049406c477f85fa295453484230e6634f43d8898f1cb626145f6898d187e27f4050808f011a26f4048877f149a23cc51e81210b8e29446e18e8f07aa1fac1ed83df201e29241828347069a0d3c1b4836d042a2f3452089d1040e3eac1ff823a9d1f11043d8898517da261c5ff8e8f0b061e6c3f84e8f88821ec44c28bed015a02ac047808d0122036c0a8836906da2f34520820711721e643f84dc391e628f453484230e6634f43d889911056263461f87e907ba1d0c1578a651be21b7452092d306be41b420381fb040e0e9c5228369065123ce53482fd14aa1dfc52684230e6634f43d889911056263c72d8c7b130a2fb40f1836125c636245328df10dba29040228141027e02d474790d71b860f744794e8fa04647c45244dc393fa0284812477f88461ccc69e87b1132220ac4c68c3f130e2ffc34d89fd014226f423b8cb32136170c2e586ad0dc629945288a3d042a29043a0874306c20b7c8b389d104760f7c84c42fd94d2108c3998d3d0f62263c72d898519060bf46e18a650e821d0c7478e9103c61dfa748ca4d05fa108c3998d3d0f62263c72d89851906263461f869b014226f451e85d114a21544807853d0b42115c35186ad0dc60854520835f05be27441208b6110620122747ca650b3a1a6c4fe80a1091614fc2ee864f0256076c423885b21be115c35186ad044a1bd26e1ca6905fa167421187330fd237c436e86db25a63a442eb4d3d8d361abc3668dc288471a6c21186af1a7a29a436686b30d8a290452e8a65197a1d5c69c4d3d9d1a34f26f5ca6d0c3636da69ec423166e1abc0348a5d0d6e1ac435a8a4114ca293469e8ec314a23d7c63385d51d1e28f259bc6af00d24b6c59b8a691bd6297435b8a411ebe34f26f5cb3714d236646f58a410d9e293259bc6af0d361b3435986cb1482297459b8a4ca5b71abc05780ab25b629a436686b3148229741b38cfaa5b71abc1b587c90b92293435a86cf14ba36645204e9b9c32023c046806701220c1418382ff14922f3408283db076e3b24528442388460f6c5248e9b14d24b6c8f852df8caa1a1296dc08f011a024475192da9d37108c1ed8a49060a0f5434d89fd0142023c04689bd01223a6c52887ad25be26ac4d78911115e339472d92d720aa04346218347179a0d3c1b8836f147a29046db80e90c32027a96fc3050d361eb4047808d01221fb43ec92db9d52296296bca5520c2078c971521f86a6487a74dc3051d231a6c94087ac96a3159c52c4423a5ae297432a92db14d24b7c52a87f5135626bc4d889411222219444688af19ca378472d882b22ee1a0c342845708ce119410a8a4d0fd20244046864514aa297432a80b10156108c5288ec30b9e299474d84bd0dd610cc520867b05be081c8b38e908847293441189fd0142023c04689bd012215dc2a89055021a403c2118ba70baa2f3451e8db706a6051c0878619062a2d4296fd2db14d24b5c52e86550b3a41840f192df135626bc4d88de11cb620ac342821525c647c43f4808f011a29241fa90fb148a46f617f91bca5c7023c04680910ada159452c8a5125c3181c32552dd8d36023c04680910fb64b7296fc69b011e023404887ef0fe64b763ec8a49259e296296bd2d71482366453492db8f6226145f687f4a5b32cc47b052d78fea26ac6378d6525ab29a4746ca6d0e46299436c8e8ca5a70c1417f813914914b3e1828f0aa59b26ac964cce520a94b1675487aca5831b9c3c952bf9ebe099a95ec08f00d224840bd827ea577109c2414d8b925e193a687cd0f1b154ace1ea8eb6a4ab0644204524da30626aa910c5671d5d47fe528856523e30c148acc69b0f5943363f890bf83761692842c5511cf13f9e1e18ee18c4a1f9a21ec623087a15fa16cc2d91dc13d1e114834a98a70fac629422f845e3b4e23091fd11d53ad62b987ac98b3320c5f68c58970b15d45c24ea98aea15cc4904cdb8daa01141ae8cda9ca730649424e3b89ce24826a5c4e71a95382e1e084069bb7139c2fd4dc785be103a6e2c3f51885370e65e8a409b6345645a24daf840e2f3269bcdc506c2376a697c3dd07be4962691c32d018e301a0ecc1d90c95345621584829a0310ac2444bb78522101a34dc69b14d9093e1a6824f068d22e63d88b950cf51a9e69b88b88d371a6c7298a5d1a0229a434d8605217e35bc5388987185a1a9a4d2c17b07451a9e34d86050e4629947548dfc8d371a9c6808a690f4e01ac68a8a510b223bb44d286c50d3629924d2cd0114d22edc03587a70d4e34545288591134a3bb421284331a5e194c047808d012219ec391871914ca29843318921018e03ec2dd8bcd1d36081c71d4d158d4e186c2bb8d2f01b63404534806b233e36bc6d8858117fe261c3dc834f1a4634526d8cd0114d234bc4d286a700d615dc8cf8daf0f4e023c04680910aa6296438c85fd14c23b4c7914d2f8d4e340453487a700d616546978a3d1b620d6c522919f1b5e3b4c68a4db19a5e28f435387a70b2a294430d8d0114d2370c52a85510f6a304c4c380e917fe29142bf872314ca1a9c5288db10866340453480b1015636bc2208ed3149a19a436d84c49b6310cc05880ab0856)) (q (ReplayFast.packedGroup 6 0x37f4538441b811e023404885650ace28a452c8beb0c16398a035ce2d14ca02b45388d390eb207e434d808f00d20244035870d0e16106c522869509d23da4180827e8d2b1a6c2b38d4a883738b453280ad14e229b46fe880914d219dc3d889911056261c6438c2d06c21cb439781e3014226f410383bf2366087a16bc409081e0ab4170421f8812103c5b082ad11420b820fcce2d14ca02b45388a6d03f220246fe41f994a2186c73140ab8256106c526882d03f22914746821f0db60b5c41b8a650d2a02aa41bc41b149a087c34c8a54815702c405584bd0bb6389c17f8b750ae215bc490469594ca1a6c1e78e9285af1a5c34a8b36843f3a34416841b149a02b4538812b1a3e2f420fcd2d5015a29c441b87690dee20b452880e90836293410f812b0f5e0d6c5e886af0dc61b6c5208a65040e2ccc4c3898d132232045ff8c87187e1c9492f83211bca08ec21d828f0f421e8c17982f705ae160430e81f897a31a6c05880ab00d61a8c65984710bb6114c262483794c2106c41b8a4c905b106c526882d14c220de0568a71016202bc38a8a650ebe1b6c3c9482d8836293433e88370256019c416801b0ad2111c7b4859905fe0412416c0ad14e21da434d809100d62f445ba85671059106e96a841b14ca14fc6a081e306c21ee44fed20f131d106e0568a71016202bc3af841b1812290220dcd41015a29c46a38a6906c21ee44c78c7b131a30fc4c38c2d17fe32040f18a6d043e01144e8813f028208fc05a8207148a106c52889fd18821c645248a6106024a045ba49fd814226f430f8621103e2154078441b93fa02844de80e70c36106a6a0c0ad14e21b2c3638a691a8e2992661c0db24a1087e0568a711a3e330c526821f14d2366452082150d361a9436c8b8b14c9087e6618a4d043e01140568a7106c21b2c10a81e30f72261c4c78991190e31ec415813f021a35041a683d507d6102452483af14d93506047808d01220bfc1828bcd134e292210fc361042a27f405780ab011e023403489bd0122290410f82ff17a20c145e6841114923d7c13086dd14ca0ea459989871322321c41591b125224a3c69bcd410439087e048808f011a290469b8bcd015a29c41b08cc3149a1b2c10a867d13fa26f40f187b9130e263c4c88c8118f6396c4158da7069a043409d813f1a8a03746d782b5043e220c44290950d9602844de864f21d6124c41d82090cf536be0568a711b4e078c095808d00ce43e42048a49074e0e7c753817f025215b48f84da787aa0fac87c8a489a6f0d8410a80af015630341b3810d04ca0d1436e83d514ca2ccc0f1898f132231ec415813b0812347606d8d0f874e0caa661c21514ab330c5348d0f0d3602b4538882314ca330c5348b33130a2644641882b166e11c452a8bd1021a0d341ea83eb149243e40f1840d148a0b7c6068a40966f1a6c0568a7110462cdc5324a5588ae11dc2d48a5499871a6c0568a711046299436f8e970d492cde74b86ac90471d7c66148138ea23d8415a92de8847006c08242fd9bc61fd2117ce310fdd02b605880af08461ccc17e8d3705fa02b452a8e1910461a6c0338a41045e159476488131cc20412409c5650d36440a117ca5105fa108c1178a5d0e8a298405690611046295474d87330d360244035917122b108be17e80ad20c20d7452a8b3708461ccc34d9127149a0114220822f208a126429f845714ca1b64351422f85fa02b483081e30fd2023c04688f511e221ac49a8141027e4b5c074810d23e2371452240ad88460bf439980b1015e02b451e8813149a36bc5208d1d17162944532822f1b4e2972117c6cf13fa02844de822e9b5f0bf42118733016202bc69bcd9914ba1cec9608a649a3b0bf44098a4d015a28f40f1842310461ccc4fe80a1137a29041ae80450d9e2e2c5328daf14ba11848fe886111d6050424c80db08664a042cc4b8b8d9e01141ae81e305be14fc3278933111a23bc12186792089204e2ce82fd08461ccc3f488131a6e3664969869b0dbe2e2c86a4813815a28f421182fd011e02340488a511a3a204c1b58deb1799347639980b1015e36643758a5d0e763472409ca51015a28f40f1859d08460bf439987e925a6370c0468a5d0e7629943728813003604a49164dc38aa21a6c047808d01221b7c35184570b423394499864b0c0e4b1452c40ad85fa02b47468a5c9b5f02c40578da78db21e4a69ec5d3222502b617e83710b3a108c05880ab012219f439d8a6514da02b4528861b1b9629342ea86e523aa473426140ad8cfa167405680ab011e023404885d31c9e3b0c3e4815b02b22f3452686e701b604341df8461148216a41a882071236321c1904d3794ba3b0c74248f38c32110c73c42fd85fa2974211873b14ca1ccc3f480b1015e38ba3bfc291052e103a17eca6908461ccc047808d012234f43d8898d132230fc41582fd14aa1dfc69b88f307ba1d0c1578a65081a37c40f186dd147a2904090906d1b4e36ba479c2fd14aa29a421187331a7a1ec44c28bed11e64b743f848f385fa2954534877f1a6e0f6c52491ff07b629241ef84230fd61ccc69e87b1131e396c4c688f1187e261c4fe80a1137a403c4798dc3149a110481892310a6a42ba6e1c4230e6634f43d8898d187e261c5ff869b13fa02844de84771966426c35686e314ca0854520874113a207fc07048f38d36) (q (ReplayFast.packedGroup 6 0x38c41a64bd797ae313290dc06724354c668f0832d262f0a8c98ac1ab07a14c4e32490b116b94c4603380191255397603383490d523974352530f8a524c362b68603105a17ec985c19f20d93d2e0e88f4aa613117c29a849aa60f1fd46f192de85fb1cec17e8cbea60b189c3005303a60215d42b9897d0f9e25da980d2ff164e1f4c58452ff8f9e1f6458352fd963e1f3c59052fb8e221c2c164827ea5f3019c00b8019124d4bde979870ea5eb1d64387880325e70b1c13f52f183520caa27bc94f135a2544454873b09ee342274ece9d0b514bbe292842709d14bb62718280a5d71b843524bbb8dc62eea974c12506994b9e1848958a5cb026404e92e389024b7600d8128a5b71dd440351ab8d663a8c30385530e7646aa836c1c720d94b5e365844109294b5613d870ca5a7202c3c752c585821e4a960c4730b7145668ac8ab2a57b1d1455852bb87e60fc45e6453b8a7610fc24a52818e2e2ac2930c0f901b148c63b28800a41f12dc37951ff933a24446cf51f1839a03628e8c61b1b9615443e789ab135226bc4888ce5185a396c6cf8d8f0b421f9c32484430326119c3978b5ca38b1e3c8e1c51d209146ee09c8aa4a36f07441a351b385320baa8cbc18713f545c611386a4a2b31c8c55b51378a562952879c3851b0533fe5f688d70fe21fb42f282b90a3233fa857c7191561426e28284eaa133081c54750958c0617ec0cf817ca11b01cc316508b8e462b1a836c0cf02f9418603388051cba2002812c067002e004a80fd01f15c9404632a9010a03f2abc90f8a80a0231a0c35b86b11539400e2aa820116a93fae28e85010a953efe1e786030bf6067c7ddc50b0c5922b60f188ad1a213ee611083449f5703a41a98d709f1b07940f381a1009a055a7c3c1a707a53b0e1b782289d530b1c386422d934e32441164e9b87e23a6a753c6390ede200274dc77110053a5e2a886b108c2110429f91371a113a4e16787769d231c5458c4e8f80ce006400b897c9d1b1304261850708a53a164158f5a9cc71c2c7ba4e5d839a2e72727c433098138ee3918af69c630b346a14e2d824e16ea713cd4714f9350e0338d429c33019c31d8fa1002e385601f803d069937f62a88fb89b8b0d5c6e24df186b6465a37fc30b0dfd37ae1af8f86944b0c1c5124dcd80ce066c03c4dc58d9e423209ec0250279370e01c91d0837b1f540de46ff8fd21bfa6d7c7d71fd5369e01b90108d4f1afc3534d9985e646ea6bbc3052389358e4f1901e9a970d8472e4d4786a649826a2c35120050ee63ea83b89a8315946b14d3f8fc243ca69cc4171f75347e2978f8c99bf19746bb4cb98d763852653c7d919a530263b4891c85170c148e141f7851607da5f1c2c504fd2f4629292ba96a3198c8db4b378e462c32538c067002e00644964a6d9f862c62534ccdf14c90eee06783ba94cb019c00b80191419298654f8225161d297607a80d894ab019c6534a458c361ee44c38bff185a2912528caed20aa2bea526c2df190e23344c94a4990d6245a522c7e70f3615fa520c865111a04fc64d823e947b0dac1954a298c1631024a4c1db1a7d24862b287ac918706d489f48378c16192234dcbff1b3d17d61aa83bf183a34121e3c04506ba090a1b2c42d09d107e618283eb068902be2d480ad977a1fc2055c2ff02420da41a440a185fe348c91640918202023e1b9832c811b174c035c3790f91019e0fc8067015a29c4404894880d3230c1e3406794da1c8c65c8a6900ce0d7c52080a106c9019e0358a3d14d2019c0fc8a6514da02bc3c2871914c21a6c3868df31972023c04680910f72261c05080690fa61f5452c8a4909ce0c0495e89211d5203cc6e64069997229a40fc806b147a1ee44c3869b0e3229840578df30f0a20dc03486050c3602ac2fa8a5122b626f62e8859480d307e438c8a610d3602bc6f98a6919721ee44c38837185a01a43f38c41074e2924180820f065d20de5ff806b147a023c046809101b604040798a51250a38ec52c40a1985a2ffc640806b147a019c34d81f914da299438c8a61015e37cc3c28cb90dba1ba41b98a5d149a456c32a80a10bea1f9c62083a7149247745288ba1088207ec2c380db066117d6302861b015629440808598814302b45388a6d14ca1c6453081f9015e1e1434d8df322b62934033806b147a1f8c3ea8b811492294494081010bea1662033c1f914ca29b40578785015a29c438c8a610d361c346f9808f011a01a40338091179a0f4c05087d30faa296452484e7257a2e3a050ca65015e29a41aa83bf106e081c52086e9149a19e465c87b9132220ac4c688f1130e30b4396872f00d602844de87e71e8220fc5b088a510620b5c023908a906f32e453487b9130e321c616872d0e5e01ac05089bd183a390c18c83210fce207c17b861b0163215407740af815a29c405880af0e323efc3c9482d8ada2f8a34acdad1f59106e1b985d102023d320fcca6d015a29c43918dfd14c902ae047808d0122186c3058b5114a101ae0568a710d36023c0348e2d14ca29b438c8a610eb21c3413f81f9015a29c4536806b015629747168a650d2a202453486b30f62261c6168c87132220ac38c8a610eb21a6c385882d148a106c73d482d86c229b4047808d00d2019c048830b07a60efc60e8d05174a0c646d3860b14920bc44038a590bf20e7a34aca6d015a) (ReplayFast.packedGroup 6 0x2c4457d86a7163d52d60e881c919f952ce19c880d0f8d52c67f98230a95f1c645854e2f85820b3c71754ada91e113aa53d447294d52ae6b28aa2a9533dac3ed8aca9d530b3c75454a7a8da2c9aa52d153164d528e3f8945ca9431e54a1f549f83a207242ff549d8dfe526e56594998e322b12a4bd491292b04e48455493833605f2a48c139159535b657e8b131ada2b7aa47c4b70b2952361798bfc805b00b43d8410982ae05640d08108a9171974342548995862abc87c8a80a90f2b1c55983b715095216574855115ed520e573865d15c952062b685b8a8ff2afc2a88abca8fb12dc25185b8a6bb2c9c58c935d162151ee31a85fea8e351c4a2e5479928251de71c94758cf61c645588207153551cea2e946d28e34284a33546f8f62519aa36c7cf0fae2c62a35d46728d351844c28c6f17da4dbc58c8d531621519e58b94658e322c8aa31c7d70fe1436686c8b16a8c33ea43dc545f964a2c9ca218aeea8bb3ddc59354578a5e515aa2dc8b91649516610388b8a8af0274a2ac2eb1c5d514e72f8ae4a8a33dd4a26cadd289a2c7aa27c375065151365938afb16322c4427b8cb8a3d31d148f4544b961a118456c54498fae4d72a22d44515f9511e3e787d1163551169618aeea887186c73c54418cae22e2940d281156550fe7ba8a6ca87b2c743918b22a8770c0485a54398e2e3a3aa1bc079286b137c3855433839a071c1d254318c523b22a17cb110c222bfaa16c20706a208faa0cc6b328324b7a6edc5731bb550ae10c94298e921a12a13c44119022ffc38d94259742400e5b88587200615faa11c56720f238143004c158b32036c60a54218eb61d74812541fa2b61c2aa0ecd9f0afe154c578541b82f233f2a0ccbe70f6d505e17d887ca82b1da440354138f520cb2a08d3470b8e49caa07c5b90b7611fc08f9024a4eb07840f19274a81b1794a05c8d71309231e46383e49faf040468d415f82be3f5a803c35f200d4e2e23b938aa81306740c054078c7618e46a1540582320deaa01c1cb060a0e947a5829d05013dce5448f73163d50065628717158d420e3029082a79f18ec31c93ff044e4f3c3d493d70d594f3e11393cea7ff0c1c00b822725d14ff61f8931aa7f700fc1a653f998d60592960c5c325814fde45282d6a7eb078c1df872305ad4fce110834ca7e308045ad53ef87e20fcc00c41058b2e28c408253ed9f424fae110834aa7d316640a28590a7cf1b8c2388b34a7cb0db49ed53e38dc62eea9f0cf1315d94f469dd863b27a14f7e00c847926fd4cc61f9812306992eee3b99330938b1b8c112847717762cd435587a7279e4f544e253dd8a56201a9edc3f327b304741a5527b8ebe49ea9a9d35315ed4f5e23e8040a7ab049c9c153d3a41225ca9e8d3bb0c72005a9e7d249069a4ba49c19399278e00f2924c3f324914f361df8408a79738c435453c98e462c9a9e3c47d0d594f165e193c3824a4e629e0ce070b8614847b1503fa07e2c829dfc1d10a5e0b3c9dec017003225da9ddc1250ae217029dcc76d0ed640929dbc7610ec640929dac2d30f292206440883a8d4318ec09380990d424dfc2e0857101254ece1d38be0a763139c97d53af85fe0d9c77953ad88fa11fc00b8040a757006400b8980a7534cb453286910f4e17029d3c2271a92170208bc0b5022d4e963058e20a747203c402507198820e243029070a6b70ebc821935b11994e863b3876500254e7e3918b1085db0994131829f05d94e763b78806a7370bfc1b38fb8a733199401e4c07980e041c9cbc073041d4e5656e93938e322b5a9c8c86b13454e3e1b1804518414e36352822714d14e2e37186aaa713147c2405387985e31029b0d36115e94e1611383f106894e0e3b9877520494e0602985d702ad4dfe7d0856f0b814df63c9880ea6f71d741738792a4b31d3492c52538aa2494c3d853799dae200c3b29024a6ef08941a44e5f8f9e186c9bb87e71cbe1ed44c2898f17da396c70087f09cbf0fdc2008e5ea6ef186c3e7899d132e26846378bed1cb61ed43f883fd0c954dd63c682a4a6e34dc42fe53738ace33f49b8c5fb02e6137c03c536f8f9e26ac3f8536d880e324418c536b86e20dbc0274c038b8a300a9b4c6eb0b9e4d9e1b787c8a6cb1f7c3ee8ac0a6c7173c3728b56a6c31c5c57b535f87e24b6a9aec7451d2a35a29adcc2d17c1397e72f87f0a6b3458c3d953578eea200a9aac4cb16c54d4e3918afaa6a31e9c386534f95ea4d3638c8afaa6970fac0fc8807069a0db47b253498e322bd29a3c5650ad615a44c0534588c237425dbc297176d4d0e1cc92f2a6831d6c3ae8016a67f4cfc333892aa67f1c2c38882c90eb64c425f0c5e114422f8299ec0f513794cee35986cd15314ce63668aa080cf181c582401380ce004a6a4c0671a91344e0338d12802f019c00b401980ce00627d0c0671f4120860338820809f019c027405180ce01425cec067173901e60338078a66f154492087b4a66b0c6418e867b032613f441d53338db61d84998c4750d554cbe5838c4d164d4cb60338d43002e006402086aa9bb30db46ec532b80ce18a43138078a65315a42b5803ca64f04040d181a523c21eac2ca532586aa2ce298cc36902024c62991c36d20094c861a991b0a63f019c00c897a9d8b019c31a86371d894c76033931d0c7618e400b531d80ce3e844bd531b9006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x516ea2d82cf07e9516e1ea86af1ea2545452a82c11d52541c04a891d0ca61ea42fb86ef01b20ce412e81fb28b652a4850943c9c5f159c3728e2f2a3707340e48093060e0362a60c3972942497496c84470966142c88794c12a3522fe45f8386aa571ea42fb80d8939b0efc4e6552781b2024aa8dc3f307e254543b79510aa2b3d44a88ce8f29b7005c8f654c1872e528492e84b3097212dc285910f0c0a1d6459f84530c52163c7a8875917361ba4a5fc3f307e2079400b931f262236946f58938a4bb142c92e8454a9435284a5f81d12a2a536ca5f81d1072e5284a8885890ace142c887862f0b7a4094a6083970a16443ca8885670b12536c2de86e51dda0cfc43454dba94253141ea94da9c5f38bc1fa4ecb859e3b2aa5fd4a1072e54442c494bf2a361b94375949d2a43203464954bfa87e5444a8d84b329420e5c35784332656163c36d86e928ba0f5440594bf05fe51baa8dc3970a16544492ec56722ba4974227546fa98a51bc3ca829f05420ba4197949ca8df1ccca3787eea943546c31a94e10c6a1ffc3fe81d12941547600c8f99802e3e62a8dd5110ace0e5ca8d801b08424772a8dd5110ace0e5c2c4858f0c52142c22784b92a365484a8e86df2a4d54a66fd817caa4f35eca92c307012d5476a8e952513321dcc2948dd323b9549636d8668aa471ec44c38c2d0fce27345445521aa3e381400b91dcaa3f026c0e48e050c0554761ea83f303ca1eb46d283071272249c4be897b075e2732a8dc3972a2218a42b3809d01320b3c702860302fa20046fd86df0db6203aa88c3970a160f3c9078cf9233e115400d8573096e42e4a888602aa2b1914a89c09d07e95446a8881d10ae60fd40e8809d0c8a3c2c19f85bcaa2318d49f7550b928a2e0c605898d2a071ec45758d9f15f14b661e792d8a9e31b94a1f53bf95da2bec8428b22a5b333e42b9925d8036477630190b9833e07240be4bada4360cba1cbd5152a0652d45d690b923ba53fc1cb83d50d5e4b64223897d24ba25dc4be87cf012e544296cd4b529fe159c1ea915d2a2e1804399852f277e0e6400c8e8f0f9e1c444b3950d0ca6198c53887f71356378444794f1275547761f38baca173540ca5a8567175a0e5c1ea84331bb62e149b98cfd0bf6025404b827b0722457425b84b31d1e545496c870d0ca6198c391801d0dca1ba498f892b2a16544c9ba8b83042226348ee90b912714b664bb8095012e3a3c1ea86af0e66546496c931eaa2b0fac5d655138d5e19ec39181fb26ea0072a81cbad072e0f541e7949f1c46544ca8a95170ffe4efc29780190d5e114404b897d0f9e540ca8cc6e50dbe1de2a8bc70b0e1e1e9c1cc8600aa2b0b3c59f8094aa2717ec2ff87a707321c42a86c0172a0553b62b694ec977315d45dc8016a2b7072404985750bf92eb65d683972a1a52d48ad83f4aa23428498f515b975a0e5ca8694b50ace2d3474783972a1a52d45d68567169a006400b8a5500823024538865507aa10cca8787ff0ffa53848ad84b72a1649744bd550b8032005c35788b90f6226444158723003a1e5437482d31256081c5e6927322ce24e28add15b2a16113aa87c5670bf617f48ae94c7291d2eb61cb950d296a159c04e82cf2a0e2cfc8ad8095096e128c2ca94c7018e33f45d683f10c8954361e7949f2a0e2844a6885fb1a3e14bc8cf950b80ee4bda508c3cf1422006430084530f4e542603b92faaa0f0b3c7d292f6aa0b378c6a9550392f642844bb5501970a53bc2fd54ff802e149c71154fd860a3ad2711c5751c4538261818e08a8f72b5c54d8b0b15ea51ec54154fb95861cec56354f995922ad41798388a9ef03ec07c83cd054a01e2a7ac3b7151152b638b8b1ca8f7118487750d1a1a2270a823c2f3208d51c609c8acc872f51ec2b394ad284605eca7785fb072e1abca3854f390161e54376547187d6159ca3887ad084a31e4a78c5c5187551c6a5383d528e153be7028421012d426684c8aa4a57b4af455754ed8c5e006400b8c3aa95b50fca3d94b5295a0fd416782c129da0274a7086450f2a202c76494c7284552c6a588d82a9db51ec2b3809d1c0a17eaa75c41f090153a60678128a9cf2c643a28b10a9cb53843ca87bb101552b6a3d9423039252b431a87ff0ffa5384a50d4cf05825282a71c3730655538625985070a9152b6a3d94230392531c2b385fb0a061084a5654df8f1a1ba410883cd0549537610882a4a9af30ec63c547ba8f650faa6ac017003951eea3d94d529ae0f3c37284510ae6109430083970f59535ea6b83d5294e536e3579470a9b33e644be54d7879e527ca6994cea9ab51ec1e794c30c0205ec1cb8095084a1eb2a5dd4a728ba1fc44d58c6f0f66519aa3dd4bb079e527c1fa83cf29a62844a3d54d38c6a17eca68c5730aea025aa3dd47b299f0064a66c01729973e647474a118032005c5088452a8df26ac637946ea99353243ed87d71589532656687df163552ee1e794c30c0217eca5d943ea98f0324a4954c59f122b2c3ef8b18a9770264a5d82c1059e52e43ca86e529895276a2e8139293a2a92a62c7fd1015530e2b985750129530604c809d296616cc32254bfa8ce3ea43d989871902321ca3b94bd95962adc4d38aa0a977114422a801b142152e6259850708a952de03a807707a1483e251841f08a147768ee927306e6483a353cadd1632) (ReplayFast.packedGroup 6 0x563ea74877b072e1bd437784a32a125644ac79414ab231bbc3319497145a4b2aac7c6631ea600ac31b87f918121c341628a64aa13198ca8454e98ef650fa009c01304420d141a6836d29d156363ba82230d5955be403958b0bf552eea5d9466aabb5574a11956f0b29562e2948e0494230a74197477b8ef62844ac2c7a70ace542622983cf2a1153961da838ca7f70d3c1a54a1194221dec21986af27f6142c67c858f2656113caa984b30db65394ac287332b161c0ca999588ab17024c0bb8603039e562c18180d8ab0b539440595870f2a024c14c870d02465522a72c80b29ca1d6cac254e58f2a0a6414f82e505421c3438787a909ca0cbcaac53fb94221dec9fd95530dd201d403b850308a255a4300957f21da3de49a0870f04fe165404e82e729c9549eac38cfd039e549aac3c177012550161a68345280a00f29fdca110ef655f436d84b7072e4fecac38594ab1704e45648acb159a3ea47b5900cab0f10cc35795872b1304e45648a8f21322b0c7d487b3172b2e5486055858eba4d049de931125f2561498f5559aab23a3aac3c0fb12ee24ac493897b2b0b52a481455838b7a5606092803caaff17ecab78600aafb4574379957b8eae37729fdc453079e01d403b85fb0c02072c7bc8eb320da4d043878be3069928463bd8a110a16443c22784b31ea20e5c67c932b2aa64feaaacc01726224be498f905917994fee3ac93fb254218dc2f88fa50025537e2fe950f0192024a508d57b0dd228449fdc2ff060e25644be892b124e0ebc859897a94230e5c3bd92a10c6e1d64401957b096e128caa086e9169a1eb4abe8a110896165403c94c70c024fec38494dea7f749cc07d8f6527f528461e78a110e1e18041629558aafb01d4229859501fe040c07c837b2aed55ee1cb877b0eb24574227870b0e1e180403a80770f522f8caacd06d069952e657d8b111a122b72a2bcb5b22d91deeaac94570ace15b42ba8cf908a61144a5c83cf0db61ba43bd4f978f560d341a283691f2d55e6ab287f08ef701dc03a8c790ef555de01e83468ef717fc0be809b01321deca2a556f8396531aab5c34b1eca03441a254bba99252eaa37c2270699004e00b80131a860d32a2bd46f2ab20e5c357956b096e128c25986db0dd2515ca2e95772ade519aabbd577293a27fc63c5577944a30eaab7d4c9069e52eea5d87b3130a2fb4ab7545799f2114c1e7860100ea01dc83681cb0b7a515c322556ba99210cc357915d089e1144a2e807509da4c147bc906d01aa55dc36e956aaaef1bcc1a68693145a5272abad4670f6255ce4c28bed2ae31fc4ab7c7ed2aca1d14ab6c719162155aea338e390f6226344c28c6f11e22fb48ce87f10fda22e4012829529ce1c645138ac51616334c7608fe2aab72b1484c86570cf551beab48fbf0966556440594c90d5e5174aad94672aba1814a375569a2ba113c28585faa8df163c99587b128de261c6168e2f2acf0f6c565556587b62b12aacc3972ab24a84a619560aac7081c55b55618c6a18dca67555f802e05f2aaec5fb2a1e026c7025559872e556433487ad2ab7549418380950126532a522ca4515cd556636d875f22ba113c2288803100e01d403b93050f1a18dc31a817d1d66005c14182d10d261eb2a8cc207288138be3f387191dbd27364e6873b0e6e2c2a4e6cb0d0e8a2c521cbce2f28d655641cb850b139a551c717910f08a6113c2b3932b096609ecaad951909ca0fa41f39510aa331c3c16795190a5e335c04b555b87da0fbc7a89510aa9f159c601954f0b7955661cb850b139a551ca1f555786020842aa3c6e5089d54fe16382c1054954e61f68635003153f613d8710939b38bc4e6946b884a53f24e6c3972a7e54e4285946b2aa6163c2268e2f08661abc22784b90dc618a430283d507d20794aa38da5139a50f43d8898517da1fc43e795559b822a224e6cb25164e2ae44e68a8aaaa71ba4227554f8c5e4092a35d46b2a7e553c717551f83a2547aaa8c7ad061230eaaa7c567060a1bbc3d6954d8cc650faaa5c8b912f551ae1cb850b089e1b6c25984b92a7254fc995858f0c52113471784330d5e202c765954728d555263d49526a8d70f541f4830503ca36941bd946b04f64a7c1a49421a04a5084272870ea8d751aca2e5547a6560c0490d8bad03f60a6c1d1817b12f624b432a88b8aa8b18c4aa08b9d10013d4631a876f1ea1550e3918a38aa8318c4a404bad86022eb2a9fccf9072d54f61cc8602aa770734812553987d638baa9bc5f10e1614bc3bc444d8b12113245fc7d5075e22fc72447ff8be21ffc38555359592392455a4c3198621ec28eec57323b954ce3d683030125477600d84e723b954c65778ab9280322b45455281a5025002a97caed0aa22bea940ce492501540e4888c6f2a0554b6576908515f554ae0d481ab065d54561b38c2299732c6456e8afb162232e458f54c19d66180aa5fcabd15de1bfc55454a1909a367aa2dc36918454b6638b89729c5f0e5ca508e2f03a217c4a8392d9167e14bc00c52d9a9420e5c71785f12a0e074496c85890b1e18a42858605089e12e4a2d83f503a218d4a88545b83a21b9437483f50c6a52fa96cc50b19f2467c68f80189c5f52841cb850b221e10cc92e84b7097212cc96c85670b1e111ca608e2f28b552ce8458acaa8b7546ca2d83f51d52541c04a94b32a55)) (q (ReplayFast.packedGroup 6 0x12dc2c6915d089e55a49828e230a0e096c5ba94d884b70c0435786f32c5238e412d81fb2a95096e37986af065a023c1a7825b0bba18c4a79945d294e1ccc8069466ac530c044bd8041007a25f44968655117207ec197832d011e0e541a785dd12721c3c6a5882d0e661f8c8068976ac4b1deca218567072e165408180fb2c4a58ac8ae90ed2c5a1b74abe80952c5158b6a2185670b2a040c1cb877b2c4a03ecb1593af0de958ae180844b243601e41ce8c6304f609dc0bc962992fa025ca8e5625a886159c2ca80fb02061dec180839725965894281844b0bf61bcc4be871912e6535cb13c03f2bd21d649a556258602486c03c839d04f65362a21ccf92885576e5918b2716222bec58c8add0f621974aed54438ef60f3c711845128861b94965561b8c362b9aa21c4510ef60f3c71194430db64b2aa21c45309da1dec22883cf1c4610cc357961b0dd2510ab06cb2315422c443a2960c948b2c5c54d835f1489588e15f8794ac4319ec45c950b15d6186c591544392f625fc495892d012a00c4485897d012e024c32a87b10c36510c4c388b90f3615542ab8bff185a04f42c381930fcd587e58b8d65153558764098b62ac371dec1e796199c464b2aabbc36b2aed585e3e7900cac1b0d7c80653618eb250da3bcc70b29be1de23bdc68f0ef64d84b0686d90dc2525c36f915d089e01d428595f70dc258442c687c113e958562ff8128ac1b1dec9b085670d1e5834372954722ba01d403b850b2c2217142fd860121da3de43228dfb013a1d6cb094f6f813a3dbab06c77b26c21a3cb06915d089e01d403b850b0ace58442e285fb0c0243b47b88f790c8a56446fd561384fe1c3ab08c5672c1f55fc2ca560d8ef61bac34794970d1e1dec25b9520ac0f089c1a255fba9d248b29b0c68f0ef6114437286eb292e1dec22886eb08a601dc17f836b041e52dc1944e338ace55fca118e050136531a5fad4df255638ca4dbc55126c11a3e3bd8397136e1b7c8ae844f08a201d428585672bee55fc3d685950d1e57ea4dbc3970ef626dc5fa9606ac131c0c3d656078ace4574227956900ea142c98286370c6a55fc7bc955f0b2a37ec3b895fb8f76200a5fac3970ef626dcb0395fb08661abc375960915962fd458856098ef60e5cb0489b6ac172a644d38aaeac131bacb0395fb0866422c59b8723153a2acc5f9c20717e6269ab03c5670dca551c40492a122ba01d498288030c6e18d43b3955eabf7159cafd915d089e1bc403a850b296e0dd4afb957f065557ee37595fb0b1e580e17f836b13e957ee25b85670b2a53a4621520f8e66392a4dbc77b08661abc67c845308a20f3c90784b70dca1bacaa095fb136e580c84c8ac3157a2afc32a9604ac073c04b018b1115422bec55b8655040e58162a88936ac071f54af5899d1222367c71d55fbab9626dc78095fd0c362fd65508ab70caa081c5fa89a6936f52dc03a95f700ee57ec3d3957f136d57ee03b87ad0aea083cafd4c0195762b2c5618abd158e300455f5601abfa2b92ac7d58f15f557fe30d8b1eabfb186c58855fb80ea52dcafcc32f06520ddc08355f78f5618048768eb2a1e743cc62055f59ed61f9a8afcacb164e457c55055f398820e143f955f18e761fcaaf7cf6b0fce0ebc566922715494e1e9c387b0abdb384c58c55eb8fce0ebc6828aa4abd35504786852d090539f65888afb163e39f456e55e7875e0efc5524cb9a98a578465c55e5a3fe3102af1c11d204957863f38edf0e2e310456355df958a2c6454d8231150557760dd8b4482870d140a1834cabb71d145f3888eabb30f6c55d4a45948a2c62aebcd43204a0d2aaeac52b0905574e1a78330aba3036c09d55cf958e1bfc55955cd819e00f260fc56d183d572e565861b15795726840945eab8f0f6c56145ff839e071c2ff5081a1022bbaae2c7f316ce2b2a955c4e525554aa627292a8ab870d5455c55c1a5f2360c9de55bf85fe0d9c19455bd8e1a02543bc55bb8bfa180431a8e04ab7306e40b3429185221e0aadbca7b20022a4aadacdc715310ac61c68389056209ca600c53f08c24b0c6008494a9cb1f54a7255b3957e563c7244bc5978a272aad6d0250699510e98f8e8f288625faad5cae515c2342456755a780e605c404a827eab1f186c57048818fca192a105c8810415561601681951cf1490692087b0a32b46543d95509849e53a6063803c8ef753a4ac2877aa9bf1c2c16487108ef753a43bd86af2b1e5424a6f943d2b4e1ec44c28bed294a360c84555a3a9524032ac8c70f013a09faa6fc77b287a1deca74958f2a121bb43578397096e537c25184b31ea25504ac886372b5656b4302932b0be256c4ad18e8eab631dc47d255ad8ef653a4ac795090dda12dc25184b31ea25504a6f8637072e564422585952b5a01e41cb95110ee20b8c13c95af84420b42ad6c0f92b5156aead5858f2b4a4caaad5c59501f656a604a9592ab2318dc67c8453079e01d43008eb30025537e3bd94e92b1e5424ac886ed1f7e12dc35794df0c0a163c99595a5287a568cad3cacb163e2c4459387db0e7638a2ad2c20d2a29537ea6f8594ab471ec44c395a1985a566aacfc7e72b3b1f54845559b8e4656665638e491565565e3b882790e1956561838092ab2747b474755918ef60e5c9d155098dc63d4c331950922ba113cab4870b260a01d43b681cb2abd) (ReplayFast.packedGroup 6 0x16f4090962128cd51ce7bc83cf2b9211342238425083e10442f7860508661abca3995610ece1eb417f95f8ac4353143d88987185a38bc6a58a88abf30bc415390e928ce38e4a6287b1130e26344c78c2d11ba23c44a78e5b2bd646744f98a3316322bec56e8ab7162222e432586490aba08047098ef1036614545a354738d5e51caae4c397079e568e2f9932b2a070c148e54f79889a10941e785f108661abc59f92a929be1ccca3c80191ef218dc30295c9277e1f3c3f6950313553de622683cf0be21094a6f92a9003218dc59f873316b21814357932b04f63da417f8cf999f22c8c55b8b2706aa568a67ccf6b2bde26744cb8c6f17da1ec43f68b24889b0f3c1cb877b19f2142c22985f3089a17bc99591cb06120254ab094d699f30f3c1cb877b060a17cc1d2827b265633e21e7c3cf0ae610847bc85faa7f74fec55b55bb8ba649caa3cc62f0c660062a35c6330b8a553a9fdcadd15da2a846e28a889ef30f3c2108f79084a4aaca1f4f79879e108421292ab27f65314a3586e50dce1b642b9801b08661abca3c845500ea01dca5b95f71ef2083cadd945d2bf2556eab8813913562504aad5479872e0f3c00d842128d6109495593fb0db21b9c37284330d5e58842e985c50f763d94a3c96418c6a18dc4018767003151e66219478ac430f3c2b98421084a4aac9fd955ca8f35174a62962128f226acab856238c6a2d9400c562196322b745888afb2ace1d148858e12a8d70f3c210857328d617ea82ec94f20b9457ea3387b122be2614b0fcbed0e3255e2ad7cb1915062ac476f95651eb554b61bd8346a9c31c64b0f5473a8ba51ccab387192ac951ae1e7842508424aaca1f946b0c6a0f3c2b9842121da0064318842525564fec00d86011ef201cc1418183298a107c208839708661abca7084470db61ba471c9621004a29145658a3314d62c8c5768aa115f654b410281ff06be18646928b5b05f64cda522c7191dbe2912a70c76729c255d617395aea9c343a4379546b879e108421292ab287e0f3c9fd8573084243b421292ab0c02006c7bc8073083e55d436e880b28d602743b194e12c461ab2abad4c50d5e55d4a2e563d8eea43a2b18caa9040e2a4ab16c8850439549ea938ad6ac332ac45738fab15055636ac686f4aa97552c9ba56178e322532aabc2bf0549552eaab839c929b2b5c4a6952795ce2c2c57a95198aa23422a80d0af156d51ae00c82eb26b94feea3583cea7a71c64576535d8a4214bc3ca52ab8ae643b4955933fa9be00624e6cb0b16362b5c57a8b15139a13dc4474b6590123b5a281d4a726b90f3e28183cf2a321deca8093d30db219a47574503879e54643bd8b65170a17ec281954725952d963bd93fb16ca549c3bd9619072e1dec1e795190a4e3aec8ae86df07261eb25b2d5190ef60e5c99f937104f62d92a2ccc832c614cfe9fd83970ef64cfcb0c439b8e220e6c3d653fb879e1dec372915d1c461b9c49586d9125a10cc12d8959040e430449e8bed12fa025c04a803d007e5464876954700ee01d41cb9458879f58b4aa595190ef60e5c357963d079e4fecb0b8ebb1c4643b404a80972a21585eb2185032c2e549eb1f92caa7f70f3c3bd9619079e0e5c3bd963d267f17e41cf830925950f3e1cb877b2c5a5464357933f079e554c2818e230c0225ec1ca93fb0e1e1ccc3ac8977201a38563e7897c879f4cfc1cb877b2c5a58f4aa5951904b61abc1e787a91d76388c70a4ebb8f5217e475d43cf8866590c28183cf2c8617e418283a504f609f403c81a7172a549ca7f533fac5a54643bd83970d5e4cfcaa9807500ee140c71190ed12f600fc01e809512fa025c9fd87b3130a2fb4a2cd4592c531ea41a65459a6c250dc9de873316cd4cfeb1e962d0ef6096c1cb84330d5e58a432987a9073a0e7c7a5870902f64cfc4bd945912b158a6aa5963d2c5a54643bd825b072e1abc21996292c7e2e52b14c4332c5217e41cf83091729585eb2185f925560e4c1d2827b04fa01e40d395bd2c8253faadec97b125a00744bb897d27f61cecb0b439386120e4cade56299c4643b4385933f12f625644bb897d0e6658a2b21c601072a1c42b20c1cf01b158fe31b830902f649b4a7f563dac5a54643bd8b850bf617f428184e502f258f4aa995a8ac7b096c3bd954b08661abc5c28b9592f62564496892b28c2081c5ca563b85d61e52b1cca2306aa0f7c4218d63113e58de0f082d6ac6b519ca308987190238e4a3a91f70cf558b6aa595190ef60e5c3579501207a388c4bd892d12e64fecb16877b2a32540481e96339c460254ab053d3a07a388c9e956319a121e7c344562f9f524032b16c9770e8a1f5c80653fb807a00fc9fd557d8db61b74abe562b86121eb2b14c7cf2c4b0d64806554baa32552c3bd95778cc63abaaa5c77b287e1b6c8ae86af04b61b74711954aa34f2d142ae91a6aac7510438c91f6aa9710cca3d5519872e1eac2ba8e14a8f725ec4ac892b2a3225caa21c24905a147deab18aa09e372c7c39b8b26927f24fc4eb458dabfe2ba212dc77b072e0c04a21825b0a16163c995921b1e362eb212dd4430ef60c0412d947b096e16343e0915d089e0cb47118077041e47dc4be547ba886159c2ca80fb0ef6096c18083972aed3b4e52f8a2715ae2c2c4f38a8315363b4ca3d54d9a4122d4212dc77b2886159c18084332c4a))) (q (q (ReplayFast.packedGroup 6 0xef4204518d840e0d643d98987190219ec21d898d129e321c8b096250f3a351499a918d063958364718444a04f1d3c8135469a94e1abca34960d163151a63579461130a2fb44c6894f130e321c61694a728d23ea438c8a5f144e279c5858ab115360e4c40983df0e5e1cb41df8207064206545b08cd31689594e2be8320aca311bc020564f86be0d845394b93972634aab26c0fb24a1592e3f98aa4ac93043c6e156478ba22cbab22c1190079590e32f8682965f159c59756418b8212ac2dd514fabb64cac8a754778ace040ca3b5635876a0bcc1c355f982ba53e2aedd32b19f9574e778905515c95726ac48adcab433cc468255898c362b3aabed4ff1709558631a9230aaa70e7c2f992a0aa9f2b742308afa934b0c244d25543860a0e8a3bcc4e708621c2c2968778aa0731bc6b55477a6561662a35c46f0861136e2b985fd0bf605cc26d8078a8a305ec5c291cb073e180c99581ab263f141431652a9802e4c7a917c75d245d457e5e885c093e3006481289f0a21f13943ad870a91871fc43f682b90c0a4cac3f3864b050e230a846c5910b3204042ee4cf9a3964caa259c1fd05ea085c424445589c20062229c0772119113663183a3058e0a021e7c81911310e5e62c8d62837f096c259844d0db20e5c0df9415287d06fe12d84b30dbe1b8402983cf0a161154314856722ba1134301845320da163c2c4844f003605f40df81530db2181467c8b3f0e66553a67cc6d9287d12ce1cb844d09662014950880e8ef715cc00c81790c0512ce12d844d079e142c30283970d5e443c229877b003615cc2108603033e41b40be8c1f22be2cfcabe87330966111c37a93af19f112ce21986af277e1c8c259515f8d5e5324a2e943f0dba457a229c3cf089a0e5c2298567265651442fb91cb28d61ea4954545188a6159c12d844d079e4cac301817b28a251dc21294d8a8a3114c2b3825b079e142c36d8eed1d5d4aa613d92a8a40b2b948428af29bf32c3c54f8df91569096e12d8453879e142c2298573089a3efa7bcc3bf15692cf67bc82288d1f2c94af98ac889672c7457494851cf10e6e29f8ace870b0e1457a43939636489c5584385962e4214573425b889a0f3c2858605072e10cc35785670b1218a42c7932b04b60e1440292a1100e1ef4399910f18060e4c347801b0842111c30186f120da05f404d8099037e1ddc0aa8b5900a20a7414c829b0662097410a839b15f62b7458893a3167a39f21cdcb3725be56844a54393889a0f3c285910f070a0e5c950932b0ace0e4c25995030bee50fc0bc817b240a3d441cd95431d1d0e4e8ae8eed0c060e6ca1f438584b611341e7850b221e300c1c286290ace0e4c3bd801b08421094223860302fa026c3bc945087270f3c1c28397287e4cac1c9827b16b10e1612d844d079e142c37286e71dda45743148567072e180c1c28eaf20da310ca4e438584b61b948ae83cf0a161b9c7769547265616243028b3f29fa37cc3998c9307094e8e32a888e870b5244a388f6b2bd60e14ae2425b889a0e5c12d95532745556e3ac8b3eaaa70e5c12d844d254152ee32e868884b70f3c1cb825b0dda111c3bd943f07274cac1c987a9239605ec9654393a9fa09ec2fb84e523960e4c1d0425b879e1624226850b04b6443ca404b95808200f42df425b879e4cac2c7850b0c0a10cc357825b088e1bcc5ca8e3928ba529caed94670f62261c4c28c2d17da38bc45c81fb16ce34145d692bc972b10942108b3f16b253f4399829b2a2a33e212dc3cf0a160e5c21986af0ef6096caa98b952c6951ae30191cb061253ba5cad32b04f64aa43d491cb02f62e52954d32b0e2217dca8144558dbe1152926c29d0e21113622683cf0be2142c92692a90c6218bca3594bb0dbe467c3bc943ea97751ac1e7850b08a951ae9548631079e17cc2f783970b124caca3584470ef6472c18494d6a8d70f3c22692a9249a17c4285910f1dda52eca355557953a2c7c5638ab3150a081c1ab8014aa17384c2308e9ca5534aa431b8635249a0f3c2f8850b2a16467c22994bb0031542e92692a9079e4cac31b8635072e17cc2f8950b0d1e0064ad8943eaa17472c3d49477a9fa50fa954d24d089a0f3c2858f6f2552467c22a86df2a6e50fa954d24d287e0f3c9959477088e1134a8586e100a610942c78589249a181459f8b5925521ccc13d8645039e07140a9954faa9e2c8456f8aa317162a2aaa7d5c5135e396caa78add1b3a2c7aaa7d0f32115542e1e7932b28ee111c92686af1ee2542c71c944d139b1c644e65477879e17cc1cb9476aa170f3c2f88b3f0e1e09ec3bd54bba9be50faa3bc77b23960c2463c524d889a0f3c2f885ef0a160e5c21986af0dca1b9c36c9547221e3bb422a85890b1e51cc92686332a9e537c7579603294e556ca2e547390125902926c3cf089a142c37284550b1e1b9c77685ef249a3abcb01949ca49b0f3c226850b0dca1154995858f0dce551c36c86af167e2d64399827b2c0651c409c95c515762afc9268ac29ef30b14aab4a4585fe3c2a226cf79287e0f3c285844d0c5a06ac0d480731ef217cc1cb84330d5e2914318845528ba1b6c374820f16ee5624ae994ba948b0f3c285844d0c5a06ac7bc85f30c0a0e5c21986af08aa1b6c37493bf2a1629146319476889b3de4a1f95c9079e16242268f79083e17bc30294730d5e) (ReplayFast.packedGroup 6 0x2a7c55a8b55037e317c564830528d659cc7b7935d0c8a07440bc8f4b23964cac1e981a724a14d7640584e50eb615149ae870f05325152b39c3050ace59ccb3e96890eb61d74954969382f2472caed568992f659ee3338eb8ace70fa41f392a909ca1d6ca9ed53d0e1d51ae2e196730c6618bc954875d04fa48bc1f38ebb0e1d2d5644081bf16a93c562b6817b0612514461e83a50c6609f400b4b5599862bac54f8ab5040e2c8c58786f309161df43578f7906a2317c3978ac9060a2d542b68f0f0e5a51ac4bd940502f63c525aacaeb1646299c51789ef15f2154439687cf0caa2d544d58cd32cf52d5645791a523822274190843b05ee2d52b3ec30928a159ee3e7899d26de523e1ee96569103330c59181bf153e1bcca479647150e2204a588ac89b1b01945b089071b1959963a784670d0536365a285411b192206b4687cf2d1e0f543f889af1362396c4159647150e0d740f188810811523e6618b0f291e1bcab2ac5410c91523e5758b23291e58be564861b21e5523e54f8b230e5e1f3c245877d0d5e0c0430d872d28d65a3c03b84df0a8e523c399875b0eba1fb495489a902f230b4923548f901659eaa35c61b0f9e299c51789ef07aa1fc44d589a9135e37846168e5b2cde3f9c0328b61120e51a428783e907ce4aa2a34cb450a82076c326537382f625ea814d32b26e53c3e33384e728d53736995856728ee040ca474cc38de651a4787968d0d5e06fc6e68a9916221f3c8148139155e2b0c10383590f6640344c389850e6630b46438bed0fe20f54b4883bf19860c82814cb110f9e06fc357964715020d8c3d9898517da1fc41ea968f2b8d3736a348f0f037e1bccb46877d0d5e122cb3e8dcd138e281c51f8aa12d0229ccb2394612c5e2a344c38c6f0e9e1d449b78c2d0e5a0f7c3978f4116c53736b3e86550aee122c6e6813928c23ea4b178987131a26144c789910e9e1d446408c3f129e2fb472d882b17f65994b3387f107aa321c64086f707be2d144218851121224048148acb156e47dc8609689060a13f417b96690e620e9c02f82db005e264c07750298e5a1cbcb2a4dcdacfa122cb2387b10caa261c4c689851902253c5f68bfb2cce1fc41ea8dcd2d1e40a4523968114ed59f637b879d0f9e27cc5358aa11aca26344a7966f2cfa2adc8fb9688acfb2a846b289911056263c72d835f14d628cc4f9830b1b9a591c5448dc103c643ac20481972cf95a066b783611b8226144c7900d0c42187c5f68e5b0e9e1d44b4056918c0a4cac3f3827b074e2f4ab47c301243659a2b46c4df0a8e112c313850caca70294053840ca92733f46ed964d24a2561ca494f0fa8d21bcc7878a9913c6288c52d848b0efa1abc58887cf2ca613b426f8547037e143430287b1130a263c6378ec117da396c3f687f120c65a32b29cb1115ca1abcb29568d8e5e0ae4b3056538f9e0d7c6b29029130e26145618c81185a321c5f687f107aa0c14b3483a724361f9c557907d040e594c33d568b802e4c42b44c35f1aca261c6408c870632351486083bd09fa257ab43c5130d055a163258649036a210c48084f90a815a0e26f85470a193c3e379848b0efa1abc78789c7140e28fc55087cf0f6226344c2898f18de3b04396894f17da396c4098cd32d031cbcb3056598e5e59643f8567f87723f8a685ca3313e62adc8fb9233218210ec6855679920215028c6c0c9065d3c3e32a94690de6122c3be86af1aca261c4c68985131e32044a78bed1cb62fec12d96672cde3f347878aed0f9e1cbc3968cd30fe20f7c5a2884312025952787cd65131a253cb3786552cce261c6408bfb131e396c5ff835f0dee122c3be96790f361f3c8c68ab7201e3edcb3e83df0fd6373434184df0a8e143430286490a263c3ab3ec98517da360c4c8882b0fea59b43a79050acf3202c6b2835f0efa4034b3c873300ee137c2a3967ba8aa1e5415e870eacf319544c6894f2cce261c6408bfb130a2fb437b87f12cf61cbcb3c5669873e0e740b99668acf726344a7966f0caa599c4c38c8117f626145f686f719a61fc4b2c96799b9a463455b5659985a5962b3bc98f1cb6078c8755675821a04ea4cac667132959ce2b694810b7611bc0928b94ace318841e187e6acdf08643a892de9b9b0f54ab3830124360e741cf827b041e3734197566d932220ac5db566b95da110c27f93beacd309ec03c5255932220ac4c38c2d078649543f35667807200dc344566594860d648ba56638ea259761ee87eeac4b137c2864e0b85b6382a770c3c51dc151a6379877d0d5e51a4b12965d2cca26145f694a72cc62c62b32ca9b0d5e1ecc1b193351505598e58587ed0ea2334c4f38a2714be122c4c78c6f1cb61cbc760872d2cc301945b08907168a15040da864eacab2d842a086212ca95976b2e8b0aa0a32d8403490511689597e14d820eacbb1ec44c28bed15ce529c58c87f10fda1d4466989e7144e297c4c3965b985a1cbcb2cc72d2caf3f9c93c52378c4a48dc3f35625ac4a55b2b2ac1e10ca158963eb86af0e8a38a299ac25b2c8d342e1ac873112ae257441f80eb18e6342c18e518d840e0d643d98987190219ec21d84fd131a253c61f8233132220ac4c28bed190e46343a7962507be2edc99a87310f3a2574826883eac4b0d6442189570e62017c91982f706294cd65db873112ae2574421883f036a)) (q (ReplayFast.packedGroup 6 0x26ac4d48ce51bc230b412d872d28f2256c8ef8af9211a45dc55a87511e821cbc6928843035e25ecabe8f6f1709477e357841d11862c3c32a89571356378412d947923be3c544bd51df883a230c59187cf12ae26a461686af161e19544d58de104b651e44ad91df0eb61d7495481d12835477e1ea8881083a230c59187cf12ae26a461686af161e19544d58de104b651e44ad86e912f605ec8ef8e23187a543426f854905ce53ca4adc60526561f9c1d396ae92af230c59187cf083a159c44086e90fda1fc439983d52d1205ec184967d1e2a472c7b7932b2afa096c0e78a5d0bba5ab2461c6af1662255ca54895b083a220435787b1131e396c7e6898d129e261c6168c810fe20f5437b86af2b8e559c32a8bfb2cce334c396825b118649bc93092d70e5e0f7cb0e526f85fe49447b4950891871fc4ab38fcd118549866c18aa492af1abc5988957083a220437486af24de2c4432a87b1131a26144a78c8304b651e4930879b297253fc78a897ca9ff49bc35787b1130a320c44086e9083a255c588865504b626344a7947924c21e6ca5c898f1cb60f543fa87332c7225f4405817b170a477c7118c3d29fe137c765c5491d9558e637486052656192417496b4a4c3159c3f883d512fa05ec184967d1e2a472c1cf8f6f265655f40e7926107a551e62b38d9aa4df255c4ad841d110208ac3be86af0f9e1fb43f882b90f62261c4c68985131e2644637894f1906396c4158fcd24de51e44f18aaf15e61cbc8048ec122da0efc1aa83df16c2215cb1c88a10a364fd486f54798f9e1fb43f88fcd19020ae4b4a526f8f9e1fb439987f107aa30b4b488f152d4a24b433384e71bb649bca3c56a58f9e1fc43f68fcd19020ae435796958caa2fecb338cd30e5e1f3cb42d16d07be210a4abc41d0ace220437483012ce65acc4ab932b09be096c8468e230b223da42d99694acc302a40518a5308c2126a4abd67312ad256e44086e915ba256c37487cf2a0626acaec87f092b722043748add0f9e2b5420e877d0d5e256c55387b1130e2614616872d17da1cbc7a089d314962b743e78a1319a61fb43a887b1193e59827c1c355154d256e2b386e9060259cc995895709be06fc711908d12ce199c785495780f2096ca3b441d8dee220437486af0bc2255c4f78a2f14ce2c3c56d8b2315d619543e78ead12b62ad420e891b13521fb43f887331f06360c564562f8442350a7c1c3d515d63e0c56d441d888219546408c2d17421cb43978ee10402349441d88f72066135446e82f71032116c20e495b96462bac4ad962eacb326a46c156578cce443ab17d62f15d5256e59187cf0dd22b6c4ad891b13521fb43f8873307aa3e0eb4495191e2a2be24adc6af0dd22b6c3e786551d5a11046408bff185a2e8439681fb052a256c4d78e5b0c361f9c3258587074e036c19881e306e62a1a4adc7cf14ce28bc4f787ed0fe21d44b2b49578dee2204374877d0d5e3e0c4ab895aa5af0bcc1da8987130a30b464388bb0e5a2fb4724872f0fe243947f18897032a062c18f896184020ac24adca5b13c62b545728b11155e1f3c3d88987131a261461688f117da1cbc77087ed0fe20ae43968d2512c21d4c28d851525ad255e37b86e904561df435786552cb227cc5198a6b15ba2bb455b84411b260824100895b09fe1cc44ab895d20665a92b2cc6550d5e1f3c3d88987131a26144c78c6f19021cb44a78bed1cb62fec409966719a61fc47e696b6a7ef022c0c893f6a86f0c4c2c14f838d5e3e0ca5494370f6226145f695670fe150de7c194a90d5e50dc3d8898517da571c3f854379f0652a43578655286e3ab43d88987131a26144c78c81185a1cb44a78bed1cb62fec40996670fe23f34b2c8abd2cff1cbcb3f54379f06220437486af157648165988d829f071bdc44086e90efa1abc90289f314d62c4456e8aed0caa11046c987b1052a261c5ff8f830f362e04ac284ff12bd3e0e35788810dd2481456e8aed0f62263c72d898517da2c4432a8d93052a29ac51989f30dee1df475687ed0ea240c4398895712ba210c41f81b51f05481644096730dd21abc3e7968515aa2b9422087b1130a2fb43f687f10e660f54b478075286e199c49695fd1e2a4812b42c7cf0d5e1954b428ead0f62261c4c68985131e31bc640872d17da396c3f8894f0fda0ae47e68bfb2cce5ade760872f24f15a1644086e90d5e1ec45258a130f9e1df4357898d130a263c4a78bed1cb6204c66995c92d095ad629994f2ad6759cc81456b1a5be0ad43f75425888232045ff94249a9f161c2bf80eb1a9d5abe13d89a512f54dce9b98602ad5b159c2c856ab879208341808328ad530834adf56a7812e13aab52d585107d09560d4952b04aa0caa9d8c66727615a5e07d95149b37199c2738d9b086158764e78aa5141e291cb0e8ac292b727cc5198b1115ba2bb455b86550882364c3d88e790402261c4c685570aaa20648198bff11e2256c41785870e6203a4b4b56a398822b0ab50cc4115795a7e6208abaa31b0c0c8c6569d9882249ab0ecf412c395a6e30d897ea3e30c24a2891f1002d5a6633384e7221e48bc3bd5697808e13e424e567387920ba4b395695807e3032b39c27b041a0a92a35d00f28ab19245b0851326bb240ca344cc39aaa2a1a62fc57d262522066618b2311023e3a5aac0e7027522063798cc31102) (q (ReplayFast.packedGroup 6 0x3fc4de55f18e4a3494036831d206619e42c155bdaafe49426bccd791aa541363d1904cab7342d42ca5479a16a508a992c17b012d3f163ed8fc4a63f17442c849bd8ace26f2974c355155d4a362a584bc8ddb15b417f901501564014317863314a9107620e86ed294949e651292ca8ddb1074a1e86ed0dde4ba49cf848b04561abc32a9279163e27cc5198a6b0e764a3455b8355264a50644c3898d130a263c10a8c87129e2fb463d8e5b04b61c9498f87ed0f3a51b491987f507aa0f7c1ee947926a63c5cb32810d10860d2c4178d2506da012c85881e102822a22a3cc5670b863c3c78a8c3aa51b1abc3d89279251a2c7a93cc6af0e461f3c53189eb145651e455983550f66261c4c6898518de30b4396894f17da4dbc669872f1e82204c93c54798e4628ac4f58a630f9e122c357968104b6591c54252e9883a1bbc376943d2b724e7c3578f0128f22c7c3d8873b130e26344c28c87129e2fb412d87ed28f24c7c58f873b0e4a2adc1aa941914d628cc4f986550f3a51b482692331a4a4ba49a987f52cca22dc1ee8842a5d3085439d856d1e1e1fd418283d525d256f2adcd39f0d5e3c04a3c8b1f0f624a364c68985129e2fb465f931f0602085458f873b0fea0f5494654798e461f3c51587b1130e26145f68cd319022fec3f687f10e761d44531965b163d517e39187e7077e2aca9cfd39f16194c7e58f95f11595068e0d081a30655354653b8c411511230e6408ba104122ffc6a887df1185335e17983b5174a0c6c100828901760ac4adc9634883b107498f86e915be1abc5938b130caa2c943d889870e5a096c4c8882b131e396c4c6894f185a31bc11589f714de517c2bb8cd71ed62b3476083af188218147bb872f10762d8442988a128f22ae4ae182f327ea23748ca9639817603baa3cc5672c9a58e266bc6af083a335c98f86e915be2c943d88987164e2c4c32a880b04b62614641898d129e321c6378a3713ee29bca3c8ab92b860efc397968715fa35b468490b725221e6c2ae9456ad0f1c6458d862f0c664ef4173875d04fa41263ca90490e1d51e635786e915be2c943d88987131e396c593872d28be159ca3c908d265659cca2e547995be2c943d88987131e396c59386550e5a517c4c6894f1fae2a2c6e086052c9a5174a3c8976a8bf2ffc5928b27146e27dc5378aef0c36403c22090911a961cbc41d945f0b0e214c796c55701d9390e7218f2cac73366c4bb531f8de6122c20e8aa3164e2c4c32a8b2513ee29bc3be86af263e52ac1af8933133a261c4c68c87129e096c39796390ace587454596470ba22ae41df820706320c843ce80db1a0a18142c9561d9b82078c30f86212c3a193ab1cc65513ee29bc577872d0c36403c324961d96c2240c2a085152d0d49ce2e89272a9e73494a0bd033282e2d6aa12c45719894c0e5b0935ca1b71d1ca35868299af1074593931f133a436c1d387191636335cb0e83cd2bea1814b1c52d7842a506266bcb27074e1c6458d8b2519ae40a415083c92d322ae4ae192d7164a1abc3d98987190e2c9c38c8b1b20525a6403b85670c0a1f9c405879d232a0c6406d820715461ba4981860309ca15243ca875d277a47c4049530382f625da66bcb2515de335ca1252d7970a25da66bcb27074e1c6458d86050fce5a6496b921b0a0a4c0c66b8976a5af1e743578ab92b861ecc4c38bff190e2e0418c8adf040e1ba455150dba63e267446788bd083a2c9c59289f714de1abc96b94f31ed62b341d787191eee1cb4397961d0aee33f40ae83b91a4a20ec5b0889510a62284b1c8ab92b8642cc179919527ea436c1585639837e524ab0ec41d164e4c7c4ce950d959a310430d8aeeaa13002c17c81ed2a070e1ca7fc38d07b2059aa79c41d263e267496b9425964e3ddc5c28ddb12ed4b5e5938b250d5e1814a2e8c4125ae2b3298fc41d2a062c9296bd699263e4b5c4bb84e529a2335a98fc179263e576c13d89a512ed4c7e0bc8605164e28dc4fb8a6f15de1ec44c3909115720c0463181cd12ee15d406c860303524c7a96bd3bd12ee09f44d2526f857a1e528efc2c7073d45de179887c9f4b1d747d2457b9902321c2bd88dc9c53374cb154d5185e60804a128d5111b9230e5c08ba10c3a230a4abc3130059230e14a895e8ac702a40528650883b10742b194669103064416b4563883a220437486af294e158ca5786af294e158c59887ed0fe2334c3a2875114be289c4f38ad70f6231bc39796848ac7539c714441d91021ba4357841d0ace230c4f78a2f14ce2c3c56d8b230caa1f3c75689571592158c57c84611fc6360c4d589a919ca378461688bb24de096c39691770b521cbc1dc908d0ea22d8455a8b45036e52327f1c4610c0a4cac1438fe3135626a44d78ce51bc230b472d91770b5257d43258751036644fa7f1c4610f9e195475687ed0fe2408c3a8926f107a246c498885d2012192c86f81df1fc5158e461895715921abc44086e915b62c8c3e78b0f0caa3ab45338a2f13de10742b385770dee17842ce91df1b0626ac4d48de1185a22ec937825b0e5a1cbc1dc883f103e226c2b192d71569158e43982f3291a58d444e80c502ce158c042800f04e5506e2b392d7ac9a366c4bd526f985a1cb4b3f51df9592256e30290f292af230c35788810dd22b6c59187cf161e19547568a67145e27bc20e856712ae) (ReplayFast.packedGroup 6 0x342a66bd5cb1176321c3ea88dd266e1cbc66b8aa8ad3f3ea4a308987185a56b449f898f1cb63f34643969f14662c445768acb154259ac55b8ee328d60bcc6a2569fabd61f5484c96918bea2a929b0c0f726861abca308987185a569c20e875926c25a7c0cf81a92d22200ab4fc6af083a03dc9a1860528c2261c61695a727621d649c39361033e06a4b4892a7254218dc2f880171be61c3c16287a928095a4630293b128c2261c61693870aea1d64979870d0f52554e06c81cd07e250829b0c0f70d5e51844c38c2d2b4e4d0c9d8841d0eb24d8403c87a909be4bdc3878be328094d0e07b86af28c2261c6168c872b4e10743ac93430bae05cc71f841d2d2258fc31b86351f521d64aa987fd074e5a5c13e8019179a4c444cdc06f13355a5e38687a90749554e20e87592d2218d431b963f0ffa2f4c13e80191d1e2f34988969b040e17d29a1c41d0eb23d6471f841d0eb25a5c03a84df26c21c3c3d387a92686554ab4bc41d2d221ff42f896690f5237cab48c41d2c770fac95055a7883a4bd43ac8211079a569cab08801100618dca9f8019002e589aad3c41d08a64bd41e6821126ea09e4a8b86350c6e5562a8bcddb2542589c8ad8bb8a5eb10743ac827b0e1a1c3c1f587ff9d764a8207bc0f70d5e06fc3ff87b125ea51de0399476a5eb1ba40df8567083a4bd403b84df0c4e175cade52f58ace01e4b3992f5211a18c4a4952f5841a59cc4c38c2d0c0a5aa414e8b592d2e4e1a3ffc0f70de65a343ff8dcd9b9a01e23ffc41d01ee1bcc0df8d6b131e396c4c6894f130e30b4b4687590d5e0a1c97a963b0c0a545c40188012ac21ffc31b95a6ac77591c24585670efa1664b26957f09ce3f3449c897d119224b432a961caa2f18143c5841d0eb206fca8b92a7254218dc50095a78be2199cad88017270d545e30286f30ace10743fe929f23ba4e1c07d859706064cc41f884ab1ea2005a9c3d69d12f94bd61f5968ea31b2b74ae4969ea2fb0fbc4ca88012ac254e400b93ab14e225fca8c8966932b18c4400427fad5a01e212ac573132903de12a841d0eb21abca8b918d00e64ec49c3870d25ea1ba43d88987130a30b4641962701ee01cc13f95a72c4e530c18185fd01b218c408695ad20aa16a48be8ae4ab5b58ec57d52f5883a1d649c3870d2a2e463403993b1037e4bd402786f300e64bccad652f5a5ea4632b1dd58f18822afa9c3d517231a01cc9d88255037e10743ac86af0f4e2d349c386e90f62261c616962702e217f430086370e12005c17390490ffa4e6a9c3c41d0d5e1bcc97a87b1009e5a444c352f580e6083c07e945aa31b545c12a81bf083a463403c84df2c4a1e2c97a518d8d5e10748c687b1130e30b4a8b82552c761e9c33396a5169a589c9c392a10c6e4e6c00b53878f624e1c4c3563b8eb258eab52c6f3009e10743ac86af0f62261ca8b8255037e1e9c3338b4d2d2356b49c3d387185a5a1eb1383f1002d56b620e92a110063c347bf878b2b594e1e31b915aa31b545c12a841d0d5e4e1c3d88987185a46349b0807907a21e9c3d484df2afe538a8c6c759041a5a1c887870d0e16565c14e918cad0f0dcc333941301e6589a9c3c41d0eb206fc12a86f32d0601e4a8b86af0f62261c61693872c77443c386870b2b2e0a7414d918d89ce4634b13c97d2d365a728c6c575231a005c31b85fca70f1abc3d48667270e03cca95c36913e94e1e4be89272d364e1aa8bc41d2a2e0f2c0b98b8eaa2f095420e85d704f60f2414545d7837e1d6403c84df2c4a545c3c5880284ab181420e86af04aa2bb4a9586f30f62261c6168c41157a0c04b1d85d70bbe589ab1dc30100ea067c0d596af2cd249b488783ef28a1175e229875926c2175c3338ed7100655844bf83ef002d54ae12a8aed08a6181420e86e9152635944c38c2d18822af4180820f2d4a58eca9585d6a8a30064666c01712fd175e18084530eb24d8431687a70cce137c4bf870f268603cc0bd945101b209f4953863720490956229841d0eb21abc66686f30f62261c5ff85d70bbe5a1c9d896912d5e095438656b3ad3e2b7212ac1ab04fe02541818254ad5f06ac3d48254ad23114c3ac862d09be4bdc387939b04fd5a1e180962703560952b13c4530c0a1d6435793610c5a1e9c26f870f04fa589c1f793432ac2352c7ca5627a6c2199c95392a10c6e005cb1345d788a60dccb4893b12d0e06a40d581a50662095c0ad81510bae5a5608d803cad0f114c9d883730eb24d8431683d10f52137c19494e30e1e5a1c4df569186025a440d481ab29c55a46180837308a618143ac93610c5a199c26f870f2d22023c19480db01e60e3c6c78f0d13015a4612481f8999b114c20e87590dd23334b5296912d2a1c3438585f125e64a82b48c453083a18b4b4896ad89be4bd2b52c6e908a61074107963b2d22067c0d58b8ead231e2c374804f08a606fc20e875926c218b43d3866709be1c3c9a192a11e1a3dfcad6c5db09793336374841d2b5a114cb4881a903560da466656958f52083ca95569188a64ec43ac93610c5a0f443d484df041e1c3c197827f2d0f03cc04a55ad883a1ba4229820f2b5a58ee180952b08a61d6431685471dae58eaad6c6e908a6083c180841d0eb254ac9b0862d0f4e137c387827d04524d0c95392a10c6e56b2b40cfcd13061cbc5d99312a6871ff49a18602acb7))))) (q (q (q (ReplayFast.packedGroup 6 0x52c57d93bf0aa2110421d887d17662b7417c82fb0dd2505c40a8aa1120250aca34414b81ee1074a628605118635ac4c38c2d1c5e2c643578c8115da1c6c5888a6b146627cc4c78e5b18f626344a788bb17fe21e471c877d0ada4a841ea814b09161ba4b208aa1021a04841af966d28562a2486d81e316aa4c0a0a5caed15962c4451989f306161abc37996b3045611045d0871d0b0e15fc0fd80db0f4621fc0f582710d120e1c22b83a70b8216e40a58330918703dc20e94c50c0a21e46b58987185a38bc4c6894f265606fc71c92a11186335c1f9893e99af1abcb239620927f2bec5888c2d0c0a1abc37996b3041a1184344821505fe3034a8a9319018e04a2461cfd72aa921e620e81bf0f1a03dc71c877d0d5e35ac4c38c2d190e21e449f8cd713e628cc5358acb156e2c6457689a70e36230c55086e915b9335ea628e2f2b961c6455891ef15cd26065658ab712cb0ea41aa82f3182924fe67e9251298e24b60e492a0925759048af48799176321c61683cd298a1abc3028e2f13e628cc5358acb156e2c641d489a71a560bcc38e8aa103f61ba4b59942715da4cac1528269070e0f5495045d7802e4be45e69059262109fe2b385fd298e166207bc5d701ee10743ac86af10f2265413f892b0dd224b48be88012c7e1ec44b3890b12b200c4464898112fa261c4c2898f06aa0efc0378c871906396c18c919524661cb485b8201216243745a9492d8eb24cac31393f105d21e5213fc41d01ee175c43c892d127e45f431b863525561d644ca81bf12ca1ba4aac8211079a45f42b3809519ae554c13f4cd7879a1d64a9f880292cb1abc37985490f621e544c38985131e31bc1738c871906396c7478fcd19ad24fe31a92ab0eb24caca8b86e9127d24b620e8d0b10f3175c0df80f7083a1d64357878b125a0f3497a86f310f218d431b86310ffa1ec44c38985131e31bc6168c871906396c7e6896522fa589468d8cd71d1d346e04a8d1b00f203e49284d1b8f1a4dd413c944299af005c97c8bcd14e24eac4b3803111921f541aa8ba5216e3424397916d18db08042ae8b5a92cb18dc31a8605265617c4ad8938690f324b42eb8567037e515c357892d25ea03dc20e86f304561e2c2eb81bf0c0a574c66b8878910f059c63682e090f31ec44c8882b131a253c4c38c2d130a159c2bb87590dee1df43f485e1270e143c7a884e5221e115c21580410c06392c32984850166531c06792a70b3a346c1ea94892cce1a0c34482b70eaa08544b4896b12ca0d24443834f043a003c0f981eb10f221f4b138a6b15962adc829808aac4f1f54b485387802e00649c355d3883a39461f88e50a5eb107407b892d079a175c0df86e925ea18d431b82112a2e45f4aac95a7ad1a159c04a937500f2554e0b880f90b2606b42e881e6a6eb09e49ba55178c6e18d499585f12b62556297ac5d7125a159c0df92f528af376c2fe9371ab0e531c92852f5883a4a842eb932b083a03dc49683cd0dd208449ba82790c0a1abca308987185a1e2c8ee938709560fcc00b44ab8ace06fc7a884e50956180c0648596925b10742eb80f70eb21abc49586e9133618c43fe87b1130e26344c2898f18de321c4a78c831cb63f3497a963f22fa259c4ac892d006223244c0897d08c234241aa83bf00de1cbc32a90b70d121e6c2ae831903d6515a97ad32b0be609ecb4b499b87d63942495c5d70ace03dc20e86af28c23ea497a898726564dc4643963f22fa2564495897d077e266a9f8cd0b0c6a1522955c07500ee09fa49fc2e90bdf15243ca45d7883a1d642f789950bae24fc37480f70d5e1ec44c38985185a320cad6918d1a1618d431b9343255618148be9627002e0b9c3ca90490a9209e4b564d0b8eb220022f7c5d7127e1ba407b841d0d5e1ec44c38985131e31bc5ff8c2d190e320c72d918d1a164a843188fcd2b5a42dcae9810d006a08f42f7917d2c4e02cc9a192ab2b961f54397861b15520d545d293f122d94d0e588951915d94aaeb5195eb0f3634228bec66709ce4aaa2f7d5ad0c0a114c2f985f10bde4ec46f996270f52036406d8d8f2d422bb2685c41d0ffa1abc2eb8d0b0f62261c61683f12a2d440e5d08aec9a171ec44c38c2d0eb2181422991dd270e4bdc979857509be17dc38680790f5206a4aa945d7927e1ba407b841d0eb21abc2eb87b1130a320c401875907da45f22ebc7590d5e1ec44c3898d129e342cad393430bae05ccb4b827d254218d431b963f0032440c74753438eb21abc3028f5917a609f495086350c6e006400b9342ab4f0fb41f787fd2d32569cabe897d22075a6c88155a78c0a3d649a1857506124d8672c87aca687440c4be4e598f4e05ec72c89a4a207242c4ac897f006223248484d0b8eb21abc13d8b590e1a1c3c32984e50ffe0fb41f78bcd14e2005c7479667121625fc464969b212124fe07b86af28c2261c61695a726864ec420e8759127e558440088030c6e5a1a49fc6af083a03dc379934326c251844c38c2d2b4e06fcb4180792762122c3ac877d0f1a24fcb134cd787e64a8249fc1830fd202cc2ba8171169a18042fe86370c621ff400b893f0e12440a49fcfa928c2261c61695ad127e0a9c4c78e5b1f9a26344a78c8719021bdc2f0870d05a2194c10a969f2b96582cb3386850d12146c3aa846512c6318444b881505f2335c5768aa12cd6) (ReplayFast.packedGroup 6 0x317c54f89a72c9a2ad262fc78b037e58942b386e9211a0f3468d4b55a2fa06fc4cad37119f925363188f0d19fa524c1ea95f890f31f7c8bb40f7860a03da2bec3591409038652d96611495027e20e887901c2027c1808c5f0c6a18dc07bc3eb26f24c6a04fc41d10f217bc07b86af129a15f424586e90efa38e404f87b1131e396c7e69091130d15f6357841d10f225342f780f721b5027ea30898f1cb62614641898d129e261c6438bff1f521c64ab189f3146629ac5888aed156e2bec550966b0aa21c74a15809f176615f407593028bdf18c44ca85ee929b107462f86370c6a21e4070894d1dae3a3a4a6c6af01ee107443c894d0dd22d542bb9461130e2614641848b0e32390a62fc41d2c7603824a6c6f3083a21e45aa80e101ee1abc3d8898d129e253431a86371a4e0fac97a494d8d5e107443c8b550f6226344a780e101ee317c38c8b1115ba253457d4c5f8f6226344a78b0b15ae2bd44a6d3a30e662de243cc0e106fa03dc71c877d083a1abc8d3863118be0c2c6b587b1131a26144c78991129e320c72d882b1f9a21e424586e9129a1c644f98a3316222bb457d966b1542403c2a8905506be50ac5d9871d16c25774828494d8f62263c72d89851906261c5ff8b0b16322b9c54d8af525561cb42a8835f2d02363a43cc6af0f6226146418879129935ae180841d0ffa18c431b8635037e1e2c2b387ad0cd210bc00c8cf9211a14343748dcd243609dcaa54cf98be633e262fc41d234e18c407b877d0d5e35ac3d88987130a263c5ff8c871906396c7e690db09161ba47d490910e3227cc5198b1115da2adc57d966b1542558c2a8809f0e3a2ecc62f509196322ac451389e715ce4aac84850db8f622614641898721b65724ac79617268535ae20e91a70ffa18c431b86350f0a038407b8e390d5e15dc6b58987130a263c6438c831cb64c4424586e91c86122c2bb8fa90c621c644f98a6b156e2bec8fb871d11721c6c75e844511c601949bac3bd21620c82721cfa9190238e458c8ab114be279c54d8af528ea1cbc1038ebd0e5a390a988c41d0de64bd62b383050026093c8e5839f074a409499583d3058a180403a934b003613aa8d3c41d0f0a2de40704879a34e563c38c8878a557586c58c51a78e322bb456e8441277d436e71c90db16322ac452f8a2713ce424457350db8e3227cc5198a6b15da2b7455b871d284d41664d38a92932b15b44ca96412ac24a843b3953a9b0b2b0c55f8abb28fe3422693c7330ece29c400b801927564e8c4b34cd787e621feaaf80191b0917be2b68631132a55849508767125627c20a5d56119ad038607b94c5029638e420e86af0bde1ec44c3898d130a2ffc616894f190624b44f98a3314d62c445658b1915da21fcad688790aa21ba443e8bb315420be4a15871d06be558407081af23f63a3a43fc56d0c62265495095610ece24ac74745ef829603dc20e86af0ace2d5443f8acb0f62261c643825b0bde1ba455089a72ac22adcb2382ff0f5a374c66b86371eca4ff47474cd790024a843b38c6d87e63a3a2f7c0f71c7221fc357841d02962d5457d87b1130e096c4c8882b131a253c58c8acb162229ac51989f30ace53143798add08c2223c34487330e8e1d2449f8ab7211a4cac31382e9100218d42f7493f990e0bcc1aa83a920a6237494891a690ff35ac636848b083a052c5aa856701ee531471c877d130e26344c78c2d129e396c717887f0c0a49cc357893e98db10740a58b550ace03dca6286af0f62261c6168e2f10fe181412d908c96ab159c31889952ac24a843b3892b2a8a170c4f8492b8c6207340e4892b0c05052e07b8e39083a1abca62814b0c622d543d88987130a263c6168c831cb624b4ad68fcd13e628cc5888acb16322bb42a8966b201e21f42d082f905f62046232881096ab10740a587fd0c6218dc31a80f7298a06fc71c86af0ace35ac4c3898f185a396c5aa8b191d1e31b466b96472c420bfc30287ad0b3219a4217957e99af4e6c3794c6d95f62b2c5358a3313e6321c55b82f306aa0ea4695871d11ba0c6c100855b0aba42c46934b558ace10740a5863101ee53140df8e390efa1abc717860510fe423424596470f6226344c7894f1cb624fe7e687191616279c541872f2c3921fe71c86af10fe1ba4a308fa9130e321c640947529320ebc38c867912862ac243fd4c50f62261c4c2898f18de321c6418e5b1f9a4e5438c872f16162ac451389e7158a2bd46848d2b22da42dc636414b81ee1074a628e390efa1abc43f8d6b130e26344c2898f13222ffc616894f1906396c415892d13e628cc5358b1115962c64576871b029656b42a8887d17660be495083d510f2122c3748aa106be50ac38e923901c22d840ed89031b5121e657685512971052e07b841d10fe35ac4c38c2d125a2c643578c8115da1c6c5888a6b146627cc4c78e5b18f626344a7814b10f238e43be856d0bfa17ec950892b0392043483680cf298e27240c1893f09161ba4550812107e20ce41af942b0e3a2a24747833103c6143c0fd813b260615f433d493f95da1abc3798add17a22e842dc81fb0bbe0dcc198492da98a38bc461c7192c3521fe0a58879083a06fca3b8cfd2c9a24b40be414b81ee531471c877d0d5e18144618d6b130e26344c2898f185a253c6418e5b1c5e27cc5198a6b16222b2c58c8aed0e36)) (q (ReplayFast.packedGroup 6 0x3e3c0a587f30ae615d48f64d4d83f63532813d3531e021c8caff8dcb15b13b7e3f985750ae64b2a0a5cf8f0dce052c5f58edf1586409c76f8b11029658047c78beb162643cc5614edf82963e3c5f586e71dbe51d42b387f328e151d67c7814b17d63b7c3728adf15de110432a8b27159a1b9c55186af0c3651d455c82f3040e3714b028a8b210e2bf2a3acf8f02962fac76f8aef164e186c56686e515be1b9ca3a899d188151d6577861b088224442c380db2c05409e2b394749dbf3b7c7c786e515ba2b2c0a58beb29521b9c09c95670fe6153c2b68ce915f53b7e0a58f8f17d61b9476f94930ace52a437386e50d5e1954a3a89cf148e2afc5478a0f15765384230872f0fe62a9484c8351077e53cc53b91fd235e24f49b78ec107be409aa79c5670ba606fc2c885970c0a036caf78b430641524e2e287f6a903159c3f954758fe604e2632c44106560ca406d81fb18c9509e37294a90dce1abc872942702713b7e7c7814b17d61b9c3728edf21ca04e47c786e51dbe43940a58beb29521b9c3579427a30e1fcc2a79118a30f56248795119875e0f6c67489db14a6286c1398ae099d3118467450e5957e2af455d95cb1b953f8e8c38a949dbf3e3c0a58beb0dce1b9435787f70b9a332409c89cf148e283c55d95cb154a426453b95ef1da746bc4ce4cc98ada1fca3fbc56d284e16ea3f9c36b05fe580c3d6922d0cce53a20a5d3fd1f1e1fdc3dd814b1c721b943578cc915962c9c58c8add29ce1fcc4d58de119be223c22b948115f533263fb81bf1f1e1eec0a58cc90ace16443028f77298a38bc4cb8bed2af21d14ae247f7a7fa3b7c0a58f8f1c72531437386e50d5e3b4c5658b27163227cc5198a6b15ba2a84a738fe315f611844478fd9193a542c4a78a89115623ac08689ad008a1fdc24c90e307aa439421f8c4322322ada7f1c5c528e93b4e0a58f770d5e3e3c37286e702963b7c2b38e39298a524c9c98719158a279c5138a5f15ea3ab47f181392b762bd42308a9b14be289c4f38a831da647f421f89970e5e59fc1dc87f11a4a26ac6728de10b5259bc0888842a9c32afc94ed29d111d524e2e28719158a51d664981389dbf4ff47c7814b1c721b9c37286af28ba4f846648b1915ba559ca7394911aa60dac4d589411bc22e849d1934d03f6421c0504cc99f1e052c372945d27c238e4357892d133a265c4a08de117da3324b338edf15ae57646a94edf8e322b1452f8edf2aca09caa34cea115f5515e0df8590a887476c2d3821512360d1417888dca84f16e45e8930aa8372bf43a28af49f332b5c3a28ade82973e3c40488010ece5584402814b07e64fbc7cc53fdaada2c2a426c84d1b1d3a4e400880524ba3a4a985c5fb2616180a8c7c1d3133a04348c748cb9746232a9f8c52909d54efe0f18a82a6f30fc4403537387e6201a270c09b003613840be8602a6e30a8c0ce8078a6872f3469592f8a63714dc324531988ae0952988c655155d4c3e1d48ab2a60714b42948431012d4bd604d80990eed4976296930ea34f0a6c5ac51779b8616827c7c08f083a3e3c8d3880122ee31b640282cf18d948be3b78f54a34f10740478f8f100a2004167917707e6373a8bbc76f287d436e386829d07a142460e181cd02b141463f383af21153e3e047880e9c87543c13f4dcf8032536a6e6c3f12541366e1f78d6b8126349e2ba967c9a371c3413d90289a172b94afe96a298bf06741e84b558a0a180a4bdcbcd076a4be23ffc7d52c6912ae17f9318813f33f492881c9298d023e04f841d011e12ac762946704fa1d9c1f6922f0ffe1c3a4a6cec50ece0fb4b44963f0f170c2467c44ab883a12ac95047859b9e2672255c41d013e023c1f683ef25522c8c7c7910f0f4e1394b4c9372879f4974a87408f813e2b2459183af0faa2c3c32a8a2f13de1df420e808f15d6186c3f3899d132e26844888ce51cb61cb41e785ef09550f3e5918aeb0caa2b243ea83af0c361f9c4ce872d1342396c6728911132e28bc4f7877d0f0a0f3c78684ab95f24b0c2a88d8f088210ec43e8bb301720be440a89032ca90f3e3c286af16462bac56487d5075e186c3f3899d18de299c51789ef07aa1ff41398adb0dd20fcc1f892a929c21394a6892f708a617ea139c6550faa186c3f3899d12821cb44cb8bcb122211045d0857f0b0e1cbc3d1855507120e1c0c381ed29e5023e04f8b230e32027c20e8b170eb2023c6858803013e10741f88ec4811f107404f8b170eb2159c58786550d5e06fc4a6894b011e18c43fe8ec504e61bccb4683cf1b9a366cad880950be259321e7c637037e0f34108951722fa569a139caf90f1a1abc3748adb08c2331410a82d104f24cac9d88c5e811f1074950809f16462c5c20e894d16aa252c0df878b161e0f3c8ee897b011e1bcc25583f307e24aa2047cb1723ba4cac4bd8af9037e159c32a86af0dd22b6c23093a3198a0adc139820d060603ec04789958bba165a1e7d17d132909ce5648ab505e60f5458b87d5145e27bc302932b23ba54d445f828712f626740f880b3113a09cc2ad83ce96ab252c46681bf083a1d642b3809f15922c3c32a86af1e1a0f545aa8ab528363f5c6cd932b150e25ec8218a2d060603ec1a79413041a27d25aac8cd21f2405c543494d837e1d645648b23075e1f546168c8711763104302917d129a2d543fe8ec512f6) (q (ReplayFast.packedGroup 6 0xacc6588e43848e114c72193150c0a1efc2e485cd28fa2b2c38c8ac52ab2521c5525559a76215b4493830306561eb4a74915f2ab151f612385cd0c0a51f4a439553157151f612385cd0b92390c3df8453262a51f2aecc3af2ba71ad41394b9185e21e8c5c8832aa8fb0bfc19581a9020e006c9dd8125144a120c5d382cb01360fd28c3d279139e291c55f8acd159651fc8e894a92bd61fb43f8899d0ea20f7c4888ce523822dc48bb42478efa390c123860524f20acc8c387c906d60dbc09c91bb28fa2afa8c3c77d1c86091c159911e848f181493c82b30f7e461c2ec95d3139e291c55f8acd159629dc8e88db7048e4982ae9c5d90c0a49e412386552b4f569c5938a8b157256ee1798d46ab4f52a4aa982f31c4e515aaa9d0f3156d091e229931505fe0cac19481a9020e18b400d80c70a1614241078ba71886091c16584bf07ea026c24451878baa43942ea860524f24fc417887a305e6461c5558dcb154d461e2ea8453262a181419580db028a06a40798581174e18b448689110a16320c4ce803f297224b42b9928ca233461c35a91189ee73dcca9f8acd159652a4af5899d1222487c8438a76aa7f0dbc09c4f73957a52fc1bc8f72a4f349e455e5487a90e2af45668acb14ee52a4a7ad5eb296b306490f54879ee6521c593956729e9521e1798d4721e62a2aa2bcafb1b6e2a22713d5eb133a22742a88e26a7e349e4a2b94a924f24fc457d8dcb15b94fc61ed93f09c870acc30287c5290e31d43e185cd1c853dce5768aef14f62aa4af7929921f5390e1b5836f1c863dcaa43cfc106d60dbc09c91bb157e2af4a3ecdb714ed515e593908115be3dac32a84411cf94fc68c3865508821ad473e83af0aa2276c5298a1b04e549e657690f315dd485e5618b1121e62c4a8ebcaed15de2a4ca588a7a9c8733b47215083a90e2ba27dec01b0aea4fc43014f8f824a48b26e2cab915be2a8c6e28a8a9ee704e45614e7d914e15fa721c655027246ec55e8a8f1576426453b84411b8a1e8c49b4da18caa3ef269bcab915be2a8c8408ed08567052c159939e939b0f546d0492b963e0b7c5448f73242e264a1e7c8010ede31b2159c14b1f1e49e42b382b30b8a2e7c60183cf125651f423794e90b2d0f3e7c789cd02960f3c3759496879f3e3c93c949305673e3c4e6814b05661baca4b83cf15962a8455b91f705e62c7c35789a706a20b7c1d4936d1162321ca1f83d5187e23349538805100e08ec4c987bd0ee2085454493db1d1d0f3e0a589cd1f1e0acc37592790b9e1c8c5638a9d1566081c2b383511a6e0052159c2b315ba052c58f92790a7e2bec56589cd156e0bcc230865514d627cc378822b0ace1abc1d483cf2746475c4a589511bc2321c5df8e5b12de096c73e853b052219e493a831f210619421e7c14b05662c7c93c953f0e661cd44038b1907e20fcc1e78e8f0c4e4774272854d090a14c269bc60528ad0ace39182b2879f52d472142b3aa7e052c57b814b139a2acca258ad9145627ac5638f8f24f21bc411585670d5e0acc9d1894b185a096cacc860519fa164492885d321690ace1da82f30caa1f542b386af0e66200440387bb07aa0fcc1e785910b2e181406d95eb117e267415988af1bc2227418f86890ab615741008d36aa7f052ca9f84f7963e2b745938afb08c213dc4c5553f9f1e49e40a5908b1ed627343918ab316420f6c40687f11fb226c4542882b06a642ea93cd2791f1e27340a5953f0df5552e3918655158e521454e8ab30faa3ef2a9fcf8f0ada24acb2085c9219304942dc846f172924ae2b6892b1f1d1bee357953f09161bac37d8acb146629ac58f8aed15422bec55b91f70aa20bcc4d3835105be0ea445888ab190e4db461f8c83119a0f641eb82431766264c86446fb8dd61c8c5638a9d0b1a1bec559553faa9638ec77a91ff8e462b1c3ea91fea4f3052ca9f943f24f23e3c375814b2aa656466ed856d0bf62f442e093bb007956263919490aaf3573c5905279829649e4a1f556d963e1cec593556595962bb45938a89156e558eab383b6aab315b498585c11a2a14b4ac852799f1e54fc375814b06de114caa9856d276249e4aac92cb27762f4468a852d25ed55663d68ea92b2a54944f85553a04e552e74b8aecaa8b2cf4a83834caa7f27340a59496a8eb024c04b809510fd4a3612a84e1090d300602080972519273617f8f8f1802159c0a589cd0f5a51d40df94770cd2542e17f87ad09c210bc9f7930b188551d617f85670fe63da4375956928ea1eec2cb80fb29d200fc5d35475a8ea20124e6c9cd289b173ca9049cdaa161abc4e6953f289927364e6953f8b8a54824e6ce391399542e17f836b0ace1fcc7b486eb2ad24b2c642d64d01f6321499551d7a3ae1a0aa79c71715ad3a4e01e8ba6980330040a5943f2a16052ca79943e92571fdc3dd88051d2620044958ea7059e27c2a8bd4e913e9543e2208adeaa173e3c2b686eb02960bfc3d6866725964eec0928bd109062e9c301809b0492531ca8a54f38ada1fcc7c754e1853e0a84197547590021dc43b783f31c6240945d3544398860434a214c0182963e3c6008aed1d2e1baca3a943e9d2f2bec58f8e9715b951d66008f8f0fe615d42b9897c9803052ca1f814b1f1e1abca3a86eb29c22af455d8441180153863ea8e3b1dea1c8c8ffcad90b1a11048ff9050a8eb) (ReplayFast.packedGroup 6 0xda43764f0f8ae63c3a259c6610965539617994e4a3bb47746ed548d8faa5232a9cc1d12a714cf62b5933cabf3159496054118b3a504252ec56b14b94c162b3930498e70d646394d49844e3522976c09d25d9134627884d0a9531fa4a5452e786024b9a4ecc42113b157265b08d25168a57245ad51eb85e6186c3ea91eb1c9157ce1ec81db24d1577605280a7081d45de0ed9176abb3076c32555c98e7e086c34255bb8e7e4a3c34255af8e7a2d12ad3c8a90b41567e1ee87510fe956766fa8d82a16715746258987190e34ac4c8882b07520bcc1aa90b3246608046af884f113e58dc077559b93122672aacc0b70561552e6178c4aaa7f47acaf5547d85e6351c1d48df1164543ee55390fb14f1420e8418ac6864f115c19353f18a4a130a864c5c9219216ea841c3db2105148e3cb85230a914dc66358166a177310494c90ba9af34bc49b89303157a29ec57383af07b6078c6bc4f7390022014ab087671ee54bc69788aeea6334c6436186bb15394c6656c86bd15214c0e9b892f10c3657bc4ce8997134624445f6882b2b5e1d14b2595f3243e29da978cab9164e2b34add8a8aa58f2e441d395f49abf15746af47178e2e586a3e6c3790f9924561d482f30aa2078c0748353076e340c48a83d907ae22ac4598c871906396c4668ee7081e2d1416e9038a3ff537c4df8710a233203492250e5a24643ea820c30712fd06b60d681c303cd3f166588ab69b8f0dac3e24bfd88ae14cc25d402986ae00a250acde1235e3314139c1fb258d091e5fe8fc515da091c8728b1f159641041d482f3069e078c074831b190e0dbc4668dc71541091e7e28aed048e2ff415987c920e62a2450a9119048e2ff47e282b30f922bb48398a89142a078c5888b1f0d6219546f3827315ba1814229853f08824c543288ca11266036c4a0833103f62e82839cb110b9a175474b4a1595962adc1d482f316222c7c358865515da0edc07481e306a60f5418d8807116222cc6438733129e31ec4668fab081e043416f834706962a843d487ab060e08541108fbf2606285434393190eed3f167e2836b05661f245fe92f10b9a175483991ff1c754bc65fe8b3717fa4fc4845511985fe3db488c838b0c06114c282931525e218b29f8d0730c363f145fe82b30faa41444ce894112224fc46f387230caa186c56c86b51742353475553f197fa41cc30d87d520a226744888fc527e20bc43d18b910716160406d832d05464c547b685fca7e32ff4839861b0faa41444ce8655113a45be3919484a2bf1c8caab4fc597fa3f1459b916f210e457c77a516f9dea45bc1bc954aa2df19548b7861b077e567c4ce8911243e29dc3ea82f31c4d4dc65618ae5155e56ec5404fc59f8a0acc5fe8de70fee1734839915f8c36457c4ce959aa2bf24448b7921f214941ce5fe8ef49f8b2ff459b8bfd2b3a19545fe8ef51f8a422c179916e9f8b186caf5899d113a154471d4bfd848e2024ab08b9b18da091c40482b30f8a0dac1238809100a55845cd876705661f145f58bfd12593dce2b685c913e207240e6915f0c052ff64ce89111e260dc41f992bb243e3e52136c99d113a3c4c2a89348848f091c136836b06de525a136c247101a0acc3e2424784da091c5658aed164e559c1b58ab729220edc1bc8a88848f3f142b6826d048e3dac1b58bfd0c3657ac4ce89111ee62ae4a38921f06f22a2a7b9cf6b0c3657ac4d1882b069e3dcc55290bb14112ff65fe8aee9f8b09b4123877d23ae41cc5658aed164e2bec32a85511b0626a47e290e586d62ada839c36b20e6186c1b78139230e46ea136c26d21ca4dc45618b1115ca2abc1798d47210e2a029b8d0e504da0acc9b88acb15da2c9cab38ab7076e04545445371a1ca09b49b88acd15de2ae41798d47210e2a2a9b8d0e50ada09b412382b317fa1f247b5861b2bd6267448885c90b9a206ca438a0b14862a9455383db2bb12ff67b58abd15520bcc1ed85fd02ba2ff445d9658a1cb475c13690e515962bb45938afb156e195493cc5511b063f144d450e584da1df415985e124f243943e45073a4f23dac55e8aa905e60ebc1ed86550fe226ac4d4889d1176153c83952799ed62b34577908115720bcc30d8d050caa47aa872d1070c3643942ea86552b4e461c55251079ed62af493c83af0c42187c397910684db09b48ebcb1116265804ae396a31ed642b2136c24704e609b21c5d21706560cb4a5b937084e70acc3e485cd0ada4462136c5e104e62b2c4f98a3314d62bb45938afb2ace1954a5485511b0626ac4d489af1222339444e88bb1cb63edc52885a105f20bec807810d08ca119c6218ba7103a2064165887310760fd47e783ab035e0e2c136884684e71df415985e11ed609ccae5861b0c42187c1d7872f0f92441e4eb8a4f00ca241c41f88a51a4a31ac5778d83136220ac4d78e5b135222ec4d58ce507b6441c24585d523ae29ec11581e30c9e102c2a0808905c1441eac795c92b5611843d191070b5109ce12382b30f9209cc7b6911985fe17f43d6921728260cacb01820d18bd3db62ba8573007e3db2139d2791ed6175487289f7146e29bc5668afd21022b7c1d786550d6a118413983d5288543967b590e527e21e8c88c52178192066c0834247848e181490b4e438b9a01aa123c2470c0a0acc72187c928fa0dac7b98aa4a8fb0acc72187c92a7e)))) (q (q (ReplayFast.packedGroup 6 0x26744cb891123822fb462c8817a5862dc43f8844107ba205a75ac61b0aa21f3c682899d132e26844888ce523822fb472d881b16e2567c8bb864a9adb36fc5c087cf0f5e02b478983051a6e35b44d48c2d1a0a18145c2969a9adb1f3c3f883d51a4e25fa69bc6671d692e065898aef15fa186c32a91070f3a351c54583711c1a2b7c23084410d6a2e04b028d37121a244c0fd86e7174623c46b68499042a010c131510795de186c682899d1222511490f844115162b7c7d7c3711c1b17548a14dbf8f5e02b45b288092ac236fc31b9623179a3a3c00b8a7128a24eac037969b1b9638348b789669b7f20245b2880507de36fc74748119022168240bc61b0aa2489c4ce89a11222339472d8fb72586311c8ab8fcd102e4d7264bce8f002e29c4a288d43204a00649d587cf069a232448591d1192d36fe4048b65100a2fac1f7951c84db1f543ed8b26815b02b45878655015a09b45914537a7360bfc1a3951729863d9a136c26d015a2bac564944315f102b6123826d015a2b945798ac3155e441c5868dbf0c6a18dc53882a714b6288cafe8b112d4626744d0891119ca396c6c79055201e5764324864b016a14dc0f18faea20f091c8eb86350c6e574a35ec513262502b632a826d015a1af26dfcf6f16263b946df46bd95ca2b0c5799443162102b6123826d015a2afc552947f157a1af456391071ede2b3477291bd188608540869055123e253c65f5107848e18d431b92f907e24e6c62194c3021a169448d8acb2b9630b43f98f888d7b0dac55f8abd28fe2b2cae58ccd1ede3dac7728c43021a415448d8bff185a4b1c46e42fd8e462b2a056c24704da441c05686bd1ede3b9417e8aab15fa509c57b42fd848e1af47b78ee505fa04e4792c22923790bf605686bd048e3dbc7728f2505fa310c08685510b4a33944d58d8328862c9a17ecf6f1dca0dbc55c83db24c226ac6729055021a0d2c10a82fc9e4b2acc5908dbf98861f6c1ed87f1021a4b325afc3751e491af612386370c6a02b46df8afb156e3a3c58f855107e24e6c8de8c4329862a8410a810d0d7a169448f894f16be1fcc58c4dbf815a510c71d4b9197fe30b446e8dbf1721510e30d85510faa31044ce89a11222339444e8e5b188e4b0c6c791571d7a0bec17c900f0c962d6c0f1884f01d9389e70e8d9c815b091cad98f6f1dca554c621810d039e4094290852f1c4e2c9cab38a510fb602b2713cc43021a46f417f836b0faa389c2a8961d0b4a246c616918d08c21ad4a21561d8dca1f242ea8d23045209143c9555395722adc30d9552ab67091c31b86352b66574e48a90251a862e9aad9cbcd25761bea883c26d155256cc883542787b60bf410a91bca20f3c043be8aed15de1784883836b27c2509c3e455b395da091c31b863528a2245477a513ba7361fca136c26d161e195489d518786da4faa89dc26d15d62be4564855123d62c8a6fecbbd2a311f3637387cc84db09b432a8af315ca2c44afe8ac313c61e7c3cc8d05133a44ec4888ce50b42144c6fe4e0d9f2a351c747426d84da2bcc5728ac30aa247ac588491587e21bee4048767100509b6b0e86fb04da2b2a37dd61d1c1a461c136891506161bea4b3c0170032259a37dc3710df641cc3e44915ac3a09b47068915230d49e67ca8e9b150524564f98a6b15f62c7c5198915151149162ec87c6a0931bac9224e0dac3a09b4565961d230e09b47068afb24f22c9a706d61d04da202431b8635230e0bcc706916f15f63a3c56e85510ece11844018dd105820b1c82494c49c1b202431b86351c1947ee1d482f31a06269c53950579012492a706c2f315123a3c1d490570ece38328c3c26d15d945be37285d516ad3f8e72d8d8684db09b4845826d1fc645bc8f54fe39dea09b6185877d04da572c8c38ccd8c6a18dc40491fb25f109b61368ccd1c4e15448f54e27ab1e43cc57e4ccd8faa0bcc2f08aef149e2b844eb90f31b060f6c30284ff0c4226ac4d4889d1176153c2ae948d037a0574692860118d6149c0b381af0c8909b613686350c6e333440487591006389c1ea83af23d6154452995b313b6286c4ce95d3115e2b444d387cb1fc5389e3ea82f3061647ac2a8958f1c4d3336404875910063a6c9f78ccc84db1f54179826d125958964398fceac3b091c58786552c395886075861d0b0158761238af915d6154456491eb048e2c8aa35c03928d5474e2a991d2a627008c98948398e9a20e2aaec5672ab94d6e1be935a9bdf1f646f74f6d8ada3db2a76c63329d949d60529274a79f0fc49e7538f8dae4e3aa01c1d128054e8e35a93a2aa93199caa45331860e4cc2af8c7690cc600ac65b88010c763aa453243158d6e0c5249fc037127d578639395f093f30d4c4fc546b9f9a51aa8e9c02323a536367e68d8ca2ef02948bb53139f9a4c4a67fc7d919fd44fe7e6913ea91f1f3ca4753f586a64fd2aaed55d0b2147c60bd91f0a0af0d4c82b48218baa2082600c03b180122fe17988be9f133e24af04e2f9f1238ba853c467214d3e3e1838f8e889b0c0422655118032544293ac02124e94f3e3ba93cea75340949d454038132500a70cc6391c31204e3598812a0971874825561b8d6e59ba719c58f1c65456e0e8915aaa931e9caa453c188e64f02a15c65d285514ee363853aac2f181c324530d8c624c32689c2271a2557fe314965a8ddb) (ReplayFast.packedGroup 6 0xedc5668aef16422a2c56f8ab905e60ea40f1853f1a06193c72d88b2876f420c1db8ae5157a1f6ca9b43b78d5e0edc4379536876f571c5408aaf076e2b0aa9bc6af0ada1cec32a87ed1356378412d868308ae0954ac1486f8fb6273c5078a4715862aec5528a770e760d4c0f180e910dd541609091870b7a0b1c1678bd11a2a1c4a3bcc779287d4c6698c8b0d15321b5456a546b85020e8284dc603213617f26a9c3d51aa53ff69df8ffd0ca1513e31786330b66350c5c054218b92345421580969d1b13042128e8ca6832c5456b8a8317162a6a7dcc30507ce3ee2965d50519bd32a63278ca91a75042e0bd856d204e04941f380d9073e069c0854779848a1de433392cb1e2a05ec61e83e707d2544289dc56d0b722f442fd4779848a1de489d51d7858609928a0c3e705d944ee2b6962b2595421e1f383e91a860d22839c5cd210e40141f394eca04f0c1409083712459400e2e48ca18dd61f0a437c4410a7e328430e8db1122222bc43795e09dbf0914749c30506de34dc6328a2502f604941f48c3d192f29541a44c65807a00fc1a44bf5a2821f9a453c8a71a212dbe32a86b518c92d7e3e7861b0fe22dbc6c7484b89ca5344300453da5923b62122c7af015a14f41229627287e35b445b8eb52755091629e8245269d14f65af93e117ea2d7c3d780ad0a7a2d9440495612592533a29ec53d17ea2d7ca5385510efa38e43d780ad06fa0dac64b836b109536be4048edc992f2c4c58896011722246c4d49055139b27343f8484b8bc2529c2a88e390616212c7bb87190e5a1cbc30d89e714be2e446e591d1123624c4acf946b0b41212ea53855113e62c9c5358b1929ce429c3f68daf0e3a1c6c4d589a9135e33944228e5b20aa168480780bf08ca20ec692884b11ee07d43804bf596be50fa192c32507452d7e3d780ad16be09146b6880917d6558431b8ed8848b14f45fa87a70fe62fd429e8b5f0cce1e9c3d780ad0602325c12283e722750916749934106ea199c180801709ca0914a27941329d21c3c1c78c42848b3a4c00b817b0f4e1394301852126821b9c1ba866706023b7c19594e90f2609145d34edf9d26005c0bd84e50c0614849a086e706020c9406c94210f260e3c12291bc9d270fa40918c42992f1df48eb8977012a024c64b4cd98aa233625afcb5f0f5e02b445b90031ada3ad46e74b5f8a7a203476f8f0106ea2d7c3e385d920e6409c59b4bf58f5e02b4749853c8ef315cc2738bf50ef2537ca9b8fbe9d270c048828d37007e3a4ab1ac8091b8d366e31b8d9a889b486c03c81730899589e5b288092ac24b249d55623a9a23aba76ccd43204a3b62b0ed1cb050158165938a8b0c36351c3ce8d04aaa714fcaa955b3860a0d12aa9c2d90f0554f62329642a8af20bc69280490406090aa13c21503f14db656b86c315354d766aa8a74a59b194c75752c98c6e4b1e1f78804a3cf15d47574db1935625bc4998db10c9d441e0ed864e9d2f1c9c7ce4db18fea0ffc3c14b81860a365246fc1e321d6363240bc73b0e4e1c9416f83510d6219544a0888d1bc219ec119898b2cca4584209844511be238c4218b5b00ca0f7c17b83bd26d920466e991048a7b20448ac88110f5e02b46d8880d102e2bec5888aed13e628cc535956d163e2c9c2a886550d62412c74b8e9f0a7a11944578ce51bc22e045288cbf0f3a043410a83051f8e41241a48a8923ee0d3c6f24817a2a6205c7804db190221ebc0568db1287e400e45b8d6d1d6a3a3a6b6cd6d061205ec9364db190221ebc05687231b613ad604c86371b7e366a035c5d50dd601aa6d8c719162a22dc6d88eb51b9e1dc413e8d6d02f65a5a75ac0990c6e349c00e8dbf89ce1dea6d8c3ed07de373a6b6c77104fa02543338c5589ce1c4a45bc635254e13943b794d12a7914f632a85510d623a7c2338933135614f4acf88b71b612e0632a87ed135624448e0889d0e4e3edc8f34817966e3ad49a948118efa1ebc0568dbf1ada204452189cb155e2aac5548ab7157247443e787f116ce0f5495e830509ca475c711817b1eb20e7a408cd6d013a026c6df87af015a205c5938b1115da2044a3691070c0a55f4b2b809690232bb457d904b0aa22c445358a3313e62c9c04e809b0f5e02b418291070c0a1864abe91d729ce2c643f68daf13560bd417b8ce51021205e6df8b810f9e205c4ed8a531436563c8018ae0902f36fc5c08d6d18aa143c3be8816a3af34dc04b48178aa21f3c30d8d05133a265c48891c117da205a8bbd2c9126531566df8b810f9e35b43d780ad1e2613941828d37012e388c0bd86051eb234141cf899707aa31526b6cdbf0f5e02b46b686451ede073c0e89143860a3b0e1a38ec3069935b66df877d0f5e02b46b68a4313962abc5558aa9156e2ae48e887cf0fe22d9c1ea92bd060a349c69b89589adb36fc3d780ad1ada2c9c5888aed228651b418291071a6e18145c2897ca2872bb457d904b16222c9c3d780ad060a441c3028b85228626ac69d8b191a6e25f28a1c605170a2bb430c865515f615445358a3313e633948e0889d0b420bdc2328b5b1a4a0a1c26d897ca20f2beca2b8dcb06e2383456e4d6d9b7e2e043e78d6d220e276c5298a1b2b1e400e5798d050caa26744a08911243e29f41b88e0d15a2110435a872d0cf61cbc80151079ada36fc5c085510f9e1df475a96011a0a)) (q (ReplayFast.packedGroup 6 0x4d86830954d020d4b9e04c809306123e627f4c7cf1fd1477e84091dea3cf14ac29786a2a0c3479c15f8eaf0ae615b463c4f99ac3a0e927abc2c505921a9275cca85153a00a456c49a59d72283215fc107057e1e9c331907302f62e145aa860308a6027426b89a496ab05ec5aa8b849c833d647208e5780ea3d5a15fc1071cae1b6490982bf0ec23c54351860308f64c9215fce57057e041c36c83e92205395e0838e57013a3e643d386650cc6025c0bd8b850c06141482ec453134b18b414081ab13493e66b118e57820e41843d386631f3241740bd8b5596aa395a256c4ad04c14186a1f90610ae615d404992e6a0c3041c15f936102f205ec1cc8b5920c14d8608382bf0c0617f428284e70c5a3aa40d491f101264182909c5730aea4f2a881cf7314aa2e7435242bfa206349c08386d920e60afc3b086a308f6025a839c6650743484c5a842bf9a4e041c36c9073279615cc9b083a1084e1dec301876302e61a9431682bf0a121e4a9e5c03f00821aa29b0c5fb0bfa05e47b99303884e01021d0c453020e1b6435486a3007e1d8c7188573050205e473d8f5907412d2623d8b489f333e6408352e78ae641840834ced803233b2881d103020e3d4ca1f51df95de2b7c55c8aa300522a2a881c1071a4e3e6488150739a4e0914038801920e5440ea1f8d27020e0914038801920c141ce02093cb14194186506876d2b2541760838b851f31407e1b78f5c9f331994a6c4f738d5238c43514f158a5214943514edf8d4a14b435442479d1a091a769cf9915a93a4e1dd8346848f40941234e8d86de3ee26b5d0a515112f3e1848bce971b01e4172879097030afc3c8422f8f9e08ba45bc2eb05320a841ce4247860a0dbc5c08a55068d09166b58099013636fa083c2450ada041c3188247116e1724aa085bb08e641844048b8d1cb2409245bc245020e18c445b88090bde3dcc3e148b7848a041c3188247116e09140838631048e2e342b689f11cb335b4a1f4b8d81362e3475a92f4916f22dca1f4e298e462b626bcc0e9063d348e4f38a2714be2d8a676c041007a1702664c4e729bd325e0908371192e401262ac3f52bad30ae173822104c929266858b1089b7186c6aa8d50876f2c4432a8a48820f0edc26d8245020e091c319862f06d630ac62a94c91c72332405081fb2a0a16cc3e486af0dca33b4ab8945c99db26ac4d48941185a24b4881918c999317343764c55848a0edc08382470c5e18cc6648c2b8dce2fe42d9953692b31b9c72144db820e0edc1228c55185652444ac892d2c6e4bc426d91ba98571b9c6154c55848a041c12383b718aa524467696371a4533b60839491048a014c6768d23a37652fc30d948698ab18cc31786e706de31543e44959820e5244122805312b233b62e696269857390cab28959a60635e453d83531551136e4ce899712222fb480f8d3b15ce487c5414325a3be0e8a085c3a71855041e12283250b920edc37287c9020e15b4967836b26d6042c7468e292ca1042e18282450b9215b469b90c929ae042ca764325820e091419284da85871e5c3c782c305d50c96180902706d60284b01965f242e0c9226dc107048a136c5938aef1572409c54594b52c09136e69184db294e041c4ac8ae514f62a4c5678aa90d862bb41df8a17149e275c62882071da525660838e93215e1134a4b44db820e348c7498245060a34dc26d8ae513ae293c50b8a7b159e2aa4b18897f19da46bc78a83d526dd136e12283051a6e136c72c8959089b186c22649598c6618bc1828bcd0216256272cc6330c5e0c147ca810b1271136e12283051a6e4b3c2b695910c0a3d6472c84db089a24e2749caed15124fec55b8aa115ba1e8c0144d23848a409c083c2452bc2041c76f945c98a3230c3f34a498d6a2e8226dd2e726c22562226d4b5244d041e1db824520e601441b78fb9060a1b9c2b6924b259e3a4c3e486531ba6529ca10944f0b82049c4f88a491a4607ec106844d007a01d426b854309b6041c298860506561ccc3c483a704ca08549fe93e118a23fa63f38c2d1fd1314656e8b190d6a2e846288d689493091496783b70dce0dbc3e48e931ba650842b6944f0b820434839905d15ca2a045578b11243e29247d5505d848a4b3c1db86e706de1f247498dd3284215b4a2785c1021a41cc82e89ab13522194616961927a658ecb1fc61b072558ee5448fab156d513e1b78fb9289d417612292cf076e1b9c1b787c91d26374ca1090730ada170408693e1294e417430d8393133a219438c961887271c641c954978e322a0a82ed4e715122adc56e8b190fde3eac35a83d510ce4174ad9507386de0c14839486f89861304283854a8ef30ddc08a43b78ef20914406886f076e17246499496876f0edca1f486f901a09143bc82470c6618bc1b79511287e088443785b30f8d58de2e4856d02420dc408a9627095e16f2a82d505174d58be1b586f10f9158ae55d9283151d589e376812106e23e3c08455e18b923712a9bcc0d2a0b295462150839a860bb26e2c36f1e050ede3bc82450ada0edc3f986f1225a420c5668aef15720bcc6e25083a10604e455d8a8f171629da1dbc2450ef2091c319862f06de0edc62ac5b32c5e21be1a4834b0f520c1c1fa82c7059e315404a43b786de09143bc82470c5e15b4a7687c9044254141db82ff181a34dc0928c64876f) (q (ReplayFast.packedGroup 6 0x51ba142c01b0ace426c7de809d17360a1417794f693830dac1b882e307d60c144e087bf289e4b246428ed89383159c2c8810519f2349a294c56705c614a44e0915d28721624a1185fb21da534c1dd91cd29d61f147b987fd1fc1270617185291382014459e8c010c6a18dc8e687c50ffa1fe4aeb8227219e581a8e6c6370c6a1b8436c87bb190a535c7ca968b12ce005c718cb8b003932161f893569803159c171935f1c621f14404908305de321417f947713fe3002642c3cd224a453a59ec2e30ace1f242cb8c85167a18d431b8f652a0a0412892c28529b90cce1999094a10708941764e3185c61b643dd944f100a20049f783f329b631b2642c2e30ace1f245188597167a041417f8c01aa16319259ec307220a031c349834893830fac1828347270a0eec7cc452985c6174c889943e86671154b5342e38ace0b8c31890c905c618c460185c50ace524c1f58eaf085657a2171c3331012159c17185cf26d24c84aa087f30a520d3c1b887bd26d6270459e8b4d254e18141ea95570e4608b65508acb045a2ada59ed1cd10dd2706294936b06661ef41b882e326d2159c99087f30422173c0828c850982006c7bf452986662024171856726d24c843f985cf0f9214a431a86370ffa1fe40d095d7138206fc2cb8105060e031c1a349c19382111c25c809501ea056a4e0c5670b22165c3138a0101ea199c600492b87760d32294c2b316f24a6c0fc42e393820ccc99094bf15962bec56e8b1108c220242b382e312560dbca6c852892572c7c5888add0d761fcc49583a9156d27062b39321066655044048b3d06de1efc1b58211079a38c431a86370ff22704b08932b0c4e28043d486671dda47b42cb8017018e5512718c33306d6159c1b7821110121efc1719541190a55a46ed860522bd32167188567066655041e688090b2e041485a91050c061c0c3848807054a0fc41774b3da6420b8c2b383332a822024aa687c9190a18d43fe87f929b2121c3f98b3d22ba162459f860123da0eec183922c967b0f34108825523da0c1c9168345018e494459e932a990b0ccc404856726425504171954d0f92420c29487f3229e01dc039854d251a12147a891ed060e4414916930b02461c0c9bc90248a530ccc404954105c655343e490830a520bfc6428f6918c9420e2b395690b12376a294c3331012159caa082e32a9a01448a7807700e6153494684851ea2420c2949595224a024a841c3f307e2420aaa6c6f129b20aca171c3332a8220242e983710f921bc415986350c6e1ff43fc89c12bae584411082e3265555061f58d6d254e52d2a9bc35114e5453e2b3914ea9b318d431b87fd2bae0884ab554d78c6a18dc00c54bf9ada52fc9928e8ea9a3107cab454c99abe3492992c5670c6a1dbc2728f550c06199c992403b802e006401d41a183ca06840d28594a97f026c75a54b59d6a3b62a43cd250402357a718c5672bb64cacadc4529900e0acc71892a70a52475e3018dfb212938c68418e3123ad0b8e13c82e305a151ce07a8596965f174c1bb8b2f287306fc3e4532186664aee404943ea4f3173c6334ccd8c6a49e229ece3d0c9d0cce29e8e9b06664b241f592a71db10cce2b3853d1d3633341998805254e49e631b951086673a6c1f9927910020acc3b787c5002e0cccb049094a4f30fcc31a9510a15700648f64f3da2ba1c3a765c2552c9a0252666d24b0a7a2fac31b956101ee14f43ac880307aa2fac31b93632ac21bdc2b38cef07e21fcc7ec8ccd27de49e47478967002e5a2c95d835320862324018890b040e46bc467453d8a7a5584a1f45ef8ba642aa29ececb0a7a1ddc40086370032005c4b99439003914f62f78fd90a7917be2f790208a7b4d8c765924b0a7a3cf4402880328e618dc666873314e2005c7ca8e8f12ce4eacae9968b075e0d744b988c90062242c0f18461179a1b0c32e8c9d1d3e4544455855d0ab6188430f90c69e7b53141ea83f327de29c400b8f951d1e4eac97c95d32d160d744b988c90062242c82181e3075e2f3432e88cf11a60bcc457889d1cb64c8479e855b21d6431a765d43f26c63b5c3b386fb05823b2c3c885670f2a06fc2a485990a0255fa765c6271d9551aeb058ac29943173c650544f8c6a32d25a4c6d9169145163b69144a84312047b953ff844a0dbc72e8ef2a6c32aec56386d5151d301e60389f4a0c315cc27390948e271db43894e418c0617ec0cf84e093bb041c15f89dd0c6e0fbca0a8d9b82f20fbc31b80990136366c7cc8573060217f4720845328d5277615f810713ba1b644048b652ac22d263af932c93bb0afc5a4863520c2277272ccaa115ba2e2c54449dd857e2d2408386351cb200646a1801d008230244ee50619cb2005a82ec37713692d463ba809508e23b6a0d1c1a303c92d26083905d057e31e45a4866516a2007404b94389693417408382bf18f22d2400c8a65003a1da44ee4b49820e534404b8fbf1691417608382bf18f215d40bd8b85002e180c27284d720b931e61f692da92ef56dc574492b954224ac56e49398ee611ec35142bf820e0afc83086650cc624e40bc81d125cd24e69b081070db2418433287a9057e31e43178c971272005c1f393fe927319949cc803f12ee25fc04a897d12722e9c2268bcc98f319147b78c790a561484297957d0d56114c11293fb85d61e4a9e9c2270d55) (ReplayFast.packedGroup 6 0x53a22ac78b20ca312a0a7c0750ace423406a80d1002617f413f92510b2242d40a78e3927b6201c10a873327fa35bc3598c4881a350fc2b380130bf603442fe817908aa2e145bc8765299503460688567002617ec04e8e0501324b4413f40d180ea203c2b380130bf60274702809904fe0fb440240138c6a004c3138549265650fc03a80d50c6e023c068851525510346a1f80d500ea023c31a80130c4e152499582870c0a034428ac7671a41034631b86350c62535c53893ab002e259c74786bf08c225cc464803112161f443d88985131e31bc64e8e5b22da1d1c3a495d91085004e03a9467002650fc3be80750c6218dc31a80d50a2a0a9c06845158ace164c2198e330a2a16542ee8df31c721c6449f8b0a9be738e4588893f8d6622e40fd945a8a2b38e4a628df31dee008c38c8b0b14be2bd456b8ac5156235bc359846106aa261c4c6898513223b8c4788c9d105624fc28a84948b2738e4a628577211a37cc77b802301b6164c2ee812b0e322c2c5138af515ae2b14558846121660bcc6e84ef78e322c2c5628ab10d660bcc1aa906c9be738e4a628b1113e629ac57d8add16322b2c55b86bf08c235bc1aa8987130a26447718c9d1056314e3a3893e8027314c81e94231c4603542b3801306021eb42128668802705cca1f80d500ea023c31886370c6a0fac18280f700263b643fc8cef1be61524759cd2100f137ce219844928f53486172879298a718c403a856724a216442ee93e9029e314a65cc987131a30b44a78cb889d72abc1da8b1085070fc48c340d581aa0a0c2758663221e18c4a0a87691d520fcc9d44c01959643e455b44eb81aa0a0c31889a4850b4f542e0428381aa50fc3af8f0d07e603543188283287e1d7c78682850c4e159c34893a90a9213ac96246918c62027423f93bb066513ae3138c010cca1a44275930c98033c3452a86290c62159c356847d21363acc4904285a87e0a0c06a875f1e1a18c42b385fb22ba027a141c0d50c620a120a1c1772135035606a866302860a0ca0a91dd134a443c2408c0907e629524d2c769100201d4407428381aa1da4331863504ee0a0c3c68d211fb51e363b486630f1a139c2408ef718111e3633187131be60b1c01542838c6a18dc06a86630ed209dc03a82830902006c4d24283ab1a3dca06ac78d0506159c06a94d12ad23b5476d40d59daa453c313860500ea1e3414181430ace201c60080d521723ef41f88332a173519c34c8fa9182103562b382830f1a30044ca80d49803026c6004995900e0fc4112932d0a4a1aaa06ac283100e050c03a85672616180c85c81c9298e03549bb836d1329453e14181430ace17ec8ae809f224b3b544034ff18d8a2c7a6e6c66501251e36141814300ea159ca1f875f25421b74400878d037e027c99586271b9a0fcc1998fbd079a44927dec4ab01f626527aac09f100d0a0ea1f86370c6a1d7c141932d1a4212049e94d218cca45c2141c0750c6a18dc0a186af05061814995828701a20a9c69087b113de28bc5338adb164638bc4d08e5b0e5a192c32495d903c23fc2690c987131e30b472d96b31c5e3f344f98a330c961924aec81e10a723fc234ccc87185a38bca5e4283a87e1b7431a8637028601d42b382831d8a3a3c0df908d0bad0a0e0df8283012a01d40a18d212ab90a0ea1f8143190a19943af86370ace1e343fe90e90036109c34c860105a205f4039828293831dd411186a513821aaa690cd2124a11e2e8238aca8287050c33187691ada09dc7aa941507de299213bc6350c6e29920a1c285028650fc2b386350c6e3ef499585f104ee53341f6878b012909de3af86652a72535c13b82e505a206fc34c84309f7b18dc31a81431f7a533403a8567012a0c240bd8e23037e0c94275908d1cad3ef62b386651d5d36fe6af916c98f33b04a64477b9a4216420a1c567028636fc63c956922ba24e43bd4dbf828618d431b903d29d63dcc3328fbd2c65050e0a1828499af0ba43c949398cca24e2142cc7916f20fac18287732d263b620a1c0750ace18d431b82850ebe335c99687fd1b7e49442c885dd060a089c0a150cf8d961b34548506d877e46526dfd32b0c4e275617282e38a921e4a142c0750c6a18dc4078cd70eea0346a6b94cc80eb01d417186df0ace26e406886630ed2481c5ba40d180ea4d8ca1f407585c6159c1428631173e300c23f847d1b7e01d45ba80d113a901d698584eb213601d48364dbf85c618c4601847d08fe17142b38dbf16aa30ea6dfc2e30ace2dd43b486631ada0c249928a0d29ae36fa7edc6350c6e50827dec6271dda06fc7b94ed58ebe50fa718c2230d55349e0f0840899af3b54996429b86022eb41e4829b0745300640381c92136180c59ec4271db5270633284808a5320247ed43358ebe2e6a142c2e30ace0a14331876916ea441450684e71c950a1629482e30ace0a148ae89c1066a18d431b94eb167a01d431393052c22557c3df8c84967b113c776963d29ad0cd68ae94d12ad2199472093ef0f5a201419a87bd0d5127068ae856705c63abc3328eed2ad2189c31a86371c46025476c428586d60dbc1b882e313820a143df944f190a2cf431b94d7002e3e54b458967169238c259ec2e3190a513c2b3914f100a01dc0398cd6850b159c17182110b22165c0828627216a0c1c06382850c6a18dc00b82ef87e2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x201a12fc07500260f3c06a8b1115ba1afc3d8898f1cb626344a78987190e121c565808f0ace2b7423086bf146629ac3be86f70fd24e8c6628215056e097c747850f169a1d5430289692bb2022a12fcab71a5607ec8fb82e704c2097c1b68050890f004c097899a879f314c1e784871bf2004c09780d50ace01d44f8880f1d4d121e1e78df318a6121c60f8dcf1bf304bc00980750ace266417f8f692a66024c38181770c05307e03a812f01aa2c4458f8b2d131a307c39989989be70f3c6298013025e40a41e48077060259a41f793251db136fe2b39154983f253c56e93a315f515366af88dc8a2b561c2fe4487825e004c06a8567169a13947208627090a15347a843cf9be604bc00980d500ea203c6df876f1d9e0f3c40291dd039a120c60f43cf81aa04bc6298df300ea203c0098dbf0ede37e428a86f70ace17843d88987131a30b464388bb11e203841e789d315b22b745538abb2d6645cc39583a91a560ee417987d50c0a31ac44a85fd2a12057415843cf80ea03540978c531be6203c0098dbf0ede37e428a87b1131a23c40708987185a3b3c2b383cf090e1f54af586050bfa072440243cf825e01d440783cf00253b3e62980131b7e1dbca884df99d9e29c26f9c01318a636fc3b794b49b7f01d4097899898a701d40978013129b1dc44cc44878f62263c72d8985190626344a789cf141e2afc563900908c23bc464e8d09216e43d429f873d0f3e1574327872b03665722097c075002618d4629875901aa023c0978ec5129a2c8c77186310ace121c846917d19bb4574227870f0a0e37ca243cb0f1bf22b6c57c8461090e33746df4df98d6a2b6a66ec43315922ad41d78adb011e45f477b88d1133e54d466e849511da3204219844f1bf2141c9bd4ef7970623c424a853326f637e26dfc2550ef5337629986470f264dec1698a9f06a2103a097c0d5002601d43188c530c6a1d640478dbf086604bc31b8f810d661ec44c68cdd11e2259c6a190252756118424a853305fe0d343fe878e99bb01d43188567002618d406a8c53025e33743ac808f1dc63bda7c0cc5301aa004c03a86310c6a1d640478ee30c6e29c466e812f0ace3bde04a830301f616542ee83f1023224fa66ec0d5002601d462986350eb2023c771917c89d735b476c412f9b7e10cc009863518a61d6406a8075011e3b8c3be86310c6e33748be84eb025e3bdc97c801712ce4eac5e6897b0faa242c46480310d7e11847788c4b06aa0bcc8ca80b5130e26344c2898f132231bc6168c8711e2320c72d882b1d824e1c6958495216e402414a8647218e087a77bc6f70bc20a9c77b89d314962b445538abb18960d541d482f30faa261c4c28c6f2be63b046168c871176320cb598d2b0636187c14a90dd107e207c44d88730512059ca724ef78eb21afc3d8898d11e203844c8882b131e396c4c38c87185a0a9c8048ef713b6286c55f8aab077234ac1aa829520a62d845a2853508be125277bc6bf0f6226444158985190626344788987185a118468484950f3614ccaf5879326f61f9432382d31f52103a097ca6b14662b7457d8e8f15962adc35f84611de20a9c625835507520bcc8ca898d2be602d44788495093214d40978e6889d717844f18a2314b62b545798aaf16222b0c2758a7118961f544c38985131e31bc7608c871176320c72d80951a5642dc80480b3052a3494635950916b5337631b86350c6235b4a6b8cdc9b7f004c31a8c530eb2035403a808f1dc618c424386370ace09548468cdd1b7d3b8e99586270be21524709c70f05321e4a6dfc48704aa36fc3bd89669b7f36fc35987b1131a23c4070898f1cb626146418987190e30b424382550ace26043bd92f9002e4eac5e693430772402446480311a121cbca43477b8ef602526f9c2bd0f251dee2b3877b24a136fe2b38aaf12ca2b0a66ecd6d002e259c53893ab179a3a3c037890b119200c435f846118960d541df8987131a26146378c87129e320c18c8d090f361e7c344829503d636fa65cc80f1d35314e31a863700ea203ca888e9b0025312697c8965179924fe1b483468a2b1ae435f8ad889572ad4a7c8fd31eb50346353932a8027004c03a9466802712ac06a80130a2a1fdc2e380d10b1624fc9958605189232e44ce8c6f0f6a0d3c17f8cdc98932c4456e8a890d7e352a49fc0d10956181400980d50a2a1fdca6285c718a65552353c3eb127d14e61f588048957312406a80130a2a0acc068932b0d4e14e465c899d18de1ec43da834f0956014499d8d2185d208341334cb98c0a38ba29cc0d501a24cac28a8013189253141438b1115ba2c6432e86bf15f62b2c5198a6b13e618143d88987131a263c616894f1cb6223caec87330e921d1c42184ab100e35441ea81e32a4619441d685391a491a9e30286a71f1232e44d087b51cb612ac1b08f811ff93126068851501aa1814a628c4918a757ac4ce8c6f0f621ed497486bf1f053126a628b1113e629ac57d8add16322adc565865d0d7e312c2308987131a26444a7882b1c261a243a48c528a2b0344995851507d6004c49fc30516f2472c3b387650f1705e476c459396222bec56e8b190d66384a28ac075101e0fac009880481a3004c06a85670bf617f45e8943f01a2170406781c727422de48ae827e81a3159c00985fb22ba03420a7c78b156d03460688013013e) (ReplayFast.packedGroup 6 0x27c03a812f096e159c80b8b7310fe0fcc40388050ebe1e1c3c2869896e7151426284bb009a11d434c49f18392279660a860289573de42558a8681a3027c097801301a227c24eac28105152696097809f0ece4de24b2c5d123591a6634c94668197275404fc075002604bc25b809f0c6a18dc00b80cb0ece40f44b2844b2846388cb08817112f701e41728f9a92cb04bc99582e500261d9c40882270d56127c3c944b78db6023a065c12f0c6a18dc04f80170ece004c2b380cb2c9a03ec995859705ca204436d8227096e2f1a256c2271045032e09786350c6e027c00b80cb26560b9400d8767002601d42b38c1f10220c1c1f888bf0db64e141138bc729d20dec1688597042612b245fc3f112c912de25387928197027c31a8637002e494406380cb05de204204fc6370c6a533c00989a50c6e18d44bd809f0026591c3188f6500ea18d4097856713ca18142f884b7011e22fc17f8e6107e20d1c6e78d01069e013c25f853316e61ed459186491c3a38ba5b9cffb131d22fe1f688be93cb027c92880132c8e18c47b2856713ca55fc730842f012927961f68301068e0d3419182c50739027e31b8635299e004c04f89a5888e025204fc6370c6a027c4bdd4d72995027e2b38013025e027c2f884b700ea023c318932b12f6519c25b82e50c0a1d9c34c83f113020884aba8f650426373c13080950f261ea425484308d334ceca308699130d26061b6804d185512de06a84b692f7279404f49659b9e54b2058c195103e3634058494d948645d451f44b784be025204fc01300ea159c2c8809f24a2174478c819b171e519c4c0871912c904be25b812f287e01d42b3894d1c1226624a6c075096e2534a1f478b8ee24de23c2c04d24ad152e3668a9c896f50fc31a812f0c6e005c03a8cb882fb18d431b80170ee2004c2b3866316ea2804065817d0b2912865b98a7684ef2dcc540417d894212dc351412fa87e05f413b812e84ff430455042778ace4c943c5412f802604bc2238093002604bc22395a882fb04bc009844712f504bea1f801300ea159c13b817d2656189c4d2827f2c8e1e1400d80fb0b2e170c5ca8ccd025e1dbc629412f8a9612240974ccd81f656925cac5671ada4c948f8478584ee50fc00987850b863c3c5ca478584fe50fc13b89a50ace1e143c58df3199a37e46808e609997332c5884df38132418404a4785a87e35b49928eb5199909fe6f9943f04ee159c3c2827f1c131dbc00b81770c061c0c8824df380ea09dc4cc4c1f8ba251ca3c2c17d0ace50fc13b8c1f0f1601d44d2827f0c0a33346f987330f0a115c6fcc25501251e165948df90f622c8c58795350caa1e126fcc98d129e332c9cf4df384ee09fc60f8567287e1e2c666967b012533368558e8e983f50fc13b827f264a52d23c5c09b09ca425213fd43f00ea25320bec277287e159c5a68ddb0bfa307ca3b964d02fa1e2c049827e82fb02646b6817c983f09dc4eac9f1002509de13b85f1265650fcad88ccc84ef307ca1f856704ee5934928957f09ce25ee31b86352b5109de60f86370c6a004c03a85670b22174413b8ec51d1e4be45e68f9512f60bcc4ea4277a87e18c413b8c1f0ace4944abf84fb1fd6139c00985910ba201d409780950196031c6e7c3f127e509dea1f86630ed209dc60f943f0ace49445ba957f0196331e2738094983f18dc31a84eb287d115622a8ab6982b1494213909a96b34bd460f49f18ace4c7c6df49e587d6568a4eac35b182925965588965158922fe1808cf88ddf203c40144fb884e3dfa27ac4fb09ea1922243cb19159621e455b43cf8cae2c6212fc471086104be377804f097d03563328094813f159c2c889e524a1004e03a825f002604bc4f88b230eb20f3c56480d50566159c04f809b0a2a121c302932b0c4e2ad4a9a8549133a1e4c45782e90ef7269c54f409f80ea097c009812f13e22c8c3ac83cf15920354159809f0c0a4cac313877b09ca314c3878ab504d24a9c1ea88be8ef72754954409f80ea097c009812f13e20f3c06a82b30ace2d346ed809f0ef64aa24f8c07504be50f21e7c25f002601d46b693251d6a4aa2171cadd198e2bea12fc12f0026035403a83cf0eb2023c12f82e3090f159c04d85152656189c2a4879305320a8414f8b591c12024a171c25f079e121c0098759025e0b8c99589f118a7159c04e84e51c82025c3878e4b01f628464df8a1093e30f3c243807501aa023c6f98dcf133a2624538425f879e121c06a8075011e004c3ac812f04be3c348ee89f10906027c0e6882c93e31d642b38b4d09ca4cac986851f1c25027e009812f0eb23c3406a8567013e27c212fc013079e1d64097825f100d14566ed851484bf0fcc12f8013025e0f3c24380d50ace314c35987b1130e263461688f11bf22d342728e410c0a12147a885332bd65acc3ea8aa5157e11842fa8679092937e61e78c530d661ec44c38c2d1be7121c06a8075011e004c09782e30c0a4e1c6e7c0130eb204bc04f880685c7159c6ed956904fd027e2b391dd058255a404f862705c5314e12f8075002604bc1e7848701aa159c56a8aaf15861b2c3d88987185a39243028b4d1bb629c43bdd5690ef5097e06a8b1115ba2bec35f84610f6226344a7825f01aa2c4456e86bf198a314c10a8013025e159c30184e72662024a629c3cf002604bc3ac8c1f8392)) (q (ReplayFast.packedGroup 6 0x24b2097d3e128ce433c3d88987130a30b4641812f2b59079e30d8dc08077004c3188635287e05f49f0803b162e2b5c95590cf08820e1201dc631269a004c31881830c6a50fc0be83ed27c218dc3b382610076519486781e6807753ac01d8f7284c3004c0c1943f07da4f843b386af037e519c0f3c5510602530c3d8898519064154894810d08ae079c0bd80d901b600b4220939483cf530c06a80950d5a10c416285f90749060ea1f8183096e2d4400d81e7044e0fc4183940483cf1d9c1738223013e079c130821389521e4a0f3c76704260b443fe87908307004c318943f0c6a530c0be818303ce519c85c904f2b1e261c4c28551185a24b41e7848683cf2bac55e8aa91fbe2a4a0c1c3ed060a089c7578665280905f636e89c082e30dac17f9384825f415408682ff05dd032e81c8b612476192204fc6e31c6101d61cd8ae8807710942284013825e027c3ac967b0196159c0c180130126561c18180fb01b20734403401383ce060c009812f013e1d6403a84b702fa4cac13c860502e24aa4747803b25f231044ce8c6f0f6a0d3c1af8d212d15060e097809f0eb2032c9b9809f00ea004c09784b7019605c40be81830eb24cac13c860504ee4aa213cc54509ca384a13bcbcd2a964e1a108c66314d105f62b3809f019604bc3ac851502e22d34009821124e63e545dc8ddb00ea4aa48128041105a3a3c25b817c8423159c04f8b4d02e2032c09787590a2a2f347478075255217f40ae8c4b130e22ec0f392f9256e52320f3c09f0196060e4cd812e82e3032c0978e51013d032e31b86350c6201d4009812f096e027c3ac8567019605c476294d7265a4094747803b1efe05f47ca81010ba206840a9417d80764cb41b08dc103c61ed44c789911cb620ac3278533097e495c3f28f9b05a6103a0b8c09f025e050c04f80cb00ea004c09784b72d1a1d642b38171171a040ca3b859509621e3a0b8c6370ace032c009927303ce01d4318809f1ada0a9c09784b72d1a1d643be848b0bc21ff413c8433088e0254059830301f628b40be85950ca612c44bd8183085e05c41d380d9021a4dec7cd853705a60d3c10889ef145e2c8c57c8a87161e2a7c4c988cf11a6339472d872f0b52119c46f4211a6761ed44c3898d131e264445d894f1cb620ac7e684a104ee599c15287d518f6434445c82950e5a349441d8c6b18f64344207950903c6206453e855b04210a965448993154109e62b38d6d0c62004c2cc964d1d9655fc5a884fa8197027c09780cb04f2050e99585f11f49032e06580130286111c2198075025e18dc31a8631096e027c3ac8ec5179a4cb400b8e8f27564be4538806f0b6a2324018890b0faa312c32a88b9130e31bc396872f040231e446e42798c6e004c097809f0286111c15281e701960f3413c8333085e0252199c075002604bc04f8143088e0a94b4687590ace01e47cd9597012a16543d480c7117d0a9699e809484f35a341728079012a57fc0f3842e84231194ad341438c6e18d403a8013025e12dc04f87590196050c99585f11f4a1c3c7628d431d1e00ec4df829904c2175a0a1c0cb00ea18dc31a85670422050c74d809e8287032c03a86370c6a159c0a1821198923b120a1c7fd025e032c1e68013013e5a343ac8143066601e413c82a52aea0842217c171212d0cce04f80cb0ace1664abf80f9198d050e2b382e522fa01e404a80f90b31032e31b863509d6027e065809f00ea004c09784b70ace050c314932b0c4e10bc223858f06660bfc73094e1094a1d7c33444a5825e004c2b39379100e1e4ca8f854510fd115699d87b2885f115400980cb2c8e050c313932b0c52027c03a812f096e159c730842f0ebe1d9c3b2887f07e620143c384a5199a3402252c4bb097e162cad2804e885f0bfc31386290026159c9bc880707e621fc252881101f62eec5b9842e894b18a42b384e10c4e51d222ac1432656027c199c6a7025d050e065809f00ea004c09784b70ace17ec2fe8143066611546fd94ee88ab38cc2b385fd002649cc2fd8e0525820eec6578bbb2ade0bfc217c33713e90cce2b3809f0bf6050cac58b788287159c065809f0bf604bc0a1875f1cc210bc3344143813e050c7aa40d18a8a1e3a065c0130196112c223809f025e159c3c283332b161d9c3b285fb0c520344a3a43338f0a004c065844b00ea04bc04f84b70ace1154302862906664de440383d52a3e3052199c0cb08aa162431486050f0a38cc009844b088e027c03a812f096e159c403951f03ca0fc46d2887f094a12d402695250a621a642fb8bbb06660d0c52e445581961e14719812f298a004c2238075013e12dc2b385fb0bfa38140ae809b134a55bc1ea8455095626f4a948171012d26f65b985951f52413c4c88b9510561f9495c8f9a88ab115459149a58026032c3c28e3313791e1600980cb088e027c09785670286562c3b387650c062d540bc94ca8287027c5bc40d1828621fa065c78501961814068809f025e01d44d288070ebe314a666c5c31c59314ea338c1f130e30b46e08d50983f307c3da49a581a2032c30287850c4e18a44d28075025e027c00984b70ace0f541f98c1590fe2e5460a87b5209e2dcc60fcd6f25d1305655a8ac916462a1ca9a929921f12e564c38991185a20ac6a88e2f18012dce1128bba8f0b004c2e880cb0c4e18a430280d1134a) (ReplayFast.packedGroup 6 0x201440787651b363b62275c7b1130e1c6c2a887df0cba237417c82fb132220ac4c6894f17fe0d7c38e923900ca241c270942b211113864c28c83095254642a044b58c3234921c0c7df10fa0bec17c914b0fbe0bec17c88150022220c47f870104de0e04803821c8963119c89444ad87e64fbca6a44ab87520bcc3ef83d704de488c7f744a585fe1292254c98f1cb6261464190550366193a252c11d127d125e01c8035256a286a243c22527c5114601c803524a6286a217c6d10da62a421e6c1e314f10eae220802c87370e6c2a58b1c87371b243628a9e870b0bbc58e83338d962b62177c6c50d8e2b6a152c44115b505f60be803100264d7c083417d80620fc440288070ece203a065c3af20e100ee1d58b60806318dc31a803b29ae005c02080310026041c6a18c0912e62d2490440318c6e18d401d94d7002e242c46480310c624eac00994511d8a05f45388e8f1db24be432a944305e6412c62583550752261c4c2898f132257cc6f88bff190e320c72d882b0636415489480e308ce39a408983d710b20a340654271979a3034b45417d807618d431b94d7002e01046a18c09299d023e00b92d8807700ec0478013020e198c3b886350c62089c87486a50dbe3324240412f806a39a2058c6630dc24512047c0130c6204bc01d8d6d015a0fc40478af3157e56b4ac78afb133a1f546378c370f622aac360939b1529023e0098631025e00ec6b680ad1972023c05883f104e235bc0098631054e00ec6b6812f015a32e404780b107e209c4152877d130e26344c2898f132205f45ff8c2d187e320c72d882b0072115c23390550d663f34623855107e20bbc8078497021a1bdc199939b05fe2a841a6835f042a3edc4e8895e866704341538ab7066651f48298e68854b35bcae58dc1148e283c4c38985131e05f45ff8c831cb6119c6c790552bb20a92138cac314922c44b00899d0faa370461b891119ca31bc5408aaf1b1e41543da838506d24e6c06d810d270102c60098631007635b405683f10efa0a9c4eb8a4f142e2b845728aed157a0ebc3ea839b0f6209c44c3898d131e31bc233846508c230b46438c3f129e396c7608c410c0a187c8be897f016602c4554939b15260d7caf9831481630ebc1798355232a2e9414a80b087371afc3608acf152626049cd937b14f62aa42998d0d03c627f2138c013007635b455e8aed0c622b841f887b1130e26344c28c2d129e320c62085a10c0a1e7c8be904104e10cce1a793eb1f510bbe2a887b1130a320c05990dd012a00b42198254854b437473442718b522da4344412f8c6200ec3b886350cc604bc25682270f1a1a92097c03b0cc6203c754802a8077004ca1f87670076041c37d88090db23b3201dd43f0c62004c01d808f054a04bc05682712b1e56b46e0899d14fa31bc3da835f13022a52138c03b0c62004c09780ad054a50fc04785e105de0c2c13883330f6a1ec41c286c10caa375c1cd9443151e260453b439b9542260454443859bae0d7c540898115310cce18594c5130e26144c7817d185a320c72d8a4920aa3f341998ac516321954a21433388ce2ffc6238039185a1544153865d11ba0ccc30d92c3252a13d430d900f2bb2210c1e08d24866702fc178810d054e2b2c17c83f11b860d1c0888369151109c6a6289d7149e285c573948315ca2af457682710f6a0d7c1b08a93130229ea138c3af130e261463788bb19063b04390871f1a4a09c446e85a105f60be4199427198d61e8c2ae8d5f04e2540a177c013007618c409780ad054a50fc04787670efa0bbc2a88183209e1ed41a7898129b247e20c1c987130a30b45248183158a2ac48f78b188307531432e84870c3657aa097d4670c624d3c009943f054a122c318803b011e1d9c3be8385025e0e6c3d8818326750e6e1f6830127c215441538987131a26144c78bff187e320c72d8c47225241548ab8fcd07361c64955900f0e5a1cbca2a439b821a0a9c58c8b11201e119c359871b1b9e0d1c1a68aa1069e0da410a89d11b1a2a221c2d43f054a18c401d808f0c6e18d41c2904f0f6a0d3c07b898129b10e16009943f0efa00ec1778551054a122c1538987130a263c5ff8c831cb644a482a91571f9a0e1430d92c30c92192c27a85130a8206cc5a74385807650fc009877d05de261c5ff8c47130a320c894855122ae263c72d8fcd054a122c1538b19156e2c4482584670e361c740328b61120e2d142a0910685df275c5278a1715ce520c5728aa915da0efc1aa8c4b0fa2261c4c2899118de1c8438f8c87190620ac760881f107e349442a88a505de21f42d082f705ea0cce2328b5a85df1e8c2ae8d5f06320c6c0fe80ef03c60b5a152c03b0c620a9c13c82a513de28bc58b8af9161e2b6c591861b2a321f4448d8ce5185a24cc17742a5802600ec31882a7054a2bcc4ed8a1b15ea2b44ac78afb0d7e1f443d88987131e30b472d82ef8fce192c1e081db227d0a9613c80130c6200ec2a882a50f620b4635986cb15a90a964c28c832a4e1c64a5c427980264f820c1c30504424d2a01dc0130c6250fc0c1803b096e2d44181812f27c20c2c13c8b1715f22c8c5648657288509e61139385178e0d3c22b87b502fb261c4c28c2d190644a4ad6412f8ece0fb40bd8bcf18c60af4722921a807750fc0c180130c6a18c40be803b025d09de3d88261985e))) (q (q (ReplayFast.packedGroup 6 0x181c57647d18ffa4fb23c6c4af00a51e165ad83bd1a491dde37087c48e3f115c72745f986e20bfc38f8b15163e182c3bb806b15b21bec5748dcb161a198c37085f88df70bfc1b881010ba602443e4824904ae0d1437d815a8eef2c7c30587d30e3e0bfc1b8812b0ab227d406d810101e62ba46328d8f0822243446b85e50bd2363c4868c8319b241548618517036e044c42c88f90e5a134a39ac6630e431b849ff471f8dee50fa380c14513e91bf63f88d2f0fd91bee84881a28da335342c146a7839e18da34cc05d11d2154482a85a11cd20034235406795d6019c31885808d232bb49708b068cd31acc6b78be719891916583863f8e462c0a31bc63f0026191231ac013083917fe31885ff0b0118c62a9855115e118b65818fad15ed17fe79a8607160d17e677982251cb917c616a83d722cd0c9e4c38985131e2ffc6418e5b1b3e3cdc3248433064d177e0fd91ff0ca619ea2dac0b903262d4a2d3c10306ee174c993815a8b270bac15e82c10739152e7398afc8a6f154c584451592262ffc4788931093a49d432844fb86de498c08344eb8b8e2cea270c3bf05be49c420344d7877e0c2c5f095ef00262b02254d1a72761114ea878aee854b0a9457542b3943a1e42138c01929a905f68128d4304e102b6a0a83f10951023e00c801712e500c61d78aa48027023c0188013020e02b40be8f53095102b60478013020e00c40568ed5100109e63708d90829f109c24040ada576023e04780ad04f2053c2b68013254e1dbc275414f84f2053c0be80310a2a4aa213cc14f162e053ca3242779176411a056c14f02fa00c45bc8b2304ee2c5c0568765295902b6018817d04ee02b20d4c6a1249105de0bc909a829f09e4018808f02ee4974786856d133213ec29b82b307aa004c04d817d1f7e152c416930d27a2048419c84d70a3a138425f804f029e17f43028453262a18b40d4879304a60cc45ca8c1e829f013ca62815d298e27243c982530662307c4c38c2d117624b40a7454ba4ba3c342b684fb0a6e026c29291d68a6f026c2b6847f0d22135c98644eb89ca13aa13cc17700620fac5bc88050eca203a0bbc08f0ada05f4018827902ee14561f984d089c3004c2ef87f68307047c91a4177811e00c40be856d04f2049c41684570b761384786818300261ccc056851508de426c0bb80408a2b145471c949b0bbe129429b8b1125d21bf455745378d662fa20c1c031011e05f42b68279030613862b681cd039227944164279802e33b2056c08f0ada05f4018801316aa366c676408f8026023c13c84e1015a3d4c04782790062004c27080ad02fa12a2270c279011e138495384fb0f4e48ba27dc4e50ede004c275cb4d08a64bda270c03102fa023c254801304f213448ee83f31d1e514400b8a710c36566cb4e44d1900e49fc40244ad97261ed2254d4150ed2198c1f98a6484f35504047427787d64a9c1228ed884df09ec38742618a9e2372047c08f28cd060e40388050ebe203a047c01309f6023c0c18af32b3656b20c1c18309f6023c13c817d04c209dc6b7850f0f621544a62801313c6288cb008a49158609bc6eb899d132e246c49889112bb2367c71c887d0d9610ec17d82f900222074474885d08d6044c2d3438187e64fbc00b8c6484ef307c6b78a711bae0fcc2528a8084c3060c27d801304c109be00985368307023c5888d6f006217840be8279011e2bec27d8acb04ee060c3b2880707aa143c3be8b19162219742a894c5130e263c5ff884511ba396c17d82f90702186430e85510cba261c46e82f905f6261443c8a3313e629ac35984eb04de22e438e820a84df261c422843b04de004448384e0870328cc4f98a6b1b3e5764137c43b0022205447f8b4509a209bc3a48b98830705f474783f30306375c6258a89094a2ada0c1c5e1006205f40098279011e2bec27d8acb04ee3a3c1f98805100e1e1c399855116222c641598987131a060c5ff894f05fe12942ed8381086638146cf86050bf617fc7b6834d06ce085455086c129150e0658c8b110cba164c3598bb1097509de58c8b110cba154451989f314d62c7c4cc8777165a1cd435c850f130e26344c28991108a253c415948b2a7a0e02047c4fb002605f401884a915f656b413b808f133a1d7c63788070f6a0fcc1a7835f265a12b454a44a984f213ec009817d006212a413b808f118605f43af8031100e0fcc99689392a4a004c496899d122231bc6c787b501b60d3c25689f5209d12b649c9525100e0fcc65e93770f4e2654985408f901e32d440293ef07e6023c25642778d5e09da29bcc2d125912a613c84fb006214dc009854b02fa00c43af880707e63a3c49c85f10f6a2644415898717fe261428783d516322b2c51989f314d61544a6283cf266e16d417982fb05f2181430c861d0bf22a8438e90391a4a20eca0b88530876160c076916705a60b543c98b450a6612a22fcc80707e62654a6945f186c20d541af8a89156e2a842ebd645195d16d65658a3313e629ac2a887b5266e261c4c2899105f22ffc4158fb71b3e48e421d94171b91152e58c8acb146627cc5358551298a1abc3d88987131a26145ff8c2d11e21b6c36e918d079e2a846c988dd10f21c6c220871d05f656142c1883b027a214c6b0804501d914de4078999196a31b228acae515da566c49644fb802605f40188b7907d6) (ReplayFast.packedGroup 6 0x29ba188cc2d17fe1f4c2a992890afe0a5c0c984fd1a4a207c42a8a4901da0c4490a88dc949302e491449ff8fa602dc8cd49c18f9e1cec35d929d0f3e39c22d7c50b0b2905161b580ce8217152403b82ea81ab01cc315403b875a00ea067c0cf0db2444c01f80d502162bb4570877914f6078c3258931185a310478985af1579042e36c803f222614a406780d5028a042c57e87790b922a2c22981e30c9624cc4988911185a15fc6208553159a1be64ee8b0882171b6401f91130a52033c06a814502162ffc4888931133a192c37c95ad0ef2136a37cc6d9007e444c29480cf01aa05143e78911133a1f9c1d3830106561be43bc8b3d0b5f1b6481d86630b5e39ea380d2ef0e151be65ff893112f64d340798af520e62922085c6d9007e444c29480cf01aa05143e7810b0df20c044ee941d0bfe110406d8ad1065641741d38e1f12f51be68798abe82171b6401f91130a52033c06a81450f9e1de42e4810b0b0e1be406d89a9185a1f9c1d3832b06020c0c71793d72075042e380830113ba110453c8ad303c64a1432580db1262042c1954701888229e4900918c8df31de43f883d505fe3bcc5128c06828b2c9c57d87790b922a244cc81e30c9624cc497891117da15fc6c185531596277458340d5819e1b64294803f0b3a035482e814515da2c9ca9789991b3e24345f68c8311ae360c8948acb08ae277481d9301160e1be458c414581aa41742ce80cf0a5200fc0a28aef08a626f44e08d9f13ba24349808b0911ae1794263957b28b9051688980d50f9e05144cb8bed0fe20f5417f8c431de61c020a2c6d9007e033c06a905d028a38bc81d845721e627fa34dc69b123527fe2ce8abb157a51fc5be41458db21f3c01f80cf0fce0e9c88980d506020cac06d80f3028a41cc52489ff1e25292681d875726061c2a4ffccd116bd035601f85292226033c06a859d0bb20bfc4ff864b03c62a2c53d90f314ee29249d7822526ee3a341f48b51a6664092524c2ff018e27d462180db07aa2d7a4ffc2ff019e1b64294803f126624c44888c2d188227fc5778acd0e32363c58d80db0cc61d5c96a8c2327fe083a4ffc92f17da0bfc3e787f107aa3bcc4f0c0c7188503562ce8a8915da078c17f864b126624446728d8f14a2036c0868c23065632bc4f040cf819e34f44dc80512226171436c87c50a520bfc9d793ff044a4ddc1ea866304ca0434a5387890d56115ca2e80af269d033e01f91131a7a26e42e282ff019e2a548698ad112f60d7402281e30d9e0352067c6d9007e14a469e89b9019e4c044ff8a490c96078c5448a7f0ab22d444ce89ab0fce0fec3f84b518c9633942d0845720762cf638c93be94930bfc499892f10ca33945f687f107aa310c08689f51f5a036c5aa49ff85fe2a8c67b8a8b15be0e861ae812983c6011432580d5926621945208d4d0281033e8898d3d0db2033c06a87610ec60e840948018874327fc1d089ff279503564ff8a4901aa4f2a524c5670b8a199476d841f08f651dc094863710d20c04a60412993fe171417f8b510b1627d2067c9ff222617144dc86d9019e2cf406a8f15247d03566e680d5012e4cb2067d1131a7a14a43ab87331372159c2e282ff13ea036c5bd8d770d3a39ea01fc36b05fe033c52489ff02523734434803e96f751745b4d5c5135626c4432882b2bbe1c645448aa11aea2b725a8d615293e310a01fc36b019e29244ff81291b9a1b6465885c51a7a14a417f930114ca2d3c5a88e5d1c6e00fa5a8c2ff06d646f4621803f021a27d406d8b5110c22fb464187ed0b521ccc22b8eda96a32d543058a8916a22a825aaca7f152e2d461ae8d70969f3e4c5934a6595f6182c578412986d6033c52489ff0db232c42e28d3d05fe04a4a8283490ec200fc23d8eda94930dac0678d3d1372014436c8cb10b8a14a417f8605275e4ffc112937718560f540e68663273204341fa93b72afa1aac22b8a4914bb1c647bd4a4995f64cbc5de85a8819f0dac29482ff0db232c430287df14ba2d3453293ff26ee29240679398969b1e9c9094a658fbe277417f836b1962580c0a283491886299411381c907e929963ef89dd05fe0dac30283491886089c77285fc94bb0dac3ef89dd0a520bfc36c8cb10c0a0e2c7b68a4914ca29742d986331a260d22532c60506d60bfc3ef89dd07163db42fe40c793ea031c6034a5d85fe0dac7b78ee51886545c00d8f6494934ddc2fe86010b66149c35349fd91de41124e4c7f1177a44a24e0c453159a511460c8c40937b42040098630932b18444d24631932a18c457049a5960e1c64580499ba50a160c4ccc44115b926563188efa92f7355453e4973813a0baa485c6e717f113ae9808b272ada1fb2251c5652056128c27548dfa3963e1c1cf48c98b8a15948d18b9e820b15942cb8105018e006c5cf95d50b7922fe2e9856b28e512d625a88271649220e3928b7a896b122c2298aef122222fc103820104122a8c4418aef14de28dc4fb90810aa640cc58484fb0b9a2a2c0748eab0c3a12d245fc91115de122c22988bf115e25045d08cf71546220c3d190810aa62c244ee84fb159a17345458d79076a2c9a45fc79f110715fc43fc61b164d21767418b08908b165c26287a70aca15ac3c390d51e7120b6457891115de340c1798acd057e473c584481188b6117c5a347f78c1a356a3efcf35160e)) (q (ReplayFast.packedGroup 6 0x15dc5378a3713ee4da41b78b2715be01443e48cf1077e078c1438b1308c21ad410f88cb119e24cc7ad840f21ae576439782ad1086227c16b48cb8d6a2852143cce71eed087e59386210c3e15dc373836f0f9233c49b48adf06a61df40f183bf06de29bc51b89f7043e46d4133826316260b4c10a8461081e232c662421f83c60efc115830b03f646bc4678f5f050e087a436c7c90f8e1b9440640f1827e050405a80f08eb71d6c3ae8016838700bc18e806d06420bdc1de91f280330bfc1b89005015621b400c41c1838607041a64439902a10e45b04e2d86020e8a70fc3011c3e198c2b887ac9c3f0c041b583290656597c70f83a29c471efc2dd4e1fa42e15943f945718ae215bc0494e158f4e486c19185950a16165a709c3e724ed1b2616f86c90475382604d95128a97041c2a58df98c0e2c2268ecb3526ed23ee32a843b0886009c6f085530fb232fc39d898b113a599c3f681f31352236c8cd85e50186145c40c88fb0e2a134a4cdc93312622444616899b1a3a4a226dac7e913ba37e41ba880d1e0a47943bb8db51bf72b643918adc9b6b4bfc3228b8d19562a146da8df29bf32ab455987d91bf224bc5f687ed0fe2428c1ea901e9bf33674553806b26b92e365868b8d15a937ce5bf8ad89be30f547ae4dd98e7627a247ed5d90c92059428888fc9b9f154c4564dcd92222dfa6e4caad115a29fa6d2c3ef07da005a6cdc63b002d36465598a751cce2a9a07cc0f901252e166ed8b8501253626391944b198913ae2758b109af33c8c46f4d7599ca244431885ff2b5535c65718075106d35b617f836b245a02640e68f24983715cc60d4d678ea20f843f7465f8cbe404a6adc471088e12ea347c68f16452e662de8b990b7135368f38f729a871eac783476d8ed61db400b4097812e1ec2612d3d70d5a0bbc52a45758aea15cc04943338d8a2c0a177c1d11cd502562ac8c248127024c04a409785de0cca04ac097012a005a2eec59b0b3215942ee4d2f8a021c2a229c453288934063ab87930a0237720b6c16d0c0133b63088aee99cf089436e8ccc99c31d8c3b0801699ab11d47c54ccd8cc646a2664cb231fd22c92663c6c9152d32e63648aa098f32c0c5598a85163e078c30587d318cb43846824c5582920142629d57f28761802627c369200931264bf913e98771b6c66a4c2599ce313260fc201001601b418c81931fa92dce1f883f316e6005a60ac8d7132d2f9e0269015024237640e28f8c94e3004c386870b25e601dc9774a19a65656f24bfc7ed05721fc24bec36f153525e61f98016924f0c2c1d4831923f658c2492c9a7152d1fd62208a788c831fd432087f090831cec60346418fb21cec581441d95022c346c48ad484a3171423b86df1c0e05f67cf886e811f2fb446b924e80df32ec5bf40198ef217340d180ab024209443c685be802f006400b897d0083350c03793bd0032005c020817d14e23024a8e406f92ce4aa4037968b06be19044c28bed011e1ccc420408f811e05f453880171a860064020891c811f005c6a18019204a10744b392a900de5a2c1af8641130a2fb4a31808e8c83259c3da92a882fb006400b90251a8605f49de841d0032005c0be93bd1c2a19023f5c4f50afd19064b392a900de5a2c1af86c102fa3a049de44378f420bd417b88191b4e211c3a8868482fb05f474742718fba25e20beced912ce4aa45f38987185a004c00c801714325a72037c271277a004c52c89672552006400b8e8f17ce261c616806f12fe184476c969c80df259c9548e8f04e24ef403793ab0026006400b8041204a309450c8dc11f2901be00c801712fa09c49de801314b2156411589672552006400b87d317ce261c0be806f11ba10dc32a8a70883b0f541ed8eb7124d09c64b392a917ce307c3eb808f002e00643ec8925182a1fac4c28bed12ce1fa4ae089911056263c72d87330082350c182891d14e2107439d827118ca0d3c1b68f9503c61034320864e983f26145f687e9204a350cae092b30fe1305642089ab18de259c95487e9204a305462a830526ee35bc5384c1592ce359c95448418fd240946a195c125661fd221bc019002e01046a18c090cae023a13bc6dd086d05863f0816103ae0f6408882771081301e7fc8fac97f315643ec8e7092cf259ca884bcd8db240ea4b3c0170032307c5fc93ab204a350c5d38bcd0c6e301c5f580131692202407b806f26c6023c52c8a7126ca259c32e855926892fe62e28bf8980f301c1b793bd182a3e540f190251a862e9c5e683530032005c74787cf0dfe249c182834d07aa1fc47f993cc983f30547ca90251a862e9c5e68019002e25fc60f93bd089a3a3a60fd0251a862e9c5e68c151f2a0d4c00c80170026202407b8a59124e36644be4c158032005c1b88c0700262d24404916f14b229c47ec902d12ce25fc9d586071b95301e00c801718ca0c1462a4bf98aca30ea5f3c7b506be0d540be4bc7978e1f1a5e7c375019d2f1e62787c897774c04a53932b0cc61d5c96a487f90fe2bba5dcc999228e2c1a085c79102161e3a5d8cc191a092e662db81cf1ee52e56073858097271f648e987ec971b154c2208ce10afd068e1bb82ff1c2e40140e181a296fb1b8417f8caf27864ffa5bdc723160d2d7e64383a905e60c6c06d951a96ab4d1c2ca4b3d8356199c2858421249a01e2524ca570026) (q (ReplayFast.packedGroup 6 0x34147988e829b130404a2d45af894604642e983710f921bc451c8af715b22c3458f85af0026207458186fb0fa63a0cad08ab28b5f50fc25181190ba60dc47fb8b21163e457451c8af70b5e3abc6c44a39824223222d7ca391dda03d42d74d8995b22c3423086b5158e0f6c8798d890c0a583c5814d898ab219546268def13560bc46728de10b56326c6c44ff78ad600762b4801c9cd3174c3e44c25a9fa4caa251c5d51b8a128a40ec0130c162c0a316d1f50641128e2518ab3163e0dc454e8119161a18b458180131d1e041a316c20706a20efc35b8a63145627ac3e9860b1a0a0dfc4ce89970f460bd417b88af234a235c39783210e5a17e62f485e5030e10545a944a38946175408c8cb10bf22bdc40e8ff68bf30c141b885d5189e0fac43644a3823218b4590801316060dc42518ab305fe17e457b89b5824248b2251ca9d158e18b4590837100262c0c58f87d502322c341a88da1040e15642a9801515ee2ba430284a30229207699a81068c5b2b1c37f8ab306ee1fa42ea886c857f15940908371060a2cec7f6878d0229046615f87210ba62894612881d121a320c5f68b211b062b1c1b88305136a014c7f6810d023218b48399220857f2894612881d17fe24c448688d719062fb45908af70256298c5158ae9290a41548908ad91b06499456382bf16061f64303919b12fe57648618e68903b289440e8ff915d22acc82e8ad915ee11042c68d9e9ff32acc5128af7165e3fde2fc8b02941b02140438752903b0c2c6128b21144a2bdc40e8ae90ba61c84ae78371060a26d40298fed021a04649cc8eaf0ad228342b38b02941b1f64603873314193fb61a3815902ae424407f81e4903b2074220912115b120765128af70aa215dc1858c25164204ac51589eb0afe160c071860716060afc56395cf0fb60bcc98783db1b0601ac4e489ab13522b6422c8ce5238222ec82a881d071206dc7f64c978c362ec49614c25944a2c7c612837103f20c141f58c970d261a5c1a388070d4e149c7314c9783f20c141f58227068e046408e9383204a4e649ee86a2984b004c5818b1f0fa6182c5638c251a0a2674457891105e60c2c5128af70ab2269c54e872115d2367c337953e984b289457b85f915652e7636f907b1696046e08d939886ff0dfc18c4a258ae20dc42e69015167611fc51281d1173a1ea464b4a25944a4f5a5cec5cd167611fc80a81d1192e2e741838c249dbf440c76f91e706864e9a7f9c1d122053fbe38687fb23793b4e080920a9d7f004ca2e4e8f8b9e21b26e9c67d020e004c74785cf0b8a374ca0d4e8f86de50fc37387c89ba73b4c35a945d1507004c7de8ed329ce50fc3738e39050e1d143a787511ba64af475f808d1505374e0098fbd1da611843a8874f0e8a539c71c8287165e1cbc7f78689042a3a3c6e98a2c9fdf3dec4a78de1135a3b047f74ebf88c208ac7bd8ebf1e821cbc7f789ab19ca1cb42d481111a453fbe4f38a5f144e3dec3f8968519ca1cb42d481bb1a453afe7bd899d132e33946f08bed0b521a243f8810d12fa085475f4feb8b8a25647ea81049fb72c2c56b929d15e93f562e2890a9fa720348104fbd9f0e3e561438f8d8e4238c67c185cf00a227c2659cce10d5527c63708f948e43174c1bc9262850f041c7c68379136a3e341bc81070dc2004c15f872113e20a1c65e83f50f523bca4f8c6e1013a088c97586ab0cca38c424047219f1a041c00982bf287e1d8c670828786f21b8400982250e4204741438d1d1dca27c25a5cb4b19653e4e370836f1e0a01447c94f9586de3e4e8da8cfb053e3d7a7c6cf8d1f26004c15f8f7b2aca24b4b0f89969f27004c15f92f09f1b041c7c3cbcf287d3e0e1b792629f0308943554f7f88fa3b6a7bdcefb0026529a6d8d1831b613db638a8b009ecb0fbc00b4efb9efa3bec58c4f559e6a394e7298d049ea748046824f259e4a2a22390c7ab0f4e1c82792caed1e4a2b727a8cf432a6e29d27a1c35306ba2a32792cab700522a82791c63924613c66499899d1dee3c3651095ea9c3b16042bf80e90fe900c63ef8aad1552364455b80311c3a4a22783ca891a222bb277dc7dd160d3bde58f8a891cce2b72771c76f0ee2005a6fccdf915dd32ee65d8e668e272a0457f8ff7155d13362669354858f198c16390e9029e1c4a758c66300563ac40e88d1f0c6d3b6609c8a8e9d9f11848ec8d089d9b08a41a24ecb8222369a5ccce3917322372763ca91152a342454c4ec5957a2a4c5728da115513ade1ed8ac09d6b2a3c3678aba81b303640494e9b900607444004123802e18dc3b38b9a807b048c01e4b99a6ca2b143f08b008a6f14dc5774b8186ea0caa166c2cd17012d2e2e486df08ee2d2c2978b98924f233c457892695371c6454d4c9fa326327c667478580da00bc3c283208feb1fd453d4e8fa37a3d0c5d34e819d4e3a6c763801696d7004c55c40fd81fa2daa738c1d10c6d39ae9458d8286070c0c0494e51a2fe0d32727d4030c6d391636a92829c87201440192f51c8314bc31b4e37821a02ba718c6e11c8527f64fe893299af0c94184c30901252d7e29581cf002d0986179834f04c22d7a092c2250dba3bcc9bb81cd1cba4edc9cc86ab024a0464718938900a2335c7af82629c63089436e86ab2666005c173821318552856673945c850f0db49ec421f8dce0d4c3be812b0456) (ReplayFast.packedGroup 6 0x1b7c2b68b4a9d670c1c39a41098b9a042274bc17f0f593a1eac088c8993734ec4d58ce51bc216a464d8c709b730d4c9e6877f07ba2d8a26dc60b16a5006600c84db20ae52ca26dc01909b652cc4048fd90032004c56094b31596182c26d936315762a3c5618a7706ba078c0228b53157e15942e2864b1266219409f8141021a036c464859696a736e474148cb8d6e32043968435190e1cbc90691b116a5052e6728de10b4216a466280c11d95006600c8abf2966444c5658ac3159a136c32a89cf148e283c0a585d30b9e29dc55d80510d6a118494e8ead0ea224146728de10b4216a485b8cc50182043408882151b4e2e9c5478aa50dce0dbc46549058e5e18ee4d5916d2192210a0a5c90500322afc5668ac309b6444c56586b70e5e052c56085590c760dac17f8e8f157637fe6748e8720f5052e11594b31586136c566801922262b2c2b38dff06d60bfc658814b1ede3b947664dff8e5e1adc11589cf148e283c55290992bce0d443968143115e46946ff8320828726744d58f4119a643244bf8b6280332b0c26d81431582171400c8905951e0e861b78bc680332b2c30586b70e5e18ec1b582ff00323a3c53b83a1157518ee1158acb0c16444c5238a0f154a4264af395eb06a20dfc4ce89970e5a1e8c17b82f5115e469446b85f90641050e565949909b61714a5981430cce139cb08932b0e163e943ad94ed024e2e7a0a1c4db0aca1714a5995832b022e7c317863329da120c3ad968d02861b948158ec9093e03e475944db957a041c56085530c762b347d3890514ee181c0f188ad0c962a94499892f12222fb426d9024920b24142e683711596422c70689590211241631d8acd1586041c55e8fa71582273c5078abf22962aec2ea83711b8a1f247068a8f0d5e2b1c812873b05be26ac4d689af1bc225c472d961b0f0641048078e968c77041c5608abd15961844889863b120a453c404908aa29f1f1c3e285d50dca29dc9009050920b0dac565810715822af430891131e1a2414a594d859266192a31dc63b296532ee2208553197615fa31dc10715822af456586112226202455d84410aa615fc38c890d158a320c46b8beb0eb2200c2f28d85098e541c31d514b9b9618445654b5d96ba2b2a7cacb2f020d2f9655d899d18de4ab45648f9517ca2b027cacce71f292f964ce8c6f255a2b244d08e5b1222182c5bf8abd0e422f928a2c663293144b610090ab237d444e565826d00262882887c225060e0d32882c5c90dbe32c25aec9cf0aa6181c2c087d30fce064c2bf84fd148e0a5c69288f718d6179420a871913fd136e2a986070afe136c2208aba89b7154c565848b0c161f4c3be89cf148e051456184db121a2ffc48888d71262267476085e50c921f9c2798511052e2d7226dcacb0aa6182c2bf92850aee122c3e9877d139e291c7db843b120a1c647f3872f1a4a31ac47b89ff11b624c44d484db262645bc6538acc93ff154c3e985e90bca27fc0b2808709a5241655e86110aa61df44ce89971342244446b8e5b250a15fc22084430bd2179405b8187208219240b285110a822414439463b8c7218ec97c51038c4a039c60950f98c4637f627e8dfca1ab4fdc869c72d10262d8a864c3df0fe1431e3a1965ca17306d4325431197fe0c449424be786da172c5f350b385ee038c18e50ab8f361e7c3d1857aa12f210c44150958cca53a2844c1cf277105a601e816901b1420607d87aca0f7195476750738a7e2c7a838d6672b9117e601185f881971f540654109944a0422836c7e92c7d38463eb8e108bff15dc2ff4c51a8da3142832c17f2809337639191d08b6b008c2da475d8eba337250cc5671431025e3d7809689c30d442704b5983962d62803c3032a2d15be2b7900698a71eac6294d678fb6359a5ddcbbb04d908463b48210a0c305d49734e138ae243226eec3051c25313e17f8c4e8ad71da46ee4307a7ce05fa07dc569060d024e07d809282df05bc049416982d2024a0bac175012503d607a809281e703cc049417b82f6024a06bc0d7012503360668092860f15ac04940c98192024a0bfc3070125034e0698092816702cc049401b803605fa827caa1271e2b7278ec35d1e3916fe23985cb0b7d412e2b885bca083181caec502f813a026431b878aa053007463c4d479a8e29fa5fccb1f164e2c445838add17f22bea812c7ed1b0653ea542c01d1509404e8178a78a00f3e842dc4ffd83c62a22516ca2d1ed2024a7fcd42f15c92fc65938b1f2ada2fc45964ff7a20a024a688c61b1a213e3e3b5886e84db09b47b58aca96db15445b687b49cef154462c4dfd8aa239dc3da4def802e1dac5344da9a1d636a2251c7a92459063e06d921c8233063c0cb864a803b046400e81071606128c56c8b0d1bde246c6fe8e8315ed37f66fe912c9bdf2ffc08c801d020e2c0c5748b1f0c22154c0958a63145627ac6f74dfd8d5e046400e810716062ba458f86110b5e154c2518ad9161a37cc32a8441122224dc4ce81fb251234141d38d5d15650426090837100a63e3c0d181089bdf0c442c048bf9bfa31322d7cb1f0fa64bf40098b02803b174c2d788bf1bde2acc080801d0b2d37be2d78fd906e2174c25181191bde2bdc2b28121202a2cec518852b09063cc43e891e300a6385a6f7cdef1e6320347ec4def89462b6408c8b0d00262c0c58f87d3103a))))) (q (q (q (ReplayFast.packedGroup 6 0x393c84d4bb18ab2182cad085a08b133dec78985510c362ec4688426183ce4d241098ae71eea098422b847508e259141dd858928ce05148578f7b021a4d243538ecd0b4e35344d285590c1656842d14d4d93ba159c84d4589821a3bbc3da426183ce084c5738f750db6098401e86651db61aa4399875f067604349a4945d288e3dd448c8c070f6a2694a338e8f1c4909867ba86db042633847c586ab1db61ea484a822706760d0cb2295cd13ea01040278f99215e1514a6284bf09861e4c1758077233e26e42c4946720f2297461b41e79eea1b6c0f381271a99079e23b857120fe525c5e185bd1e2617240f3946684273dd4109875f288e5174399809f06de519c1a78e990f69084e7ba8213013e0d9c857836f28ce0d3c18382250db606643298665007a1ed41a6898716e60fa4a2382612935084e04f836f044a4ccc36d801719c20b9c3c8938b101618dc9af409f844a4ccc18386db1de64ddc0e6801719c20b046158213013d3e3e319862f002d3b367668f8f134a2a6c17983b506fa5314573860b040e0dfa7c7cecd0616004c09c4ecd9d9a3e4ca2e4ecd802626941da82f306fa3b347d293489d9b3b347c78353292d3e9600989a517c226747ba94c50ab222743298e390ebe06627c9d0f30c363c4c30589a51f7a3dd4373837d298a0dbc734949721fa55c27c7cf750dce3b34a4b8d991e263cc62e293669d9b25647ba4eb595ce4cec6194eb1901204e2738c14502722d2636c8809190a1d7c19a8c390f1e0fcc2908b489c6718441884e258026041c0a289dd050e365e09c85a69a9b33847bf958093cf11f4ac0411b8ae216f42dc811f0236353222ec47d02fd04ce83188271265021e3e787b5130a263c6378bed1cb63b04804808720c6365a043c7b509fe263c72d8fcd0f9e26145f687ed1906263447886211b2e021c3a58c59191a11744f3855d0b521cbc365883b21c6216c09981129b2f1f3c3da898517da362e4bf8d3da1922c2e38c872f1a452b9e698834f287e2b9c1e78aa106be0d44a338ab7019e3834588805315ba33bc0f28aed020e2bd4404945d0346539ca344af595da311457d87df1b952b9e54d8d31069e50fc38c835f06a2519c85780cf1c1a2c2c9b6805315ae34f41ea8af515ce079608085d303c92bd638c8b0b287e15dc08389a50c22362c404945d034622fc57a4d8b988a372c57a4d3d961638e417f91bd189e085457a84610d12252c6408bff1a7a07ec10782a3174247845734d3d85fe0cb46c480db020e2b9c31890769a6334c454d835d292d34c6550835d1511336e36d80d097df2fbc6264c2fab9a071c00d49498c92192c27c894897cb26145f6898d129e204c4c8882b21a920be72e8344893b1b8c31a404788821b2c3cf88b9040e08241009033105e349427f84f90b0e1274074804696d31ec46178ee0966b1d3c5ef4ac5877e4a224bac4571e6d169e00c94b28b3f03a47aa44d796fa3e4a250d5f11d610bf636f8a250b9211dc893804f1f1d01a62938e708033128453b806900321b6488f406980d2175426b40699576135c2e68abf15960bf455e8441258624444ce9113159601a400c81452bd5135e53b84a1a2262b2c17e8abd00d200640a294f515490bf62cf8acb05fa2a94034801909ae4da45658be521150bf659a84a11582167c84c85a7009e29dc5528353003222d456582fd158a579c563899d06421b6406d89750b9e3f4442284472936273e3318ff692eb273c5238a0f16d112862cf90990b4e2a3c5528a7706a600644e78a47141e25d410a8b35112622d441586c91596444c56295e7241a26744cb83190f4612847e88b6995763ad48d744a191ae2b1c2d38a770b3e2a941a98069003219f44e78a47141e20242508acd05aa0b6c7ad83df0bca133467f4b3593462b162cf8aa500d2135c565497580322b2c17e8ac70db225d250cc433093925d666694988b4f00641b88d3d296507960ab85a71c4a04740f2496d86d60bfc1a28ba7039a4b722cfc01906d6033ca59442185fe1eb418bc665012501a60348ac71596182c5608019007e1b647668abd0c0a0c5c2e28ec92056289488694ed044e333471943179d9a2af40348ac700322b2c3058ac100262b3401f8605062e2b2c8a28018862f159c36c87ad062e05fc4b680730b3e108421392510b222cd435180db01fe173c3998b6892db159cafb842124a216442e984228b3f159c8768a190bf6107c6a640698b3e2b344b684ff00d125b63108aca8b3f004c560860b15950c5e7fb8ddb09ce479c876863680d33b3455e806915761fa43be85cf0032056e36f8e1a80d31df47668abd00d21fa4798406982b63b3455e859f0a7e122c3be801914ee01440f180690dc2193c497836f17da420c6cb80b1158901a629f89cf148e283c54780691276441c765406986ba011416f81e310d6224c415814119b6264c3bf83170fca01a20adcecd157a167c29f877d139e291c507896f12ea250444688af19ca396c88382d902b634c453b415b89163b3455e80190e42174c547805326c20dc45128abf0c9e0754712815b02b22a9484c80db021a0d44121925f091e16a22cfc48b0efa1d046c593612c5625b44ba8e5b0032167c86b8abf03c6289453b4d8b8a7e1fa43be80190dc21c847e98a77157e078c2cf8d8a9d9b15dcae54ecb8d8e554c3a190969697) (ReplayFast.packedGroup 6 0x42ba000c1332692079ca2e80c104262b9c000808728cd098629585250bf5000610981e71eea05140008139003100060008f750db20984060848b0266084c2c486651db610a475745898db212043558e71044e169c2c4804080033dd40a290af0db21ebc10981e7288e5174099934904c2030428785d70d463b6c05986530f5239c42d38695134a15643058bb1244e00e422c899d132e2684672889d17da396c7d690cd05ea25fc2b18001168d1a5604e8f75028a42bc0f3945d288e27740bd90791f3218141ea90ad244d175e7ba8145215e1b6410981332692079ca23845708f614ac29281391762169c4d28b4d02f6180a109c1e702664d2413080c109163dd436e819913ca1ea43328eeb0902084c0a2836f0249079e099934904c203047ba80131df626942eb83d507e60fc41f580170a1e2d24a33869513ca079c22b87b5130a320c79b46958ab22a6c5738dab0ec6261c4c28991185a320c41585a51c5e06cc3f284088baf3dd45a48013134a3bec09993490182519c3058dc1186e525c85782ff06d24ebc1a38a9b15ce043434a8daa82670984099847d02fe175c34f945d100e4f3c70c469f826611f42eb89e70d3e0f6c830949a93cf175c099847d02fe279a34fc5d7026611f40bf869f13cf35244f3834c8d3f04cc23e817f0bae049c1a6869f0f9e3dd45eb8a25028a525c85783bf1d9a3d6c2d392cf119a26946168cea97af04cc23e817f0bae049c1a6822515360d1c1a787cf0182316ca334763932220ac4c38c2d1c5e49543f284ff17ad175e099847f07aa317402083f328ba511c639813308fe317402083f307d20984060848b1eea1d8c112810b0bae202a3b1c13308fe317402083f328ba511c1f4812707aa11f40bf876298bb04cc1ea847d02fe09847ba822707e20b04a2e944718ba31cc35289e70f221e9c1a48e23101531ce7ba86dd18e61b64a334c7395ce2a6c0608c5b98b636aa62ec13307e25174a2383e7044e0f5423e817f0b6e1d8e1a4834f1eea3174a3385d7828a006476690ae826709847ba857113ca2b9c09983d505de0cdc2e085d70ec61aac35786d928ce1ecc4c28bed18e60fc41f3945d1b064512639c0411f1e18e477d94a28ec7175c7ba82610ae204cc19b85bd0b820bbc113869314aa501c290945d0f1e202c51281450b8a525c857844d1e25175e7ba82610ae204cc19b85c105de0f544f28ae71536030476f86ad21d21b64689940728ce26942eb945c866f56041a186650d5904ce7ba826113ca15c40999467028a1b648578f7f0d461aac766817f2b023f848a282270b7a22dc3df879082673dd413089e515ce2a6c2b880c102661b5c3d9945d130e263c0098c2d18f626943b1860b0b820cdc71783051c31279636e8f80826703043e782610ae22a6c5738dab130a263c6378bed18f6396c3b185c1066e3e3c760897f20121fc44d283df0c1604cc5854763821a048480e94968baf2fbc6d543938f52480a19bc2272c5243a2130cf7504c20514857875f28ba1d8c67087331d9a2d9c2d389a9060a0fa461683930c1626940bc8f9884c33dd43af945d0e660304a3386cb1bbe1ec2109d46703ce3dd43b0809d28ba1ed44c28bed04260664351847b18e605fc19b4213a8ce079c3da8991105626146418bed05a602743d4866504260cdc63942138cca1ea43d38f750ec20894355852b04260434ae68fad13ca2692109c225195e0d3485783d524d5079e7ba876115ce0d841aa8199292e42bc33285d681833dd49c986db0426030404e876119b615143c981e704c10cde17582a1053222dc1d183d502f631344d24261a8ce2b9c3da8987185a0984a2e8013134a0bac305829905420a2c71742618fd2202a0f3cf7501821d849c9854508ea336c10986db028a202489090af28ba525c027844d0986173c78940c1a72609841098f750db6030433284711db63dcc399875f28ba079c0a2813916ce169c4d489af060a0fa46168e5b068e0dc4a4b906d03c63c4c32785cf0a66356a0f3cf7508e21b6c76d875f28ba519c399821315ce2552060cf7527261b6c06081e719c24f4c00b41e783ce525c19b90af0b123894a338d4d1a1938967ba8ecd003116261f49060866f3dd436d821315ce0514a3385890f6a26145f6833720c235364c38c2d1c5e1f94639945d00262f844d24c73930a2fb46c1949a97af101c16a8b0a866f0f541f483f3066e5314a2e8e890d5516267ba814528ce05fc130821315ce0d1c1ea81d107e60724a2e8bd7134a15d484d41e782fe084c0f380f32a55079e7ba826103ce05fc8578589068e0d341b8822728ce0104a628c4b130e30dc616860b125a269407a80fb2b0e03622c4c2131eea1b6c11e83f3293908f66708a550d55079e0bf81e7210e0d1a0f3c6db02fe079c1a6822720c201020f3c33707d232ca060c17f2726115c2c4826103ce4d241098ae71536448409594670f6a261c4c28c6f190e2fb46418f37134a004ca2e94470fe22db476085a90b420f5401a80c1047a06ec089855b068e21641b48851102a42bc0778c728b13115c9c981e72692084c5738a9b292e1624a3387b5130a263c6378c8318f6396c79b90d1134a004ca238b6d1d8216a42d08fcd006a03043cf855b0e5e1cb4366813d00ca583445c458983ce4d247ba8f7b028a42bc76685a70b122ec44d2856702f6)) (q (ReplayFast.packedGroup 6 0x22bc5f6882b19a648348648db880030104a338f7502524e4c0c18f1326924da437285cf196242bc1df812b009e2a6c0f18f7b0002130c92b84570a5a2ec43c989a505a6159c4c982611fc6234a0c1c04128ce00042bb8107134a154c3088f7b1c72167c0f190af0c9624c41b58b908083223c020414b8ab2051a020c2191186000471c858900824cec188898d129e599c4c3814b28ba004c4d28bc1292e38cc0c18f1291871cb403d807d00fe2c2a236d3b5081d060e00080410622261c616814b28ba004c4d28efb02524e4c71c8bc10e5a182c08c8d051d6a38bc9a49347215e0e9c180818328223f5c192850b033e18aa0c1c69f2bf2060c00b40418296517400989a50c163bec09493931eea30dc857888f292e230c02088c30296517400989a50c163bec61b90af111e525c1b98129272601347ba86e913020bfc1f583811c5e15144ce84c319ca115c2398f37269101061b9804d0dd2260417f84a500820d1c2a2964508da130a461c14b28ba004c4d2860b111e525c0949393009a3dd437485890ba2172c7899349064e35ba447c14b28ba004c4d2860b1b811bb61b98ed284331624359814b28ba004c77d83c3134a185c618414b8b121f3c0a5898517da598c4c38c2d0e5a334c86482188ac70f0c3108c3286232b9c22a414b8296397c789414b82524e4c00087b126761ed41a7836106aa525c85785d1083601340809327241504a60a5944728ba04a4a3386cb0f6226145f690c90b1204a4a33814b288e51744c28bed2cc600043658e39131a253c59a8987185a1cb410cd6711615052e00989a51df6052c24580010252519c36585891c722f04396860b24821ec461b82f1130e26344c78119215e253c72d93492cce158c10c949706223c4ca088fd712420b362858eec843304a4a3386cb0d05052e09494670d960b3410c814b28ba004c4d285531e26171ca4b86838c16352a15bc689056e1a0a0a5c0011c72162409494670d961ec44c6894f130a2fb44c38c2d0f361cb459a966302961f9c1e18d3c829704a4a3386cb059a08643d88987185a1e6c3f2862118a21c6439785c70296525a166c79b000204a4a3386cb0b1238e45e093490f6211842ac898d18de2694478894f00265984b33888f0d12517415b8b351209086637688c30dda153c3cd8219059a242c4ca945c921704a4a3380010d9655cc3d942cd8916000409494670d96153c10c87b3130a2fb44c6894f0dda18143cd85891c723dd4182899528ba2cd452e89a50c6a44eca76890b10160b341f3949702420d3252ec79b0e5a185c6c5499580262972485c12928ce1f9400086cb0f66264441595dd1c7216244c6894f2cce263c63d898517da2f047ba877d166a1fb43a287f10e5e0f7c0a58be503ba065467946ed8a9e1e6c09494670d961bb44d285531e26086461983a7075e0efca4c90af060a232ca4b812928ce1b2c6a548cb86d2478210cc12928ce122c000836106aa525c857901504323f5a376c12928ce1b2c4658c3306c20d54a4b86ed215d232e009945d052e0f0c1df90af0dda525c38c814b8b12000409494670d9638e41b087b9131a253c59a9667130a2fb45e08a5f2192434a094c14b2692122c000890b119615c409490150433468459d4129a92e242c09490af043226947bd860b1ea5242e10c89a502964d247bd848b0b8a173478994971e6a154c0f1859f215e0bfc1b5899b0c95232e0a5934909163dd42b888cb12b240541b8812100a605640ab81c5225d232e09490af043226940a593491ef6122c0009497020a3c4c07486111ca504a610c89a502964d2424580011eea0bfc1b5890b15362b9c0298cef0346182c09494968433052c9a4848b00023dd400981070ada171410c8feb2056165c54d8ae70c0a036c46586ed292e078c022814110ca3612465c0011eea3fac2e28139020a0afc2d3463b8b8a0dc41b581048433052c9a4848b0002041c2e281bf1192004c2b683a1196204e42d38eaf084a56020a5c58908c23dec24580011c720864857836b029626942ac8f370c16136c48d81e31722525c78981e50df6014a0a5c219215e0dac17f858908c23dec0008e391782004c0838b2f28ba525c64d8a2714be1cbc35a929d1d5a1d446e9863b153623bc0a580451ac108662c486b504321624230859d1ef6122c0008e390e322654a2e8fdb1506232a4cac58908c23dec00988cb9762269210cc5890916000454d8ae719de2d0401b82170432525c02283bf0b1211847bd80011c722f043968f750e321cbc1038a5f235e232c44588ed1296090c24d888f05a614cc39987951012050ca2e4219953616245a08219006e00042458cef15ce0efc2ce8f7b1c722f047ba8719040e297c4ca8fd9101251747568905169b22bc67283190f4634224cac001091633bc54d8e391e26041c31889951da12d06000848b19de2b9c54d858908c238e43448953112642f4185894d12a222a44a58c87185a0efc5e0872d1d9e42dc3d185590aba0c6418d89a5218a0654009922728b9279e237844712c9046630581188ec7154c5c84119930e26144c78c2d1906396c3f3829702311a7e31c8d9a8233236c2ac85a50232192c2b188dd0bd206cc05f8d2507064fe234ac6350f1d175e30b8f3e8b130004a5744298ab22d020f3c17b01b104ce2e98c9481830b8420640879e82) (q (ReplayFast.packedGroup 6 0x11453789f7146e33dc1038b27055a251444888b3086a08fc906872d0e5e20ec1df91b125222062156cadf14722bf455186f9151633dca5288c1164e0ab41858045177e22a424d853315be28e457e88c111da198c36c875716161c32476cadf14722bf45898e831a1251c42d48b090a9e3abc18287f5021a199c2c581e69183115c2308bcd16250ab6551820719ee1be45458adf147229bc4fb8a37118252940f183bf235e233c499899d0e5a1cbc4c98f5b21ae3d046828d2505a60ab43028b4f1086159c0d7864f0b221d6c29981bf0f2523061038357008a2bf45378a370f321e743ea93010ace4064431888b119a23b4121823f21c60aac1df8ddf1eb60444460454b8a962bba58dcd991ed52176589810710b9152e2a58b128df304ac58d94a515de28e456f8b2710fe2e2c0a28ab9077e38544ce95f525121be270acab9096b12d456f4b8b964e2bbc57e8a6f13ee28dc589810716123a0c719891a96370dc402985d317ca2c9c0009471060a3da4b228fec9473014c58d85cd17162bbc2b28a251472385c80a8a3123c52e2e58d857702112c6e58d8a8b15462e2c43f8019803236ca5c5ca8b15be2e2c5904019964e2bbc5ff8c2d243e310455c801913ba2c249448c492509381606d8a3c96372a8c56f8a8b008a17142b28b1b0b7a04340f18ddf10ca24cc3258605169e40ac593915d1eee1fd4b084bbb999e2c8258dcaa315be2a2c0228457163610cc5dd8b1311921b0c0868df3893223d44358ddf83c60d7409f4bbb9636107c21984570aca2a8c56f8a8b008a2eec0a28f51157233dc22782070932142c4768ec91902321c06d925e977705fc6ef4b1b8aca2c6c23e817f1776377e5ba903e977715942e2859701b640ac3028aa315be2a2c0228145164e2eec7a88ab903c605049c88d04963715942e28105164e1c643f98b1a99e733cc3f34ddb81ea1652066c36b05fe03326e9c3011c2a36fe049832e90d30c144344db999622ae26cdc39d07d20f9c00b4d9993ba4c0269cd1291a7217925a3c111021e2d1a6c5cb7306de0c1c7794d85a2422a2457687df0d2236dc499893b156e24444158d8f01b628f41d39001154235c65b993ae8d371a6c8944d599f06060c1128d5b0bb21ea40a48d948dab0d7402286d503c614fc63d8bbf1cb605048228e6701b635626add1b5030608941b78cfb0f520d1414f92a29a9b024c19542cd8aca171476482cd0b2d35262e78cb09a7b3dfcaa84d1f9a3e3dd458f4bbda1922ef40a34d1f8e6e1c8c58c4d1386e239a267ed18b1f59328e2b284208da332045ff86d10cf5314e3038df298471c549a04be586ee07925e0cbc106d62aca210c4212c0527f64fe83050fea34dc995817b163e09ec1d18be5079245624fec01316422a1456389fd0c0a39aa4fec567003a27f47b486671bb6139cafb8d1f21da314ca18863693fb159c4e780131642308c4fe93690fe6573a611c17f0ace004c590801d20561664abf809329d21394ae78dbf0c6e0dbc8db49fd8ace273c009915d089e55a474380771ee23dbcb0947f5860a34dc3fa49b5aada2c423fac5671d5e2e140bd8ddd0c0241e400b915b1d751c5e18289b4892318fc01f85c50b9a172467e89fd0fea17142e485cd007e33f44fe93010e462c8454e8ae9008a1c5c488888d250a265406d836b147a308c1d381fb2512265c4d08bed1cb61fc4325864907aa04dc2488ca323791c5e499899d13561f9c14b871699fb4c045678a791aaa24cc4988911185a473c94287e7154e312606d8cf293fb312453d807515d22a4c6b886d513f9312698085530afe24344898bff12222fb44788931133a404c3f382970e2e2a8c8788b208e2f07646ce8a2b13d6312201fc5c5007e163438b85c50b9a33f479a89dd0b4e041c5228138807f17142e68cfd1e6a041c01f8a5c99fb3cd426b8106948b198c5224cf3874e28f2677c7570e1933ae21d867a98e73e443598ce716252e1e5c383250bfa1804632c527002d2e1e0bc8b8698bb1eac2c84c5b8dc633ea5f2c9dd0ace3abc4ee85af150a00743d48c5d17ca316a62eca8503c616bc62e860518c93176185801d216a27742b38599084a05ea62dc7a913ba159c62d8cfd20f2180476485990d4e18dcaa48e0498b70efc302932b1a0a472c4d183d51d092f961df830b216a237c1ea83e907ce3d6c00b88cd20f230b492d4bd7a16a237a5e0c30b003a2c0c305836f2aad1e1e077800b2ab10cee5e1847709860cec3c386aa96831b8c65e486990d22772597c7d90e824032585cf5723661e4a51ec2ff14792a6e7ee8fac9507200440183ed0d3d297609c89dd0b4d26565818a85239e2aca485c19b185d230e39f95ae911f035c6bd459f859e54ea188ce9b23f2005a066c7ad13ea350c0669397244909865578aff15ca36645404219ab9e1fa4ac441838dc232f2094c663010f03ec75740418eca3d9440240019eea04a49c9804128ce00047d79496800304ac0c18f1303c6000409493930082519c2e78f750dca4d8ca2e80870c9618143058ec9205626942e78cb128f1021e2c4812927263dd402094670dca3dec3968931125e30b45f6897f2192334c5858cb1010d000602094671eea060c78981e302524e4c9b1945d0b12173c3728f7b17821cb49b48cb115362b9c85780010a6632a43278a2714be24cc497893b040e) (ReplayFast.packedGroup 6 0x2160b380bb004a3a6445d8c2d0faa0ed4179837d17c21f9c14a84ff103e19c443988dd018a021400581ed29fd062e219859a82cf15340b3825b164a321c61687d5076a0c2c3f395c30765031661687d5076a1f9c05d88bb0ffe52340f680c482cf30b43ea83b50fce02ec45d82f307b61ffca4681ed031619c446e80c58bc6021605d8c2d052a1f541da87e709fe3a64012883f1136207c43988bb05e61c6415880c502ce02140dc82888177321c17983b5063e30b43ea87e7032a008c4a181f70af202ec2be835301dd15f661687d5076a1f9c27f8e9910aa1cbc40f41f7990e0bcc1da831f185a1f543f3819509fe008c4a1825b1d3223740fb835b01ba28bc90841f785e6000437b8c87076a0c7c61687d5076a1f9c0ca84ff00463a6445d82f30e5e46fc40f883f10e6215444d87870562184461687d51dc20ed43f388bb05e615e407188dd02ce06e43ff948d124a07da144c2890ffd1536009825b1d3222ec6438c2d0faa0ed4179854d160a277c2be8f410fce1cbc38c84ff0c362d8441f883b1142226c42983551a560c6c33b87870f6631a49fa454d985a44e212dcd03185a000412d88bb0a9a1f541da87e70c0a39243918ba49c9320249b18beb0eb2200c1ea81d10ffe09a43878f3d0a4e40ac0914d0384b6032c61683b5169d153612d8c2d0a99096e065801304b6454c0098a150559096e06580131c2a321c1da82f3020e159c724859104b6340a724c0cb22a6174c545821f05592fee8f38ff2974b44e45814925810a059a2a6c7df1c91032e45d8c2d0faa0bcc1ed92270ffe5234134854d0002394c5d280cb15ca041c32a8e8515c5032e64389a70fd20c2c1be8ed907b622ec6168001124a0bcc2b380cb291a0574913860520f217843ff82690a9a2e940c584ff037a3a646438c810faa0ed4185837d0dce3a6c6c189b11056340c2e785d30c6e43eca4481af0d6a19545fd88dd1a4a03149b84d038f9216541a78f26924b30b491388bb07b61ffc134854d00022e94a468d03190e1f54179830b06fa2494744946a9a0715346818e9b8dce3cc2681c54d0dce0bcc616922711760f6c3ff826900022e94a46818b09fe06f474c8c810faa0c2c1be8a651b0626ac4d88ce51bc220ac6899369291243ec23086b51d06195415b85a91d5a2fec50f8a7f02222d8a5d2c66319dd15361798c87076a15343918ae91a062a122a6cc2d244e13fc45d83db291a062c17981bd1d320ed43ea8c870ffe3a6c011883b10a6349405b80db0c0a15dc76480ef06a62e940f686710e4628ac2a68af69d370c6c1a9872315093a666168e992272292274cc0a7014a1f541da83db2246102a744c6551d0b178c46e4e718e46298a735c98f1ccf396c7e64e53985a47ba68fcd1f1a09393e30b8c329c5f15c483f4e2585fe02ac94f900496e31ec44c38bff16e239e4b1091f29c2b004c156836f1c2a1b9c50a81072656344c9b48a8b00a2087c6908ab89c47083417f832d1ed2024a70ac013294936ce1b683ba9b330ebc6194d7782f60e8a69cc071002d18d636e8634897b172c25e84c508ee18d268fc6050b3533de32d82f910f933ce2ca8597167a113a5fec83b103210542f24b4fa6022d3c3f38b2682db15d40d581a702da139c06c4b15ac0e578c1a34b0b81ea165a2c2c2a3034e01e2102c80d040a17246494205962a1f7c4068a4d055a22cc7e386af0dbe35ac780943f0b0a2c2c0f186f701b643846798204962b041c36f88b28b0b3c041568107149a00745818b1f0c2216143998d1f06d602843f9965f26a1161658f82ad21e6169c5868a9d0d6e00743f68fe90e3226ac1d38b151bc228f470f92df0a2f08546bb427fac361d441ee910a840b27cc5508b1f160e2c444da84eb0aa619544d589a9128224446f0889d11f6236c13f8ccb22c216142f485e50e4a081420b85170172465a585d39f1c6a1f7c31889ab1222160477f4a4da602277413648b3901a371a37ccd9f086619245fe912885fb15d43d642ad855a2a8c37c82fd162622cca5286e51a26013ca2e94710dca344c55c8b27077e173c3e183510d6e081c4228433218246944a3899d116a0c643ce87e70c0a1fd45a74845860a211426290b50a8a237c6ee8a3987d2005a459c2fd15461be455c8b27020e37e45778b130d6e29bc4fb8a37163618b61038351077e34141bf899d0e5e0bdc17a88af0c5a469217ecaa30df22ae410382ad091627dc33e8351164e0efc17e8aef10fe2c6c1bf8d0528e21e8c17b82f5133a265c4ee940119ca235c5848a251a722bf217ed45d01f60ab436f82fd207611c433186f928e220b618487ac85fb0bf481f8b21055a1be455c8aa322422a2c09485a7075229344d342fda07e198c15682fd0df22a8c156912116422ae454588b313ba169c1d4882d119e4002459c9bd1bf254c237cc2ad0df241741b58145137222cc81f48ed820247842cb844b2435230645b87928df32c4c32a82ad06d61be45938e8f10da2bbc4de81071bf22c6c2ea8b911b662a2a42ec933127633944158f3702963eb42f896488df30dac15685c910d90ab659382ad15721be40a291528df328e41568ab910ba2c9c37c8a8b03c62b7c57e8b1309b62c242b387f31d7d21765938afd15be114c48694a51906051442e48b38cc60332156c6f914720c2c8ef945d15461be4545835715be)))) (q (q (ReplayFast.packedGroup 6 0xdb48bf40a991fe134a053d1c50e1502963858d0125dd028e3318769030501fe2f284c70ad501f634f940e80f7188c7da405980aa00848a6804a80af0154010803316c501560518a670af2029452b810709f601ec03e805700fe015402c8d63014e28fc7e6893311de4da452586b501c1029625a8a6b09f6294c03d807d00ae01fc02a80590af2358c0518a67014e28fc05280a90bc21f4c305864d126624c45a98911185a292c9b48a4f0fce473c2ff83a71c0a290a25ac4fb14a6028c5338579147612d40838a57149e29ac308807b00fa015c03f805500b2358c0538a3f014a02a4b0b8b531266292c4888ce50dd6175402692c30e3e44a225ac0a314ce029c51f8379096a298c3738e6889f7028c53380a7147e0dbc0518a67014e28fc3608c290dce13ea360c5790146299c527810714ae1cdc3608a4a8e6f028c53380a71e0a28fa360c44100f601f402b807f00aa01642bc8d630d6a029c05486070a2a2dfa2bcc0a314ce029c51f857914862f3c27d45798146299c0538a3f0af229ac3e78fcd0d8224c41ea80cb203e291a360c0a501523d3c3f8457994d629bc0518a6714921f4c30585790a5239c22bcc0a314ce029c51f834f06ea290c93885788bc705bc03c4469868a36cc1a640a39cd6028c3da413f991204fa051c35514860d8451d80a7147e028c53185e314de11a452d8671844a32bc93d86652c89178e0518a6306aa290c03f807d00f6016405280550152015c327892f17da178c2348d628bc7029c51f807f00fa01ec02c805500ae4ebc67383d528c6348a234c0a5015211a432740a38bc60294054864f126a1b1405145e39cd60d5452180a7147e01fc03e807b00b2029402a80a900ae29243388a530c9e24cc6728fad021a32bc2f146719cd60d5452183611476029c51f807f00fa01ec02c805500ae02ac11285e3965a358a051c97111e2028c8bc4469931224ca051c733014e28fc05180a90e6e1cec52f8a5b044a198c3568cbd08ae1b8c24d8a4a847305fc2238c5c814f029c533835f00f601f402b807f00aa016411c8d63014e299c3608bab014e299c2f18a4300f601f402b807f00aa016411c8d630d8211a403d807d00ae01fc02a80590472358c05180a714ce1b0417f907503f60294194832f06d2036c51d8c7d0f71178e03d807d00ae01fc02a80590472358c0538a670d8208ac18585e3131a30fc4a645e3814e442453340a7814e29aa2dcc127119115f60298be4834315942e990171c2e07140d040a7814e39c22bcc3bf2bb907962a9899a814f01ec03e805700fe015402c82391ac608ac05380a50af2290c2be834f06ba28ec7068a4b00a61b0c0f28a4f020e295c2dc9289133a268c477882b08160f5462796608b730d7451d834f00f601f402b807f00aa016411c8d6304560e9c1fb83af148e16e41f58a6f117e3894529457d8af2290c11c822b0afa5774b2983a7075e0f5452385b9860246f4114809d058a366a2bece6711a515e603d807d00ae01fc02a80590472358c115830b06a20efcaee88cf111a1adc4a64537888e1642120c7b10c0e154c683423994d608e41204469874e31dcaee424180ae01fc02c807d00aa01ec38c8d22847329ac7388241047229ac0a28e70847329ac7388a4314d611a4666821504720efc61f88d106a2577211cc207014e028c1a882388483299c366835f08d2029c05187b3131a30fc120821519990af63ab82b38e1a1e4415982bd05d511a653584690a6e0d7c53345378db239c2234c6af045611a429b894c88d31abc05380a308d2085412085379cce2242234c53714ce1b7c52586d914c61abc33180a3015211a4448888d177e25bc24d84570d5a1ccc8bc44698a6e299c35790750d5e1b7c52581fb014e028c05280a905fe35748de836b174e0e9c1ea81cd08d2115c24d88f51056101229bc6af2212263461f853720e9152e22385968a77198c23e86ad0b7242242de45378d5e19e43db898d11e2467436d84fb94c612d63918a6a88d3198c35693b906910ece79b8af6855b2c1c79b8afa85132c9ca738cca84b731cc3628b20843f591406c41f78d7e1ec20f6d161042e331428d846882cf198c91540bb931a35ba058c0b10c2e185441f40b18fce0f0c396883e8033529400c82ad0dce02c457784fb10fe14dc05d94011b7102ee1568019017502c61568019016202ee1bc8bc681630ab454580b1043e2ae2058c2ad0dce32c400cc2ad0032174c54581671572087c156836f01760ab481f80b10032173c2e986e100a2420a0b3c2ad01761b8400c85cf0ba601441ba8bcf207e02c484140bb855a00642e98a8b01762ae410f903f0aee33c42e78adf1626078c0b38e150fea2b3432a83a916421aec1a981e308c227dc5378bbb126624ec45788ef19ca37848c1882b0e4e34cc8d8853b216e1cf4829907082cf2c247418e3d177502ee00c857719e2173c56f85d31516078c5898b2709b62c242b38e15055a0bfc7bb87f51a6e1eb40498b8124a252dc7764019855a2bbc05d86eb0b9217544de8a8b10fe500455c8019116503160a2880d04f102ee05d84b5133a2c9c526887f1a0902ee56f8ab9018a02ec2ec40c585fe0ab409585cd018a40fc59087350a9503160a28b8a81772ae457782ad16fa0bfc5898107161214dc6fc80bb074e2d3c6e6899c81770ab455c837516dd) (ReplayFast.packedGroup 6 0x28dc0098a1f006e286c2ac8009145e0d8403ed19122ad00de0198a37001228bc0658005144600d42e39017279e01f2019c009145e0204503835f031200245178081140e0d7c01a8009145e00dc01991090d9a263461f90bd047e282c0fd8d8881030024517808114261b2c0028a23026632bc50583550f6626145f6813f14060db49bb83050fa104fe0048a2f06aa04fa109cce7042504ce0048a2f0102284c36580cb001228bc0908a1b0f62261464188be81030014511813308e20e040409645140502060048081145d0e060028a23060e00245179377069e0db40c4c13f140504ce0028a230dc608940048a2f0d521aac33186650e66289c3eb8133195e443c68e8a0b07aa0db43f78a03135631bc6864133800a288c01e8ce10e2a28aa01ac009145e00d4065ca0301030d8409f4035819600d45038a17000a288c4c6898511e2320c24b811b142600240408a2e819700d45038a17001228bc0028a23019628ac8c98a1302361b1422840cb801228bc06592ad1425032e01a8a07001228bc3da800514461b740048a2f06aa282c1128caf13024cccaf14035801228bc3668034810733849c64035942e00245178451001228bc1af803480732cc46264035801228bc3d9898d187e00d485e8a0a806b00e451b803522c6283a01ac033131a30fc4c78c7b130a2fb401c8a37006a032c627808281970014511803700660f541f383e9002e36ec23f8a2b19c20cdc2b885c10c5e1fc43ec8a1e807300e45038009145e06248848039140e032c50d81331426263c63d8005144600cc01a8e2f010504ce01c8a0702660626004835f145d04ce50b81330072281c0098a1f0aa60024517890f1b5502ee0048a2f000a288c35786dd0dc628ac05d8a1282371b8c23b85cb023500e60658a1b000a288c4e28a170266004c50f8553001228bc0198039142611042bf891311e21b2c24c41338026181c50f40cb8b3a285c0048a2f092e22a44c787b5142e0d3c0048a2f000a288c1af8355140e282c06582ff275e284c9c284870701032e2ce8009145e125c48f88f1010300cc01c86cb213900260408c83001222fc50d408190c20014511808114261b7c01980350196282c82e8a031bbe281c6c580c48197032c50b88610102284c0028a23006a3eac8908a02819721840028a230102284c36f8033006a4da46898a070107377c50140818072002450d80350b52247c478808109161b1c79d40818196002450d8005144600cc01a80391456020451b8013101214a450f8133069e156450185a3124621ac80d408180aa002450d80051466020c0408035136600e43e785a919ca24cc4d5900916ce3b043978b6112c61c643a940cb942e11040048a1b0aa200d401c8a332586243464185a2801300145118033006a00e4004905f1426032c5018189140e1b3c2268a17088237ca226c0cb14060624503835d000a288c004905f14261b3c01b80330b8a159464a8a2b1b761b5444841898196001426b8a22819700145128a22801300145118a33001217142e687bf1406032c2949132819728cc50b8005144628dc3918a2b028a113450540099466001451188b3145600247c18a068013202451b8005144605145058009143e15b406586cf142611dc5a593c30b79032e4048a37000a288c0a28a0b0012287c2b686d9006e00cca16888b0b12032c3ab86631a7a169a004c005144600dc019860b244e26744d0888d1cb628947c18a03009e281c732942d0a661b3c6f48a12800b19a400480051436062435a86b71426400c50341898caa00dc019966712a6224c0c487872cce25445df86690012001450d836f1e22284c0028a1b0cd2002401980390b550626b338951177e001450d8669001200cc01c8a0b0312400c1ba8a130b57309c84e8a16831319a45059667129632040048005143619f41b58c930312309c2e481fb142e2e845094189988a0dac61380a0827f00cc01a81e3027d02ee245919317b63cea01fc94f017500263348189001228cc51b8005143600dc01980390b5633144a58953185a224c913942d007e0e8450345ab800a286c35786b50d6e284c503836f1bcd06260048a37000a286c01b8039141606243a28a270b56331435a86b71426281c2e48c668b5728dc4a789ad0b561f466c18a0e8b57001450d8571060228cc3e7800514361eb433387f107aa5604621418994661f3c32a803700723a543464009901222cc51540078a561f44241400591a2001451b8007001220243588a2a80131ffc50f8559006a00e400385ab12362ffc0028a3711a21ac435a86b71456284c5038edd26c61f2c5198a0b142e3444501400791a21acc5174005807200dc3ff8a1f0ab200d42d5891f129e31c448d88db185a1f640418009000e00144d98a330c1617942f487e70e5e1cb40c489fa91a31ffc50f8559006e00d401c865523b51ffe3ff8669945e00dc01c86688fff19f40838013146e1ffc01b8039117e247c672894f126626ac6388a271a26280c6c181e30b4e192c30287f4917f00d401c85a891671c8c51947ff806e00d401c86af1d3a33123c3d42d140d1cde20a88f90e32134a066c7a70199031e063922c8e3f181c57046c19b922b8a163ce0907ea0b3c163457996223fe4b5144fb94423f2a25ac7990d0905ae13d817502d6137403c41838136366a070c34d068e)) (q (ReplayFast.packedGroup 6 0x145c5788b0708c21ad432a89df0c8a202400c930101264a74756896d0ea223d21bcc12b06160de47188afe86f319141bc8af10caa277c4048b0700324c041df8ff506de0f541ee8eb7118656cc35a84611d5a23d610a89051bc233121bcc5c5160e1c8c5818809074109e6322924b06f22ab413c8ae30c8a1b9c4048b070032489c4d08e5b011a355453f48c38f5e2b4c6ea8f028f9712ec46146f98aca17148158a310c550de613c8ae306f2145e7ea864486f30de413c8ae324f22b4c1ba8af10c8a1b9c4048bcf160e39a400c930115fe29fc0f186b508c243cc3258e210b4e24cc1d38de1147a145c66243799dba191213cca3714fe0de43e58ad30df22ab413c8edd188a2bfc5c98b028df328dc53f8379160e1be42e687cd0c7d1be637c8019146e29fc1bc87cb15a611042bb8af10c6250744868c83134a028c51346f9946e29fc1bc87cb15a6110458392ff0c8a1f342e68b8a86f32c1c51b8a7f16f62c0c373880900320de457f8bcf155a489c4ce89a11222339472d88f515a6175408d86f891eb2c1c5bd8b03101200641bc8aff179e2ab4913899d122228dc53f8441144a50721bccb7b1606202400c86e7160e28dc53f89df0caa0de456986b50e5e1cb447a8aad0ef2372c57848f58882489c4ce894112222e8410088f486f32dec5818a3714fe0de470646f98df22bc25c9ce7315e128de5838b93155a277c3918b031b5e2f3c00c930115fe1cb43978d55126224bc6168bed19a628dc48790c90fde1d442d54ba581d204ac1a983bf1a2e2674682879d1a8d2e4e0748ba515a63aac5c98b06974b0c2c09585772bc218c46e44b939222267431f922720ae00625c5cc9715e12d960f18e209003080c24c40418b4e2d94020880081ef0fac401852f122a03dc0e7914280d3200c034870a96e314f468442bb813a026431b41f583e607d415d4b63ac5a19a25b0cd3f22361fda5aec46123d1045e0f1835d1bbe045c0a04b5b96222a04a588a9891cf239c3344b4f82fe56049164b4b812635b496e4b479d9240ac06d96751191042e4048b9b021614843c74b4592f21fec3fe85308afb38342be497392e6134a598c6392bf121c62b2887094df02743b293fa81ab01dc06a4a6b85fe232a495c3eb12562e3a533c0930b29108607d842094c704041b985d1009a49cc994815684bf199412f497391f21aa22a4c2c30a4625cc2a44a5f95123ff402287f701e125e61f8897894b7498455c4a5783b60b62529c1e306c2499c3dc4a4fa6761ec204dca4f0136159c2738667184a43b2527c17901320c141f48f98949705e404c91cb073e3e640b683d2813705e404d95db06120fa48e54177964a5064589409b81360c242b381d1039e33e452490ec8137159c04d817703a24182524c179073e472c26f816d00f102c61a48347042a02c2141c12105064c72523c57502f61802521c5ed0bd6157c30684fa947f07840ed8a3ba6e2126251bc72f1fce1262519ce5b0df102a603280a8945f1b543344a2b89ba1c2a513caff1a122b4a511c3bd1a4d287e55585591559286e32a8ae481630f540584a178d561262509c5ab093102c688592de80ab01540584005800a01545b84a0f800a01545fe4047800a01540234a0b800a0154719485d80aa2172503c00500aa2d1a4a4c00500aa252237ec00500aa1bf2316c055000a18b2461c00500aa230a266c055000a1332501c00500aa3b2a482c055000a24124fdc055000a434a2fcc00500aa17e20a1c055000a050a01dc0550075220e02a888288730154002843893f3015460f478580aa00143c249c580aa00148624811800a015440841c380aa00140e145b5800a01542da49b3800a01545c9443780aa001421b4699800a015434c499b800a01548f9420b80aa082a097c055025d26260028d5e92bf0154838494d80aa257a4a1c05528ad205e02a8005102d0b66002805505b124e60029416926b001402a89f8924b00146c6490f800a0154a4748f580aa00146a7415f800a01540af48d3800a4852468c00500aa496245fc05519b922ce002805519fd224602a80052355211e00280551f61157e002855e9087015400291fc907f001489f413d800a015409e431580aa001418a483d80aa45b241dc0551b8520e6002908e903f0014819481980aa40e240ac00500aa41a23ffc055000a41aa3e8c0051f391eae02a80051fc9004600280108f0f001440a46d5800a2062355c00516b51aa60028055168919a60028055108d16ae02a800510850176002805500b9168e00280551079022e00280550115162602a881e8a97015441f406580aa019227dc055107512ee02a8b6089330154692449780aa369a243c055000a20e2228c75b0e1511366f193a28703015400287cf214e18443f88d3b12fe432402e88ff07023364894869b123610ec5c9438180aa001430887cf08ca1cb426985e50e5e23644d0948e8313118466c413f92824302099c71915da0f3c4cc867a81972c1c5768553133224da05dc803074a072c72040818dd212ea03ec4fb222500de079969502a900d6474846a80672b045ae8abc80130c0c3d585d10202152a002c03501f600cc51b8005144600245178081140600dc1a7835f06aa281c505822505fe30349f29385002e591405d8938806f00dc50d8033146e004c50f8559001201f451740818066) (q (ReplayFast.packedGroup 6 0x7e2188c7f30f4e597c1148fee853b1e9c17f80131aba0cb40d394b721b60f443b7829d06ca1c4207bc0f729e2028a07bc0a30dbe1bac07b819b8ae21fca07bc0bb0f7a028c3728b1f0dbe2c4437586af091603dc39e873f02162b2c18285711ece2d3a085caa1156e0d448fb82df06fa0ea44d3822d1162321c1ec8c3f119a16ac1219001212503de05186eb15422adc1a891f701761ef43dd86e5163e0b7c36f8b110d5e27cc39380f70b4e08b41d489a707b20f5c4588c8712e223343c1840f03c21f4207bc2df0caa1c5c0fc804f042a1b244458889111a32045d1896f0cf61a1c78487828177028c37280bb1d0229b205dc0a30dbe1b9437580f715960fac18285391006390c05d852f0e0a1a9c72840f781461b7c7e38b1115f62a2400981830ab23ff437286eb154227cc3f08da1156e066c348892f19ee2172051c0a320ae2a8407b8add06222bec00981830ab2028c19a8b1129721b0c48f894f122a042c39987592bd90cd63af83350576042a07bcadd06222bec00981830ab2028c40486af0dce1b645508b1129721954aa7907b12463a7c10a886b0e662e6c07b85a700fa368455b836b174e043428a8a8921ce2bd228ac0451bbd0c46051880906221d943b3869f18d90c4605188091e460c4208fc8091871028e0518add023e41cc00981831ffa16e457d85590a2916e6009811f169a028c33e83758aca1714009943f06ea1dbc3b880170d3e16e4601902b020a2f4468a80d51cf64bea1bad43f00260dd44f685650b8a2dc25a6c7df15da2d3477b4b718a16141408285970e16199c04949eda5261be23e5c01307da09f44f6870f0a0a18aa28acb7115f5028ea1f8b11023e2c7c0518e5886af2a8455b91f706ae08fa08fcb1f0026047c3ef8aed0a2a2ee45ff89311c1d14565bd8b1115ba2c7c009811f15da1f7c8398add0d762ee44cc872712261c944b88e450a29047ea1f8b7b0f96047c166866701e9047e08f941f0b723b8a08fc0130df240ac282870b29be1dbc34f8017023e2e7a3e5cadd163e2dec58886bb20e6004c0c18afb2a9e15645b88e8303c2076c48f8ce5129e24cc8058b1113e6332c39387ca96f72c7c5bd85d30e2a2c643318769283e15ac5c580130a0a18ac07d8a30971703ec2c84b7b95ba2bb400987df163e36745a6c93312222ee259fc09907de3e6258dc19d185d290639190289217242c51e4a37874e0ebc51e85a712170fac5c7890b188528ce07180eb142d0526370880906de4d7c1128f831b16420c02885d3029235643fd834a940b520408348c38e1e05ec27285f19bba005a08bc0450be20ca408b485b8dbe29a2376c4791df90d6606d818a80231e8417a82f70cf60044b0642bf86b20afa262c6e90a8e1312360c0ff034a3d3207ec04d06e603f4376457d8a962292194c85b0cd10b6e23a854509850afe3668207181d0a7e1df8321238e0c6406d867b0f3a10cc68f426584c60a7c13242799f3e1a9c31b81c502b1066e6498dc70b9e10843784183960e18fc4d28279152e060c5568b07019e20243ac880303360fac2d3419b86a2081c50280151156181479a8bcb1c91060e0a28aff160e033c404818304f22a5c4ef819b0dca2b4c15f85a700fa324c17f836b065229fc16d8af10b8a1f7c9008c4085b7078c1ae83af0afa187c31086c1119e24cc204840f0be2435c1ec82db14251b06230804503c60d7432a886511de37845208ddf21c6358415b81ff140d15f61d78e2086530afc2d3827903361b940298ad3019e2c1c4048be5188a2b8c3ef8af10882579215fc145019e0106404837d01ee01020cdd635019d060e13c8a97198e1adc5818aff0d8209e46638b03019e2a5c3678ad322de29fc9b187df15c62e94583414386020cac194965f1c5a060c90b819b003603ca067d30104f2050c2d3813916f62c0c0678ae304f20afc53f83770af90afe00c8b070286169c13c94b1152d050e4d28b7b160e230c55683bf00322c0c0678ae304f22a5c4ef8305057e173c74786e506e24dac3e18a7f108a078c2198e210c3e050c57f896d8cc642020a1c3bf06a2081c35b872f234a050a482c5cf060a3da42b281672b0611cc70995810c8602641f49142857f0c147b48279152e2ab41a88207160e277c569872f0e5a04a457f890515e2171415f8e87020924161df8b4d0285230e5bd8b071606033c5718279028a1c6458080fb0fe519162d5888286f331243f340cf8aee0de4583864514fe00643ef8279152e2e941ae90bb155a169c1b588c3019e23d6248952091870dac13c857701421c645808e1f07930f24107464584f20dc408a872316061b94084437995e20de456984410aee2c1c3ef8b1b1b96325c3228aff0d830514556451792223394519437995e215dc00c8279152e277c1bc8aff0d6e2c1c3ef8b1b0e4622fc5818d3b0dca2c043168aad19621fcc2ea80cc86f315dc318912106f20dac3ef86c086f3448436f85770f8a18c43ef880d028a1b02160c7df1aa909e616087df04f10b061608a7f011a1b9c3224375a0563b244648b3f29d10b06160924b0c890b060958379155a0dd493c80510a2e2f3c37093af19f60b04841451786f22ab41ba88c304f2181457f86550d6a145c578846111ea545407d81fb0b3210cc33d893d1746320c66282151c9a2e9a47acaff06f22ab409583751186) (ReplayFast.packedGroup 6 0xd3432782271266005c4578ce501360c840178785055a0ef4231805687a321844328bed12660f4216ac1c302462f3c718401183861b640918a8901462c9c4f9822b009e05147fe8ab71e8647dc88e8acb002217142b2902118524b3419d8add05aa10d433d8433087e165c51880db084633d40598863190e1e1216ac1231512070c00885c50db230a4115804f20420cec56e80450aca051455b80a3164e447456583051ffa25144a38c7b1126145467a8357021a036c10a85bb059a2fec1a6401181462c9c0e18145156e048c544911d15960c140318ffd0efa0b542458011127a25145f68e5b07a325fc86480dd8c9e43ac1e340639ef64bfc2b38b74802327cc0918a89038608ac02780a3164e3ff40a28ab71e8647dc57d82d50b9e15dc00880dd17da122c88e8acb060a1df43f690c907a2018c03087ab12da2c621e8d0c90fda25fc1e3864f126622bc6a28319077a1eac4a643c799160f1a06ec92f1156193c8758d4506320c7429983bd01ba475424c843311a619ea008c48b0efa1e743d087a3177a0f4433d843309fa475400885330a7a3af21e8c93d128a2fb462c8e5b12fe193c87583c78b5659e216ac1231512070c57d80a3164e051455b911d159608ac8fb8f431ffa27cc56e80fb07a2043c96682d50f3a1e8c17a83c7127a2fb46418c5912fe42dc50343c782462a2402281c3028a2adc0518b27223a2b2c11591f71e863ff44f984350cf61b5421f812916321c7427d80e519321e1216ac1c3028a2adc0918a8901462c9c88e8acb01f64b3457d8ffd04563d0c8fb8add07a204444f983d9008a25144a38c7b177e396c44988b519ea438c87590b1078e351425d82d50d510f660918a8915f6070c0518b271ffa05141158f4323ee2adc88e8acb15ba0f4408880fb13e619ec21981291ef62c6438e83d919ea036c07285990f56181465643d990c6219c4308c87187e2fb418c83c707f21fc21e8c0451bbe33f4431886110ca2c1c6408c83126621a42d4864f0ca6123433d41dd83ba220a0e1c1c307a22a8437080a322310f4605181c3163e048c115880d1fa239620e1c1c307a2028c1ec848b17f21bc47e943d983862a840518b2716220f44980827f163e033c3588655136a048c54489f3091240448b083d915f65994a9e8a07180d12264a789ad09d50f662b280a3164e37ec2e7812303862a8458f82df009e0f449808b110d6226d422b87ed135a25c43c185331ec6560a0e1d36907a2028c0e18bf887a3028c1e88dfb07b2203465043d981460f4458f8aa107b22adc8fb949114da0c1404d85671622028c0918a890aee2c9c4f987f51d5e4cac333827b02f635dc6ee83a7002e400461e88cf102e2bea1ecc0a307a251346fd43d189162c4405184f70b8a070c3788e1a838717141d041bf9676115c8b487ec8247048c04686e70bde028c406412381463f644068371024605f418883050386159c75784a302422bec5888d130ba6028c59386e52a9e06fc64d8b191ed22c2a188c0a32921070e0be91f7156e048c1b88d130ba615dc0e18565202a2cec09090050a560d24116c1d114a9070e0519301019e2c443578aa1164e2bec2ac81c31bfe2b720e1c0a3164e27cc24586e5163e376440b89aa82fb0dc417f8135820227d2091cfd91a26028c36c880c82171aac44140b5816a04ba05dc0a3164e02ec57640f78fbe367205dc9dd2ac6169a051c0bb014604d407b880918ea2fac3ac880303a2034409140f7826a03dc58880bb0146122c0098b1f0d62070c399873d0e7e08b46f385c906de4dac1b5810b15960fac1828b791c323e7c0be827d08de0a2c72b84e90e1d08b605180bb01ee0d945888b1f03861cfc39e87330d6204d4245822d0b9e4da4658804f02162b2c1828b791ed23e7c244817c845b028c05d80f706ca2a2457d8b110026060c2ac8135205e3ff458f81c30e7a27cc3ef8aed0d2236dc499893b156e2444672882b1b8e0dac17f85ff1f6e41545d4829d01b6039c16c81311caa2e020e1c0f716222c7c35881350caa02ec05180130e4e1c9418881c315f60d9454483d10b9e4da474f8cb1009e3d4422b886f02fa4e741ea83eb04590f4657d89f30fbe2bb474f846708ca3554499891119ca37842ff8ba901ce037c4af43658baa447a0e1c311017603dc5888b1f0d621954051801313e6379c1a7837106de0dac5448aa1156e47dc16f83650fbe2bb478380e9126e245c45a81c286cb379c9b5834f0b922cc44bc886f1c26115c23785b702fe0d3410a823b172e1a1a188c0f716222c7c35886550176028c00981830a9e1e8c2ac855315f62bb46f385c916624da41a7936b06d621bc55b91f708ae406411cc94b199504d605d80a300261fa409a8a89047217242e787df15da26f44568ab72576371a11cc0bb16ae50fa09ac0a322de29b207bc0a3224202ec05181351a92028c05d80f7101204d48828afb1ffa2c7c0098d84826b004c09a86050fbe028c2e780f7101208e44b68a6c826b2a2407b8ffd10122c7c05d80a30c9624cc6c5888d154229b465c91f70cc61da409a8f1c81ef02ec05180131fa2417c3ef8aed15f603dc5448dc71b6e2ada07bd05b014502ee05186e5287e028c36f8b1101ee2bec00981830ab202ec3de86eb154240bc14e8ab70622169c03e8da0862340bc1b2429d8fe60c4414e83658452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55b4358889d05e202c2014c0a300222b7407280cf005201ba065d0c912fe1aa2014c0cb05fe070c029802901ca2b740088aed028a2c443ef81a31b962bea065c0cb03ae08dc67380dd1621075e0eb83050621075e01483710386014c11b81d70ae217340909005167640541a49091226d075e06580e500222bb44cc8add15f61f7c6e5869b1622115c5e641c38196028c07280cf15ba004439a8b1100de037601480e515ba004457687df1b96256457d402980222bb405180e5019e154c4cc8add164e27cc544805103862adc792802901d2160c4868913122e2e8c5c1882b13e22c4406e83b70caa1ad417882f505ee07ec104830f061a079c10a8cbf198a1a1422d87510f0e204445081d707be0b8420241e786de0d1412e83d52571070e0f381c2846f028c0088add01ca01bc06741c386d62b740088aed01460394067855313322c4432a86b50da224c43ef81339ffa192a065c01115da028c07280cf0aa62b740658acb060a04cc0e18b11046e3c941b58b6f0792028211bc01115da0f3c0518add02662a8436781c316222c9ca738ea102122bea0e1c1c315ba0044576813315421b3c1e780a301ca033c2a98ab70fbe3b42099c0cb15960c141b78133046e3e0c9bb8c5513e108de1b780cb15960c141e780a315ba00445268aed164e2c44a7386b51d422bec11b8121016108de56e8b110d6a028c59394e702662adc1b7801115da0394067855313322a2402880e90b0650fc48689130dce2e8c5c192df04e60eda099c0cb15960dbc1e78b1900222bb405180e5019e154c4cc8add164e079c58894e70d6a1b444a589a925be08546a995b281970f3c58c801115da2b740518b2701962bec0998237028a3f0a11bcb1129ce1ad475041e7814603940678add00220514037413380222bb405180e5079e033c2a98999149a2adc17987df1cf9032e0998aa106fa004457680a301ca033c2a98add164e032c55b857105e6079c51285cd16762c44a738b9908ae1ad411c41e780222bb44cc8a8909ae03a406e40cb82662a8407283cf00222b745be8b110d6a079c11b81fb0fbe032a11bc2ff06de54546ae81a71a8648946bd41e7814603940678add00222564037413395ba004411586cf026607ec8fb836b03ce2bec0e181090141079e58c801115da028c07280cf0aa62b745938b5d1622070e0a2943e82672b7436780a301ca2c6400880cf0266251460580f795da1f7c5bf40e595ba028c0088a4d15da041c4ee85a701ee2adc1798123154247dc36781c3163204cc4a388b501ca28948c08a8881cb54bc07241c395ba028c008812315421b3c07b91f713ba169c55b82f3020e2bb44cc8a4d164e198cab383510752469445e88cf070e445c1348cef163d048e083836f050e1ddc673880c81ef0bfc0088107028a50fc33182fc80df01bc58f40e596320f3c8bd813280df2bb43ef806f01ed03760518011149a2bb458881070caa033c2a991888023028c59381c300223deca5492ff00c70c143fa809b1a6e4cac3ad827b1185015e27280168023004458881231512028c02b8afb0b8a3ff41d08aa10d6e0d740318add01ba011410a80e512a2254c63d889302820d5c11f80db06d635ca072c1231512171405183a11542018c56e804500222c4435b8565164e331496f845729ce16f4086851510ce30fc3f9835680c7004458885c50146070c1d08aa10d6e048c0278ffd164e1b94658831100c6039458c82891e3e32a2072c3050b8a1b946588c750742013c2b28905108a34dc3fa858f2b02079a031c0a30742048c7fe894b12a2320472d8f4500c503760918a8900ae2bec2e280a307422a841ae8ffd00222c4459380e51a761fc406e8b1881cb26ac4d788651cb6361c5a340dd8b8a004409180a3164e0f54ab391bd060a04147b48e8680af004458880570b9e2b7435a80a3164e1954756859d2a9e048c02881c3151227cc0f180dd15421b9c11b821505c603947f18950846f0dbc13282631ebe2e9c8de83d51c6d03960088b1100ae173c56e86b501462c9c2ce86550a060b8c767894f0ab226b458387f10fea559a06ec1e30d6a0d740228843125e222443088eb21d614540a08d61021e04448588497027a08fa02bc0a3164e16740088b110caa070c3be8123151227cc7fe83a115421adc13f835d00ae0374499892f111a37845f688432cca34ec3f890c90fda553c3408b190d521b944e8889719622adcab3837d060a3da40598275096620ea06ec1231512028c1d08aa106ba004458886b71ffa2c9c2ce89f30c96193c302853300c62b74aa7804510862184475814106b243ba031c123009e2a840088b1103861b948ea8cb1086647dc8604057927a25145f688431cb6432423080dc802303ec09182d5009e2a8400886cf15ba070c36c85cf1fa2028c5938a8905b63ff44dc834f06760dac55b91f7223a2b2c182806300ae036c07289f30b2a1814325892f127604a45f6882b163243243f6877f0f55015e3be86cf15f60f4488e8acb060a27cc0a0813b046e043402b90eb126624bc4578ce517da0c7403687f112fe1e8c1ea8c590b420d345038457044e104481d9061002d015e57d83d102760444087810d0282447456589f300ae26ac4d789b1115e339472d882b063a0c8401791670f460ef41ee8ee71249015e1828afb13e61fc44bf83d5078e) (ReplayFast.packedGroup 6 0x186c05089cb26222abc0dc8fe70e5a1cbc25d81230d5e1b9455380bb1d5a032a091c0190aee293409181370e9e032a0dcc99d1342244472d8b7f1aaa2a9c7d78a748143186c00c80cf030643cc2bb8a4d014104b630d8019019e060c879806f0aee293436c81370fe243241ea80a10cfa186c00c80cf030643cc2d383050aa601bc3be812d1aaa24bc38c88b2825b154c53a8a09200a0d1c0968aaa826f15dc526861b135226bc05d8c2d1cb60d94682935c824700642bb8a4d0c361fb47f489af01760efc72d836526b9033e0378577020e27740a285a7024604e2050c5530c3615dc91383bf132e3fa45f688d712fe43242f285e90a321aa463080e51ea901be03780a1026e15dc083863103060064526915926a6033c24581b912fe070c4ce89971222339462c8995239e43346ec86988387186c68241b98aee041c4d5818992221c8c4ca4137803215dc05081370432277452041438cc6000209bc36f101a1dda050c0a1018a02840378577149a186c09b89ab1352244461687e7074e28f46ae80db0b0217fc4db89dd0952273a09bc06f0aee0814050836b05fe006452681370fe21fb41ea87331eea310c58a866305fa59140c1863d09c611ec298853303ca20da09bc36b05fe1fc41ea89e081430dac03780190aee293430d81070306050c102931903861fc40dc83d515b227ac586801d150a2a7457b944b237a2d4c0c480a1008a210c10a813703f62f220e1c577020e293430d89ab135235d4616837883731fc43f683d50e76310c56a8af3021a45dc6ce41438aee041c0c1806f0c364d4c067806b1ad645ac9a98577020e18c40c18019149a186c3f883d5188604b6086812d20a9033e30d8dfb1b962e32037c0190aee293430d806f06160bfc1b58143020e060c0dc8db51e0a169c6fd80cf171a334c32081e507c20f8c655864b206216ac4f58a8503be1cbc24c41b9820e0814248962e828701bc5be813191ea2914000406f8c3615dc0a181b9133a26844888e5b038628940378a5d0261070e0dc899717da267448880190aee29340838183132a154c0e18e350e25070e406902c8373186c2bb8a4d28bd050e00c8577149a186c1b78f0502861f9c14b815b09ae041c0c181b915aa2b645538a790e762f648e741b9803215dc08381830aa6293430d81b913d62c345428995121a2ffc4888bed126220f4669897f03b216aa0dccd9d12662444655871282b71c8c00e41439342396c0a1801d1b3a37ea0a1c9a11cb62674488857709ae041c098c183132a404c8e78d9d154d039605b818702c9033e4d589110e46314a05dc577149a186c00c89a9185a1f9c4d5891116fe1c8c56c83bf21e62a9c2d381450aee293430d8019135230b42f087e7074e26bc72d89ab12222dfc4e98dfb15aa0efc6aa88bf154e29e4568895906ee050a051c64b03c6282a037c5c902b500a65598a75154e2aa43038cba802300a405d8a89002201ac0374011826200a4008854f173a54ba037c02901762a242ea80a3164e01bc0088131028a2adc33e86e5149a2bb40dc8afb0dfe2b2c4ee80cf0fbe03920dcc0bb1512289409840e5891604b407289e912fe433485486988177028c03780110262051455b8aed0176033c3ef8dce8263004457680a3020e033c2a9802900de1b945268b270fbe06e457d81c3156e04b409889cd14a1070e0088aed03722bec08380a30fbe033c2a98b110caa00a403786e5149a2c9c18581c3154247dc35b89370876075c09c8acb025a04c452887f106e20c144dd41d795da27cc5448f0701d2229c4868cd91746320c2338147086d070e0088aed03722bec08380a30fbe033c2a9802900de1b945268b27025a04c452887f1021a0f540518b2706de0d1c18295668373004408380a30fbe2bb406785530052075c0dc88ad00d62a220dccaa103ae0c2c008810701461f7c57680cf0aa62c4432a8a4d292206e44539027151106e60eb820716221adc008810701461f7c57680cf0aa6293459389f3038624344898bed1746235c5c18cd30fe217a486081b9087610da0ebc0290b9201bc3728fc4838700a403786e500220d94783406f8052004457680a3164e2c7c03785c902b62c4408384eb03861ac406787df13562a8410291f7128223ec86041c380525784037c01100de028c593802913ba048c1028218826326bc72d89ab0052004457680e50c9617544128a88825b246c6728bff1356367c2c0843b136503964d58517135d01be03780a3019e2c9c0148011149a360c4f487f115961ccc4da943f07aa3acc18286df0cc60814072917108e21c045348e57016305d41cf406f95f62c7c0518b27135626b46728971055a01bc3a084670a262c4453680b1154232e47ff40b19d6600a2037c01115da2bec05180cf1356244406e8a4d2a5e02c458f89f300de1c9c25d40e58e663304a1f406f80222bb457d80a3019e26ac48880dd149a54bc0588b1f0e4e01ba06ec4430c1e367a058c9a911b626ac48886130b02061c2f4406f91ca2bec05180cf164e26ac6728fad021a0ab44d8882b135a0044a978b1f149a2bb44f980b100de2a22058c49912222ef408782d90d52234c3a183dd113a07d44cd8583026204b4206406f9282028c008952f163e00a42458a4d15da0dc42ea806f162211ac7c1905d087619648fb8cb90cf501be58f8b270caa)) (q (ReplayFast.packedGroup 6 0x1acc54b8ce715fd098e33d843508662b4c2e1859a84c3277c14a849903062c1433c87b5130e2ffc40f861b0afd09764c28c831766119426a88748493060c3da8b04847f188c1aa8dfc84732c4c0098afe846f160cac280ec84331ed44c287cf18b243e4509420395da30dc57541fda16a16141d141f5868639720f3c0fb0b22165422580f900f1079607d8a6683bf022c46341d78caa331415b8b6281cb1f4432740158fb234145a183bf06fe005419087a305ea17a42f28fe9030e1464072408d8dce02320e1c2ff16e906e67918ed7002e1a7c96341b3952e004c551419b9552313c57040218042009412141899502053c56a41858ee21a7a0a7c57117cd051e4c78e5b130a2fb485c41438f9e032c42892271342396c4ce88af077e039400582f50636355407740e5a44e265c46b87cf0fe20f7c4bf83bf019619a4630855f0bd203940a1413797ae165409b859682872fd417b8164826f142c315819f1711015e02b870e81c7432465385aa81a719545d18c8311ae210cb0d9665028e1794232897281873c540a7407f8cca03cc4fa406f8e46512a018c70d23661e52014c06f0052030c01887fd09420002018c029006201bc07188090186034c1b8807f060a2c541a385272c8a1994731407f806200a4890806f01c6202400981830fa6186c09b90510aa6265c46b807e826f00c40378809003a186c7c489a11cb63674a7940e380de00a4015800081a728941b887f91c823f0434b93da818700a4018837100de004c0c187d30aa6186c9af80c30ebe1da43b9801d12f22c5400b82f105fe0c140d793db2242201494095e70b4e08944ce899701c6388445788d713a62a4456b8aa703c217946a284ab0999030e014806f026e25e465a806f026e2de4014803126be289400981830fa6154c30d88090292030c4ce89971342244446b8e5b0bca131c0a1803100de202400e80290c3636741f9897907aa0dc400981830fa6154c42d805315221604325864909c2036c0ea8533154e05445a282ff0f5a11ec0694137900e01ba018c02900de00c409b8171a79e1a7a09bc06f005200c4091c1370246201a09bc7730eea4f5400b86a10ae2492422e85c0825b05c434f812d12f21dcc091412d86d60bfc06789e0824725e408ac47f0ae2033619b85c08187004c0c187d320a100c6014806f0026060c30d803125120e9c5a480c302e2357448589bf1f121da477c40c380de00a45a48013148100c630d85771342396c3248533005201bc391811510121b645ab8c3b0bb100a6037861b019a202401489a11cb61c8c08a4029806203343df806f101200a4061801303061f4c30d90512512048c1d3890a8247004c9448f0d074e0c141f58e93171d0336066836b069e01bc06185770026060c2a9861b025a01042d38261188219548f581b8819b00a406185770062176482487c50dca04b47ba80cd0fe5030e018806f0baa030c0918013146e0efc5534123805200c42ea80c315a22b54095806f0026060c3e985530c3615dc9448e21133a265c4888ce51aea235c2bf9055096243742f284f10366044c39b885881c701bc00981830c3620249448e270039030e03780130306186c5bf8911133a1c8c00e80410b4e0ebc0099287030500c6061806f0062004c5208013146d030e30d8029006201bc00981832512268472d8115133a339448880e301864c4471c8fb305fe0dac6588c93205e41546c7829d021a036ca8a82491b2904566aa8a84818701bc00981830fa6154c944899710fa038c3e985530c364a244cb88d70bd2030c2f289a11cb62674488899f1c42206c2c0857f263613d40c281b1082a028416c884f18d623dc2d586ab01ca134c39c83d703e9038e018830b025900c6037804100de202464995e70b4e004c0c1905716ae323c7a886e501c500a6037801303060454018802920ae20245ab80410dca324c09185a6805300c40148dc5025a066c7ba412d80de004c0c1861b025a06244ce412d8fa6517a014c06f0062045400981830aa6186c2bb812d026e00a470e8c19158904de1b787c900de004c0c185530c3628dc944899d1222160406d951504922e9c8de958112f20fc423c856e825b00c408a86f11962070a018c11500de004c0c185530c36172409688090f7e00c409b81c31eea1fcc14e85ad0f15070e0378013030615dc014806f0026060c2a987231d7100c62bb82ff060a00c478c89111c3904de037812d0f7e202408a85c900a21eec2b8801303061f4c2a9861b0aee04dc1f583f107e64144176899d13420d0c4888e5b27be38742c08d9101b60e2c06c4137825a1efc0378347068a049c2d98221002e4e7400041239ea2048a096c06f1d02000208ac06f0b9a04841b88577205a045408485711676001c80a411586e204542e6812100d61c5c41081570f1a412a091d5e701c71f4c30d80e3213e3882071c2f30fa6154c30d8577158a0efc4568f55133a265c1bf8a7314f2038c48888d7040607f421e85f90afd033e51284d680df15dc5268019019e060c037836b0616186c05d87f10fda25fc8648733024624c4325906307f619a494488530141048e2a9861b11b62e4400085e50ca639fa05dc61b135626a44d789111cb6206c05140a18aa626744cb89a11222235c72d85810bd2355480780b701d901be0968019019e060c0378577149a) (ReplayFast.packedGroup 6 0x10cc220843b15a6192c02686e903aa0a2400580ed0bfe172c01b846f09810a26396881f245216d460942618782277c1e1872d09f620cc0c18b05046a1ed44c78e5b131a30fc4c38bff19021b3413a81ff04c109d6837864b0092100c121405983062c1412e8aad01f62c1c11a8059152e44244c38c8104ea040414f83a7075e2b041808289065e2bfc0fd820f218203546ab429f84ba2ab413a810103062c1407d8b07046a016454b86cd161230cc30289a50e4649cc2cc8b0322ba1d64387965f1b1109d60c18b0501f62c1c11a8059152e44244c8882b131e31ec366825d155a15dc58489df14fe078c3bf8275186240044c986050c42187c4d28b0305a613ec3ac885301e20114569830d1f36166404986671cc109d65838183160a016454b87e51bd501665838183160a097455683c915fe1acc16c8987185a0a7c560830100b21f9c1d381411a9629fa0a0c10129c5016612e8aad01f62c1c0c18b0507922bfc35982d9132220ac4c78e5b18f608ac11a86050c42187c13a843307b2166406d810114fe078c0a0877f00b109d6391872f04e90f6607d84330b32036c0808a7f03c60504249864e84eb277c310861f097622840c18b050d660a7c560830105b2264441589871902195411582350cf61f940fd82d7012209d214fc2d9132220ac4c688f1130e30b4115823501f6277c39183b918820ebc302861f0e5e12ec45082d703c649d43238a7f020203f42cc8a1915a50a2607d8b0704ba2ab45fb800084bb2c1c584871904e61c8c0c18b0506aa09743da8985190626344a78987190e0efc61b861f0c422c041448ac106162c0c3ac829f053a0e1e04e827d07da2f4c387870d1cae368a14fcb0116061d641448b7915810a760c18b050d7e19f4245835513be1a7c5788a27216e11843cf87a30aba1a2418c9291052a285a139c38b16110976580828915820c2c569872316061d6412e8aff0cc61b6c66a856b00e237bc35183ef08e24bbc72b838684bb060c58283d915a60a744c38c2d1e82277c682861f0e5e019447f854b114a13ec470849906aa1c8c5818605132220ac6438c8101f60f8432a8273152e4fd43748a7f0ba20a7c100867904ba2bc44f38dda84bb262412e924107c70bdc36a427395a615dc0c18b0506aa081c860829f088a170c13943e183061acc58243d983062c143ef8c3687a328343f643c9815a2c221dbc987130a30b45f684870fd90e2e0568afe870f0c241cf839d02ea09f452c41e78ba2079a1bdc6670e150de60b5870a86cb26145f6898d129e1cec32089190fda0f5408687991a5a0d2a1add41114fd0d6630285910fbd0d5e23f8cb286871f2c34f433b85162de413e869e84c71cbc4fd423f83962cfa056c183160e08d458280ad02e22bc44ef8343155a08fc6e08356847f02b40b88af103062c141a18aad160e0efc19d8ac107d608d43da89851906261c64389df0c42187c11f810d039e16949c187a30aba156c4018319138a203c4d28ce7152d08fe056817115e2060c5828343155a08fc2bb8b07077e0cec56083eb060a08d43da89851906261c6438c2d19020d341128a97040e36f460e90dd04c50d5e1df87b5131e396c4c28c83130e321c6168d050c9619242fa95d90f361e740f084f9052a169418d849921ba3f2211fc183160e2c1411a87b5131e396c4c28c83130e30b45ff89df15c61f7c87f921f047e415483385f52bb2044c14a885709310d0e19d8ac107d60c140c18b05015a05c458382350f6a26146418af106862b8c3ef90551b82043449f8a7e86870cec560830506862c043318a2c86871c64583433b960e060c58282350f6a0d0c4c340ad83062c140568225152e0d7c0c18b0518222c1c19d8ac1068730b42a68aad05fe2c1c62087df01f62dd44d240ad960e1c6458080ad181214942b5433b96f21d7c58183eb282a3db219bc1bb20a90cce10a924886231c7438d849883cf03ec29b81e6861f03d4049837a861b03ec29b81e485fb2b4c0c18b05216e277c57f8a271de21afc2308cd30f3e15740868689042a125c1a58367152d0bb61828d9b16360e92171c2cf05b70744297801685b308d40c187b3160905ae13e827b02d6005c26c92ed0bc50b563948a12855b1cb425d423583062c1411a835f152d08d61a78183160a08d436586b305530ccc569809f15fd08d60c18b0505522b8c3ef8235069e1ec44c38985131e30b46418e5b06c2310453f8ac105fe0ab43f3930107d6313c1a3912b15e10ab6200864a855318fc11a82ff03062c141548ad3069e4ab43658987131a30b438c894f1602339c57f865506c229fc08091e1012203ec1d382a303f622e42198fd70b322bc4302931508c21f9c662942726010aa611a8183160a03f41b08a7e851b334c4fd40fd8ba203f4531423583062c141aa8aac8363129453f418d96360e72072d0b101c902de6c183a905e60d544d589a9136222bc63788bb105634ac18d87b3070e411c204828d080e08d40c682a9036202dc443428986fa0a2214ec18318962c12144c183160a0d543da8ac1130e02145834287a806390213ac1e314fd09ce0c18b05086a2b4c32c867b15e2174453f835b0f6e26146418ebc84c72b8c39789df238e0c8418c87190fce1c8c06d87a305ea2c0430284ff1606126435582690cf6098c20985a115e109a60c18b050d9a))) (q (q (ReplayFast.packedGroup 6 0x25ea052c0150252000200ac9dd06fa0044014811f0032029400a814315510056052801501960c141b580c6828700440148ae513ae00dc3ef8142814b27741c180cb0cc60d0c3ab92d50db245c435182eb0149005600889dd070600540148ae1006e0e1c77a80290fa6051436c8aa92076115c5d8438786e2047c00889dd070600540148ae1019600dc182922d021a0474b2286670f5a10b4228801100522b9400c87d310822ba200ac011023e006406580291526275c4ee80370fbe0e1c5548351244e265c5f688d72c6200521c3c11f0706032c4ee836b070e05141c580590b621fca1c5c11f13ba032c1c3814506d60c144368109018d0e1e47a8010823f00440148ef500830fac08f804087070004008419b8cce2d3a065c36f060a0d0c37380cb028a049433293fe81970044014834313ba1f7c4eb80370fa60dbc182837d00822b9400c814303361cb43f3872f078612ec06589ab135e339472d864b03c629ec4ac8e0d06b718c4ad540cb994e032a0cdc99d132e26846728bed1cb61fc432583d503c60d1c53d810d1f5a066a0a1c7d3077e34147f48e21132e1d3c0f08bed02860ff43f84343802200a477a41bf8b9a06fa18fc1db07be1022186c0ef063d0b662d38ac8853f00645924269899e132c50b42498cae1c744c8882b130e236c4c281e308120eb411a855f10fa0e0c17d86d5099e17b211ac71b09f506c61aa9232830725343988a2303c225741ef83dd21ae022a056d65f0515016617f922c806f2c1c0568aff006e288402c8aad06024c047be82350f361e640c18b0513be0a7c0d887591dc62c0c40783ef0d722ce4402898d130a263c4c881851e96253c6418e5b10562bc41d3872b2b7609a20d8c29f006e288402c8aad2602060c582824907de37040d8429f8fc600da124c037260228840c18249101e38fa124c0371442016455693011efa060c582824915c60a7c52c83ed100e18dc6e0834306b50a7e01b8a2100b22ab41808f7d1ed203ec73d9301013a0c3434f8af1006e060c5828dc114fe02b457f86b305b2263c72d8985190603ec02c8aad14420c043cd864b03aa289c2e89273083623b406a820f1ba50a7625d92b084e72de4980424984e6092400b4273846a060c58287b5131e396c4c38bff006e1e6c6098a2100b23df44ef827d0e1a199c3978fb7016642c46e08d1909f5092601b879b03062c1411a87b5130e2ffc2bf898f1cb626146418c130efa02b457f850f04922bc468484f50e5e4c4a124c0372602288431c8b78815b00dc056930080b300dc3f1829f0616060c5828235006e1ed44c3805904922b4c1df879d190e0c6c4c78e5b130a320c4c6894f260228843e79009216209cc14e8b78861b00dc9808b7914410a7e1df8037046a060c5828c1d0f6a0a544c8882b131e396c4c6894f26023df43ea87cf0f32277c3b487591dc62bfc58181af0d721ca4add931b0b56168c24c88c507ca288a124c037260228841f5830b030600dc02c93011efa0924578869f09a1092601b8183160a08d43da898709160efc60e82950f3a321c18d898f1cb6261464193010f360922134c6490b42144c4a442499006203c32485a10efa13e435e4059806e4c047be8387144100de0c18b05006e2ab45838c3703062c1401b8aad06aa2c1c1868b010e462c0c14f8ac100b21fa440589df0c42187c1248269130a31bc5f6936f0e5e43241ee84990b5640343a7873315fe0cde3318ce700e24b5438582eb00621e4436d91c2861b00dc5568b0703062c1402c89df06aa1ed44c28bed21920eda17ec4fd129908ee1ee90c90c96418c1ff85ab100208ea154c3051d5e2dd433290612b024e9c1a6403783062c1401b8a7f06c22f5401b8a7f03c6060c582836100b2277c5f690c905520f7458387b5131e26446378e5b105632343bf85ab05833b04875849885531fc402c403785522a5c0c18b051aca261c6168369053e2b04180830b026a00da154c369053e2b04180830b00b2060c5828b07046a1ed44c3898d130a30b44a78bed1906432401b80fd0fe20f546278ef305fa2bc201bcb070fbe00dc3f3429f80b2060c582829f069e0d7c54b916303062c143d88183160a35bc95682a8853f060c582916500b10a264fa8571186a03ca12ecc4f12f2048431c85be84871b4c121405980b2060c582825d14fe375c4c78e5b058100b63cf8673005909765848183160a0974359838a84bb2c2414f828904b90a7e3968b0684bb2c2402c8ae3053e060c58287b1130e2644415830d066e18c42ab87a31176097455689df079210245db8a3f07122b041f58c4e87930f546274337861a01640c18b0515c61ec44c8882b130a320c4c38bff053e09745568b0911ba0bc419b423789f6266c4298236866f060c5828fb713be02b41b48aff066e2bc40558c4f042a0f544bc94190812101c5db850f03b607841578a12866f02b457f8183160a3edc4ef8bb3066e0f241ea912b068d0f262038bb7247212642d5928f055e506219bc1db066e1022186c235160d0a7e02c825d006e2c1a144c655071509865ff857f0b0e155c0768855052e162201bc12b03062c1457189df046a3cd43da83c10786261c5ff872d09f6214c01b857f1e5a161a01bcaad025608d40c18b050e461ed44c38261152e0dcc1e089df07861cb427d88530932263c72d8bff1606) (ReplayFast.packedGroup 6 0x416206ac013006d0316014801080a301441c14053875e2d92028c0c500a2041c02980110fbe01be01480150b4e31044d08e5b1aaa29ea028c053018a014493c812d0aca014493c80c50fe5014606a8053018a0144037812d86d6076204ac60b1cea136c0f18a8480df004400980370c1600542d387d5018a36bc04a40518022035402880150b4e1f5402980c50032051476e9353204a37ec03789af006e396c4fe89c1083903560968051818a0354406836b00a2067c02c4051802a169c00883af01aa0064406805300a205141b5815b135230b43738d2118822f8430280372762024c9288a3d296e113a0adc0151b06169a0a2c0c5003200542d38053140a360c0088037018a006400a85a716b626c441589af1cb626ac672860b12f615647418ec7046229e206ac809002600dc02980110c1600542d387d520a20ebc4d08e211cb6078c06a8a84812b41444ce89a119ca396c06a897b161a3a0c56c4053802a0ddc04a8be51cd2174c080814500a6095c19880fb296e33ca0a2c1010ba60ddc7348be5002a002425c91e1065a4c5c2cd409586ee0254706826e812b051400a85a7002600dc06280110fbe00a45728acf188226746728e8315c21de404a86e702b505260f08a56828b052400c80c51f2a00542d386fb028a00420a4c019018a281400a85a7002205f40a2c7df21e504c652186090bd504b62e28c92818b0314008812d028a38ea096c149040a1b8402981a30262328c0964131828a08143708131002108163bc814506d6371c614812d10190526882801100520314570836b1371031600a85a70b3a099c10280110fbe00a40a28ae9075e31044d089a31cb620ac6ce8acf20ba03140a4897680ff1ea403f4205828a0814137c1090039081600980c584ce05141b5859d018a0814406924484cf099c33182ff1459099e7c38420824705c409142478db20cd20ecc2ff13ea2d2c916419f8b8a2f1a0a4c6e106de362c3bb805102921fe46ad4137802a365a08fc013006e00542d3811f155e2a040f180110c16454208fc11f155629f40f18013002a169c0088a6522a1047e00a85a7002600dc3f0811f08c204dc53a8bb1002104de009803703c6136c008411f802a169c3f08aa714f20ea40f193a5002104162e281051192043402c8109002a169c54e8a8515b22acc28a8863022f021400841098e46004204ac0290b3a00542d38a93020e2b3c79a86c3188226744d089a310ca23bc72d882b021229ec022930903b2045a02cc0110052014c00a85a7012a2a4c0838acf1e6a31044ce8865115e269c55481a306d6016453d810d0a29025604a856500221fcc000409580220054af380952376004c01b880917c2309c4ce83710c762194464810d023d025600a85a7012a3ac46134095802a169c008808510c60dc431d84331192043404a8a991502145456a4095802200542d3871917e63b644be88091d0101be1ed806f01290356324864b0a7e0f32052c41509e223f2031c3091bee20b2020c4e913b214142cc4015860a0054020801300320e0c7b487f50c4e4cac031817b002209ec40691cb0f9e0e8c7ec83d5074e486c6b58ff522b1010618280a507d603541b78e8d068e01047cc8c2f018f01cc0ce89d4808300dc00880a500820fac18280d506de0d1c08680151ed2032cae69645171e0e9c06387231039031e3e987e7133a031c4d040d5802a03ec09b80a507d60c1406a819f035607f48de8c43185e0e94162822916ea3e620cfc3eb060a0a2c5c7819f185e0d34162822916ea0a020fec1ab07a504de00a80a5060a0e0c7b483eb01f642040fe8b750fe62f5c09b8ec90b32173c8178eed0452395c49540a5814a00420fec0fb0ba6376a0a1cc6b0931032e1828f692b01029601b80190fb20054065880d0c163f6485281e3014a4d4c3258933126224bc6728c2d17da3eb468287f1021a33448ac40a5802a0c1405280cb101a3f640008f690aca171481095830742324c37884731c2604dc1f48642819700040528015060a3da40a180cb1cae091c225915d0a0e3a1c31e848503fa0e741cf827d2b9a3b0a0fec3e907ce07f2123c0cb002a050c04387a7060a3da405282cd048e2c2c2c88137020a142428283e907ce18f424281fc848f050c16680cb1cae005404387a7060a3da405285c50ba618f42428051048e166485a8bd71bba0e8c1f480170e121c141c54247802a174c2e28077060a3da428485050b16091c06c826706de1f043df82c284cf0c14916834724961b9c95f83990f121c3a123c3bb007a37740fec75b0a62005a065c0150286021c3d383051ed2006405280370fb2091c13782cd146a0e1c2e9805103fa1664302862b033e06ac06c839f021a0f5406587f083fb00541828f6901f253a403c922d04f60ba437381fd04cd0e1e00a8a35060a3da41b787c10f7e148c2a482a101aa09ec1d180c90b310b3600a8e8f0b9e1b941b8936b108a1f0a137c0150286021c3d383051ed2113caa38e8f26d2173c689936b026e0fa41f3875b002e1514261879325de09bc1754247802a0c147b480a5120a3a1c37c4143802a0dac7478143002a0c147b480a50f4e024c3f982cd170218f4242921b070e00f4123875b09b20e2e2a18530870f0c146218343872203620a1c0870029047e5468a750a2a2a9a065c9ab135e031e6728e5b1f5a)) (q (ReplayFast.packedGroup 6 0x1f3c14f80c504da178490d84df06be291c0d985090102529202bc01304da015c90d84df0136291a02bc0c5002609b41848ddd0aea041c06c88df071e0fa402b4107802609b46ee803d002e026c42540c5802609b418480c509ca1c0c38383a51d5228e2072c013053e2ae412d9194818b03142ba8602818b001c009826d06120394399879b0a5e15d4523860526560b8c1d2839f04fa0e9c7c78cc90d4e036406d80c50f9e2bbc7ac8c1301e604161b08a8a81cb09ec8e582cf0e221e9c16d860280d7139c2b9806b0c01033e009826d0bee05ec333870b002609b40bd86670bee05e499f801304da05ec33385f702e614b4072409b80d6004c136817b000e004c136806b0612181459185751b822a2410f80f5018901ae009826d0cce139c035817908a201ac2f980cf0c0a001c5918ff10f6226146418b1f15f615cc3cd8ded0b422b7422b8255088e3efa035c007019e2bec2b984e70cce1814009826d0f361e645918c1b020a026c0e881c5039e2bb41828dc1073e2a2459e843108ae168466c8b6d1152036c1a7835f131e0544550806b009a025a082cc1b1c8259ea067c4e70cce033c60d94df1f1d033e2738667002609b40b9817908a2001c58f801309ce199c1368b2716463fc43d8898d129e033c072c2550a1653f403c40cf88ae11f44c58b10818b001c5768b2301b61e6c609808d01e602561b08a88811b001c5918355156d020600393010c6a4b4a03ac007164634d457d406f9b5a35ba035c00719ce2c441828b2301320fa404d8179048a2bb41cf91cb039e3e3c2ba8a4902da2bec87680790a1614240358b6d22520d3c48f834b1fc2253c10a870b0e661a32035c0070aea18d422b954f04aa020425f80d9029a176a02cc27d07ce55d2028cffd1b51012e0038b2304561df4544836115f627cc00980370ab23ff43da8dc1130a263c4c8860d0c12181c6418c7b1cb620ac0a585a51dce3cdc327810f08ae010c5888d0908ca0a742a082931202240c48385ab0d56214441a8661043609ac424804b05ea03c2021c75f13c900a67eb850b0282024490d9316803b261c4c88c2d10563c346008d508033159418280d902f605d400b83e7069a089c32192430b7500562af823480233c2c01b4007818a010c02880150b4e0074008800715522b9417983a9144a033c7a889272b6d001e021801902460064008801d00a200542d38aaf0752001c54081e306a600a49b4807515a900a6ada8c9128d5001e02185650052344c03780070de10066008801d008600a400a801900b2571c0358d1306e201bc0cf86f080d7014455780150b4e0444a444059808600a4512808d009e094461185650b8a198c5ba8e9708fa14ec1a085bc802300740148051002a2c34574808d0022573c00c4011808600a400a801302e2300c5cf847f08fa049c008896702fe2f049c2401d808600a433e8059091615c400e806b000e04241ba8ae880eb010c2458571000e00a41ba400786de04842e68b3b202a001c3e3406b803a0dbc02180510ae200a400a85a70032067c3ed8ae915521cec88a81bf14f5007602c848b0cfa010c0288029021200740828ae880b300a402c801100d64da4714406b80a200540088029292a004c01b860b00d6457c037c0431a2606842578e0280d700a40848ad880b300a477a80108087014400a85a700b202541798043020e00dc31887e100de03145708075159e01ac762407595ca00542d38107006e1f842308a1b1ba101be02c8043020e18c401b8095002a169c0378a7d15c21c7c1a9812c80df00542d38095075201640218107006e1f8431882f30052031457489d715ca29ec50d81e306a605843d2887b113a1ac445a882b129e24cc18d95bb0e4e0392021c059018a01bc0148075012a047c02c80c515c201bc56789d700522ba403a809500a200542d380190dfe360c4d589ad135e23bc4b88e5b13e243d488380430d8e1c948718a0280df025402c80150b4e4484037803700260064062911514f501be2f080590fbe448402c806f002104b61798a7d01d20ea4602409580b201440628aa880b300a4028805926d20234096813115562acc55386bb0a7e025400c90a31b61025602880291556004c01b8095002104c60148051002a169c3d78109003a2a149878131053e004c63c41318fb60f6c7fa412d80b202340148051161a2abc02c93690f5e04b40468ad5026214fc08f829e826300542d387db1502571c872412d805217bc3908ad50a7e203408fc0150b4e004c01b913d0021045e0af81308223045c4664059823e00a4028801314820042014c11100b200a42948011002600dc305837100dd044602c802910121b649b1902120ae091a014c0150b4e014409c8019002200a400a85a700a204440a28aa882230164046c0511f1901660968059026e023400c8051002a0044af385a70faa0e849b485c502b6272c5578a75154e2aac52d83db03c633a423089a9135e136c3d1855d015e30b445d8e5b02220ee40de8389201228ea0adc0150b4e05160429658826f016408fc051026d01660969363101201642e2811e80b32024096936316ae1b9c02c811f80a23f6408f412d802200a40288aa9020e1f7c00a85a71882267445787af21e60a7c03780150b4e0044042891b020e00a409685cd0baa0d6a096c809002200a400a85a70f9a) (q (ReplayFast.packedGroup 6 0x26144c788db187e320c72d85e50bda2744039900b0c1a06dc861814302c901a6003803300e21d642b586630026335441186db1f1608442388da513b24bbc1848069100e340472b850111822d7c0e2824d049628b426285db01e63c820adc7590066198c084856b007e004c01b80c30d5e2e3c1d3860b1861030e06186a2806715ac26387590cc61c34009815b17c60b1403b92ef20761abc36e816102da1ec44c3818d05fe28b4019418d990e52f40becc2d002605f401b416d800e004c5918ac91f46038460a8c4082c31a7c2b892a5100d056e003856b0cc6004c01b8823181249ec66684270a4a1abc240816116462b247d18adb153e31044ce8911115e2dfc4d38aeb02b62ad20b0c013006e05843d88987185a05b40bed5e717c105b6009830312421f7c6208abd1576391c0964161802600dc5658add15424ab44c38bff190e03dc4d38ab702b70c0c490405380a62a1a0a8c00716462b249ad8a86829b2bec56e92af1e6d04de34f87fd1e5104c60838d6e825b1b2c737411f80525042088c29d0c91041e396811881cb0adc3aa4033807e004c01b87df0f62261c5ff8c2d11b600cc2f2855318822bb2070c007002600dc57c8559007e2c8c7d185e48163001c3ac8013006e2b6c01f8b231f4602c45bc901715922bac1d787e70aa6267448882a50afd02c60038e81164600fc3f489ef0d3e1ff414182a7189e2a7c55a8f790fce38841a880b1133a07840ed88cd126222bc80486490a6a16ac2d18499118a0ec41f28e0a81af0db4374804d04f1031e0038ab51646004c7d18a8703c64542058c007002600fc6168fa30fcd01ce00980370d3e01aa00dc3eb060a004c039809901620d341628227073a0e94447819d003502c6039809d07d6004c17682c916f202c4ac081210ae23abc2d98425018a0d640009554816301cc009809d07d60bb416482bb16f101ce182801307d602c403940c5800e519a058cf9901620632039c3eb060a004c1a68073044a3e640628b59111e031c00d40c5860a0fac1a3834d0496093c06b94030d3e0a1c062863681af0c141f5834d044a2de400080cf819e2c42039c30507d60d3403987ad04521a4c332869d20c22de49968521118250fa039c30507d60d34114830507d6004c7cc80d700e60a041ce819d01c101ce182801300e6038600d823f1daa2de2062c5210f2502c67cc828100e630ba03ec013006e00fc3da898519063eb45558a65186d01be0098037007e2bb43ef919a807f00fc7bd40638f4e199c0ba806280d30c240584057800e1ec4591403f80de038401f8057006e1f4c98080690ed22c4403e8ee307de033c0038057260200dc3e983a700d21da45888b230eb216bc35c8ee3035e27cc3f092ff0f361e6408e812715122bec062898d130a26444a78c8310562eccadd85ab03be0774934403f800e015c01b87d3260201a43b48b1116461d642d786b900fa1ccc1a781f9042a00fc96f40e180ae00dc3e9930100d21da4588807d1dc60fbc1cf81c7019f001c3998b23068e0d341a792d680df015c182807c80d3001c02b80370fa62c8c03786670e16109c03486af0d663b6c5884069800e015c01b87d316461ec40038987190e033c02b930100fa01bc333870d04fa1a7c38585270c6e137421380370fa62c8c3ce806901c22c4435183051e960e9c90d880f156e0d5436e91f7063103860678057260201f403786670e1a09f434f8069006e1f4c38585270c6e0fbc353867d000e0c141a680e1101e012c114406f800e01bc0678057006e1f4c591807d26021e6c184926d0d3e2bec072856b0e162c443d38d6f130a320c2d2810d01b20fac5c783470646237a072c057260201f4067806f0612041c01b87d324da1a7c57d87090a4e276427486370d4e141469783ef1e96044408f8985190603940038b23006e3cdc22b83090d460d1c127880f1cae0da455086db06462a242ee87df1bd5047e0038057006e1f4c59187b11ade031495693391fe22c441a7809f15b9044603e8e3f2601041e93683a50e1e0fbc632406f800e033c02b80370fa62c8c03e93010f36057408487a70cce198c0648b110d6601bc31c869f04fa1c3c26380410fbe1ec4a0585e680df001c02b80370fa62c8c03e81090cc62c443338afb020e1e6c03785a482130de43864107819e072c31b805700fa0c2408680cf2602027429385210ad61c3c1cc880301cb001c1a3834d0452093c125937c819f015c139807c818b001c01b87d30f6a2c8a04dc0070ddd00ae003880f0055020602e896a80d73eb457d4057802609b402b817b00ae033c8be4057802609b418280810026015c03587cf053e15cc273860104b6306c333826d0f361e641d2839f04fa2cf47c784310e16529457e84570e661d5c74f8b128103015c2b984e70c02306c33382e31401015e009826d0612015c2ba8b870136004c136830900ae0e8c13d8575170e4cac302839f19ae1e6c3e7829f294a2bbc3be825b0f6239e44c3898f0882110c5ff8e5b0b021cbc06d80d9039a005c287931280af001c062801304da015c3e780812436137c5238509286a202ca5286630d290206009826d061202045c2884b1bba005c0e881cf149502062ba801300ae1f3c13680c501020e9c184879d03fa039413d80db0e1e036427294330be1020600980570f9e0a7cae1801300ae) (ReplayFast.packedGroup 6 0x253c6418e5b194a01a457d8b1115da01bc55090411e6e2ed406e900f21860d7c232831480d34cec3d88987190232944c78e5b0fbe01a40518ae480d34cec3ef803f18620e9c3d889871902329405e88db137a195492082f10bca131c385870f0cce597c19780f3018d0106019801d0eb2004c01b86f70082199c2b4955b0e16131c213805300d6182c0098a65006e1df44f98b11026e1acc034804b0dd22592035c03f002600dc0358afb16221564a068d6e80d700fc61b806b1cc22aba035c03f002600dc3598d6f130e32046528e610179014e00386670e16138c263803f002600dc5918b0f15f203840b68fa30caa156449488d90212369444e89a105e2491a020c007003a00cc00980370efa0104029806b01222c8c7d18151205e0fac1149064812300fc00980370dee4cec6b78987131e320446d818d1cb632941be80b3012202f457d91f70c9619542ac85e50bd219ec0f080a4817b261c6168d0515564c440834091802600dc37b8a65012201a2035c053002600dc019801d008201ac0648007007e2c8c7bc8a871f462d92035c00700a6004c01b8033003a010401f875900d62c8c57c8f79156a3e8c32a85590fce2674672889d1d060bcc56d82d906da1ba402685d104f22de2035c013006e00cc00e80411ade2614641806b14ca024409b8fad009a1744086817f06da3fb2048c0130c1600da03ec60b156d01ae0298013006e00cc00e80410eb20244374804d0ba201f407a806a80fb1e9c79c870b089613a428e93f080d717440268013006e16542cb844b0c561b040d2834f02a6043403e806a812300fc09b8c3715563a0c5534053802600dc019801d008200fc3be830300a602f4072810101f603f40a080910d660e9c0fd87b1130e32040998c31026f553c0a641338c0a16642198bdc81cb004c01b801d006601043be8053017a0326063860b0095031e01f9555018e370453e40c79b82270c32a8130817b001c181803f16462be47d180bd150e078c710809306ce343a05ec00701fa050456d83a71e663a0a029c007002600dc0208577007e014c5918af9153e3e8c00389ef01661564396872f0186126463580bd08ca3cdc48d8ce5185a236c4998c410bd257640b240bd89f6238435b8559027a1b5410b907b088a02f48608ea51769030e1e181e11c4102f609e84fb053a23843248445027e24ca029c013006e010437b933b0f62261c6408ca500a629943058068815b1194072953c80d31ec44c28c83176a15644c8882b131a253c61f803f154218343048f371f5a19541af8465248202fc18a81bb176e2532029d33b0f62261c6408ca5131e396c4c28c83131a253c61f88db002600dc020803f00a62bec550864b0ab23cdc5d98fad2bb219241af81e10bca17a423280bd09de0c52029d33b060600fc61883a700a6056c04980ad065d014e18188ca8083001c01f8b0f13c62c44579860b0ab230dc6e08aaf15020c0c0208a99267635946188987130a1cbc39683c311b6320c24c81190bd2430c4694041800e2c3c07e814115aa0e9c3658c30803b01a4020801d00661df402940c1976e030204ecb110c165a8a029c013006e1bdc029809d0fbe02c41b380c3130e1ec43da8d6f0d960d840c440c38fbe00fc6168579188219543b18abc81632c4457686b30aa604b43d88add131e053c72d813280a708ac01f8013006e014c4f98acb16222adc17983a90d6619541aa91950f66261c4c88c871176237432f882b246634ac2a985610402157c35588991146213c15882d703c6058a029c013006e05f44c3860b1bae4ab461b8a75029e2a9a020c007003a004c5918fa3008201a456480c700a602c2034c01d0eb22de402c869e8083001c0098b231f46007401b8041159231044ce891100d22b6c5bf8aeb013b1594009836705fe3da4ac0809301b20d1c19581c9281101a60038b231f46014e0038ac91882268472d814f198501060038759060206e40098b231f4600fc5bc8013006e1a7c09b827d24da0e9c387815d0fce131c60a85ea803b001c019803f0eb2004c01b801d013a15c4034805304fa2f4c386870f074e1ea433384c709d249b403b8e5702ba0324107804128261f7c1a785eb1252236463789a108aa1f9c5914053800e01a4009803301860544627803f02b62c8c0298ac882b700fc99d8dc12c9e2a246cc8a7682a3001c01f8151156a2adc552933b1f5236620a8c00702863c344ce88af18de05443bd8ac882a34ceca304143800e2c8c5658fdf1541030e0038013006e030c3058b2315962a847ef8ab68187001c00987df0c0a00742b8803305fe3da40f280930b861664379875c80d30fc400ec7590d3e201c00e8979000e00cc3ac84730a4a147c379870f0f260a64537401d8eb21a7c5bc869f0eb2201c0198013006e15c42e08339067e00743ef819b124100761ea810d02420ce419f80c32c9e115400e933b007e050c0348c311595050eb278455130e30b46a8898f18f60e9c19581e32ba1030e0038a9f150e0d740a84069807e593c3d88d9913223ff446a40338eb200cc03880690d3e2de2034c0070eb200cc33181090ad6131c01f8013171e0e9c0348b231f46038460a87e680d31d64019856b00d2461460480710cc6030c36e8b79042a1abc1be84c7007e004c01b815b13e62bec56e8aa10f6215641af8987131a))))) (q (q (q (ReplayFast.packedGroup 6 0x68497480f515662cac8518b2d1c563c5c1b287db021a054c55291410695068618386e326ee055c6158b50802706945538fa9069e004c55783070dc62dcc77940138022004c50f836114ea06945538aab031e0d3c33e80f515662cb44c389851906169408681a1069106960088aab031e0692008c36114ea3ea41a781210ae2053c55381af25d21afc0db82150442004439981b3264606f4182817f129e2a94345845703724dfc1ed95c280233ea40db8221154e0d8453a8011264605fc0df8ab91f42201a0dfcfa906c229d4553834f024215c40d792e9036e00440de894f26460c1455282150d7e0f6c6b481b915622f4472541bd931a07da008cfa9042a0d3c1b08a75024215c40d792e90d7e0f5419e81b908ae07dc4c68985129e2fb43448653002252ec55c8ab107d629c2008cc4d002106e67d48221069e04842b881af25d21704a038f8f03ee570c5f78036836f0d3c7d4836114ea04842b881af25d22a9c0c6834b060a05fc0d981b705de07dc4c28bed14b60fc49ef41b787aa05fc553834f1f520d8453a81210ae206bc97486bf08ae11e45e889792b864b2c7258ab083670f541a78fa906c229d40908571035e4ba435f873305c6170422b852d03ee2fa44bc89850f32305cae141af844a4ddc1a587a902fe11f49e382e30b8106961a781a5155e06bc4c292ac835f16747d4834f17da320c0d785a10b4a115c086834b26ee0c140bf839314b61dcc9f741af9f520d3c3cd8a1f0026570c52d8df10fe106962ce81f71de226140868bed19060d2c68483d50f36287c3f88b6a831f3ea410a822525d2063c55386bf08c21ec44c68985129e51620c7cfa9044a4ba410a836114ea03d45598b2b165a063c4c695c3129e428c25a8e2a831f16740098a1f006e3ea4112836114ea03d4559804d25d20d3c5968987130a263c5ff8c831cb63eb408681a1068e0fcc89885d11552181c6c7818f0c950686009803705e20c1455287e12622237208ec35506c229d408e834f27b60d2c0d292e906aa0fa452d89ab18de0684974835506c229d407a8b2d156506961aa836114ea04747d4834f044a4ddc9ed8305060e296c55388271355068e3018036833f1afc0fb8461130a320c64e90df0e9e1d4419440f5811a067c00e95c301ea17440d240f58346067c00e95c301ea49820d2ce5f155103d60cf801d2b86023401f8fa9009a1ba41a7814f04f2397c5b387f115521ccc1ea83f707fa03d4710866700fa346c01b41a39bea4ba20abc225060e316c13292a31de503d60bf834f2c8a055c07a8d78834307dc553419f80020232092c6dd13ca32f421587a90249066e2e0851f19c6120a0c6c12106da0d220c4c6b90d0905f601f8b1f017a38ac5884007800e43620bbc007061d05b6003820282cb001c1cd4163800e05da0aec00728c9054e003849c82a3001c3474141800e0e1209fc00709a104ce0038f788263001c8464111800e50f2083c00720c903b60038a6081cb001c54f40e1800e27ba06ec007162d03260038b1c818f001c40540bd800e2c8a05dc007101d02a60038ada814b001c57c40a3800e2ad2050c007150d01ae0038b0e80d3001c37a4053800e1bca020c007165100ce003803316460074405803f000e2bac30d801d053e1bdc3be90f305b2010486487ed0fe225fc39983d500a6022c03389690ea61cb400390f305b20c143f883d512fe432406189ef09320f043f38e21133a26840f183fd111a396c543864902424c8c62783c7069a2a7c55a86c3042a08ea029c00719a6418c58789310cc630b468287e7156a0e9c0848c628083001c575861b018627bc4d589a9135e02ec4a08911111a30b472d80371a0a1f9c6aa864b0c922ad41e08a8703aa100429984f9097609844188679086619d41528275096e3c3c2e584bd153e1e5c07982591e9900ce0038b2315d6186c00e829f13de00fc3be8af90aa2030c87982d9006600dc02983c1008213b426f84992af62c3c85388bf00cf43244bf85aa80a7154430d87e71c4226744cb81e303b624446728bed18b216042d290dd12fe04ba020c0070c3627bc7bc83c12d1e0f543f889c9135626bc4888e5b258613d4324848d0a260a72019c5510c36007414f86f70efa02ec86487f1006622cc4cb892f1c021f9a019c007003a0a7c05d855113de0e0200ec0070dee1df400980370eb200fc019801d00821f7c029806b13de2c8c5878af915d601a46e580c30e5a10cc0338d9e80d71fa44de80130fbe00fc01b809100d62bec5888aed026e012c6b786e9009a0c9a048c02713c6275c4ed86b3210901ae0358ae515c2286c098406f853a3992035cc371b82282c49889870c9619243da84010fce26744cb80a11222235c427941d0bca23dc27a8415206d01a600380130fbe00fc01b877d13de2c8c5878af915d61cb40618dcb15b61ba4033941d087601a4499893119ca236c5da872f01520382034c00713de19246aa8533150e282c026891b12ea12fa033c90d17fe320c4988bb50c921cbc14e4053800e1fa44de80130fbe00fc01b86f700d227bc5918b0f15f2014c5758a9f0e5a19540618dcb0d6e18b4397849909f6510c63588f710a602cc033890d17fe320c4988bb30221019e0038aeb00ce5074076843b1aaa446c4ff4069802600dc3f4933b0f62261c4c68985131e32045ff88db187e) (ReplayFast.packedGroup 6 0x942092c0930b31006617f85c31ed2024cac1958108e6006406c81250b750a467b48dbe85170d7c9028a8e85130d7c551428785fe4202076c21501da1ad4a2442838caa1cf45ef427d8fb2403212fc44704bd09e6123801284e3090405e42698f52199c6a6424982f6091611f837a81931c8c06442378442188489a41fd8cc61dac0fe42278e164b5411d807883fb091c38541fb8ab21f644f4897f219a486485488e683b7006c56541cb91be03620dcc17b04a106ce261852d24ad05de0bf81772bf506a603981a8833308b4757418b82f600da0c0cbed18b2019a0b0d3af195e0894704859f037256020adc24b048a005a0a6c2ff06d2313c13081211dca0a2209dc61d172904960e58180800f03740358007089a34ea08bc1e103b6284a08ac0a3069e0d4409280e4819f000457d80011c720354067810d16222c6400d811715da181c06a800100362b2c58c871d0e3627cc01f85590f6242144c3843b0229045e06a8a6b1b12040415181fb262a04dca2085d10315045646d88dd23360be40af40cf8002033c086c6b31621033e00087b1130e32046528a890f62263c72d8985190626344a789870efa03547d68f37021e2c6438d871d16221fdc24c85591d06119c2328271124a1d2435581f325bd02c6058943f01763a02058c04b04de0bfc3be801d0002006c0628b1913e62b2c58886b30e3a1c6c0588577021a1a7c06790170eca57e4544880715ba0d841ea8ffd0f72294c4c6898f13220eb401d894f18f620ac2c488a1081a2154078804505c21d2415592de821b09bc025801d00020314058857716321c6c38e8b1113e6006c3be80d5054e0fc4130939b15123ff45738aa1149e263c0ad8c7b1cb618340868589042a2154a0c8a5f0e8e2492058c01d00360bfc06a8aed016225e40678c4f0c0e4e6c0ad40b181aa2bb42a98b110d66007400d8acb13e62c6401f8e390a1e015c303898d130a263c92080b11cf2253c67b8e5b05f62a84a158278819f1a7c4bc8017100e049c067410d81562a241b082ff01aa0fc49cd834d1542043428a813b15ba036c6f5859d0c0a181c57685c316a903362178a9d0dae2b62039c9790ee605c408a404b84fa09bc039804b187250fa025cc8507aa25e465b8cb50a5614843b980d5018a50fc0008795008606dc56e82eb031e012c3d882a1130e29ac5ff80f680e709f400d803f04de035403989790ff6033408b80c5287e00040cc81b316322b2c4f983cf15f62b7438e871b031e2b9c0a684290f62156422c82fb05f2261c35588db1a7e126208bc3f112f211fc0b086ac819b1fec3fe897907aa1e9c059804b08fe0332025c001151227cc00d8acb163250fc062803f01aa2bec2ac804b1a62063c6be824919ee2612059c66505fe0da4b22937700fd01ce13e801b007e09bc17f80d5275e06a40fe8665018a50fc000818f15ce02cc3d9877d0ebe2c645658afb13e61c7438d8987130a263c403855911b6320c67b8e5b057634fc03985a104d2045c032810d08c642dc483834706d201420d4c1712372201c96d81a9002d07f613793af04fa006c01f82ff01aa0a0c10a8227287e1d7c40381fd018a00040c78b1915962bec55089f3079e1c7438d855915ce1ecc4c3898517fe236c14392411a7e33dc0958d8905f608dc57642878f66263c72d8c7b15f615644f98a8916c2370414384fb0c0e3e2c4298a5f15b90a1e22b8b5f068e0d3c41441fda75e0bfc0fd828703fa1a8c22b8b5f068e0d3c3d680fb00020a020fec6db000207f2143d3af05fe0da458a81b323ce1abc062800115ce2c645508add029a51042478c2083fb07f4544428385fe1eb47cb912485032bec05e8b6d15d909f600e80bb0941044e289855908d6239447488f910be044c86185e90bce1f7427784d284f310ec8208a2e84e7333c0ed81e10c8904be0f1812e84df540400e915884db19749479428829314fc3c1826d08be0522136c53f0522472424d849509fa49d466741498a7e193c8058148813f1b6c17f8349068a07d4332809f200d09ae00e800084cf1b2c1d542658dba08941ab426181560b2c627425b86ce388a0f6c6b703d901563e98054841700fc105400385ea000a061c621018507d619c81f484b3178431542578bc2190a0c0c5e1030109562f0863c806f180401b42518bfa00da0bdc17b006d093e3138036849b18a401b417382e600da0bcc179006d092e3198036848f139401b42458c5e00da11fc4e7006d08ee26f8036846b15d401b42318ada00da116c567006d088601f8f40843f00fc3f3421b807e341210bc023141d084630889fe82331f4c08c40218042250a0f6c00f03d9083e3e98bb084172fc405e4003800627e209bc137017905360a680bc840b1f5c37e42038c1643ca07bc5e101ed038e3ec80e282db00fc0b641fda09e02f2048c09101c107d619f81f483ef008c519416982fe05a202dc05b140d07963ec90c883bb009c21c41d9804e266a0eac0250415073e03b829a838f52ac14f41bf8cce1bb20dec6e31ae106e633293c6836f1d8466d41b38ec233520d7c6e91301054e1b68152834b096c14f41a19fe202f20c7d339017906367c8829e82af260c0704153824215c40d7411d809a1b8c0ab40f5a64608b40c640138bf600da008c3551f520d3c1b08a7500222aac0c7811d034a2a9c02680132b86)) (q (ReplayFast.packedGroup 6 0x19ac3da89c702ce046454a411b8f66041e4c38c2d0c16086a075c021163e063c8fb87b3130e26344c2898f1322320464388db187e2fb472d882b01d603a49ba807c81d700fc27e84ff09e619ec3cf85e481d32a840c7871d176e274458c83d5042a198c3ab891d1e5e041a03ec9f3129a081424c405b832a065c190402582321ed2010cab70e462adc55980210d9a084c546402195662adc1098ab90cfa46ec0108005045a2adcabb8000804300fc3d9898517da43244c78e5b156e01f413e8c4d0e3230cc4bf808107f6432a002c0210222001457680211de9001600880050042456401287b50d8a261c2c68c2d04350016008803f0042068402b898517da261c58f89f322b2001406a81df2949001601f912d0aa60012023c03f05190086010802d80660312010c011007e00b45548aed00422b3c9568987010a2af461682210e5e26145f68c8718de1b2c4eb93e1003a2bbc39684bb02da182c3f290c926de41f41ee86a9046a3ab4abb8ae4805b0044010805b0f6a261c616802d0c36086a016c03f0f6a26344788987190e2ffc4f98add13321b2c174912d008e099c7db82c30f4219640d881f6804b1ed44c38bff190e1cbc0168c81004a0a02016c7a10059016e01f826f156e272c55c8aa70c361ed43658441025a261c4c68985131e051c000872f0e5a30cc3cf85570aaa2ffc4a78bed1cb6364c2c39063032627ec09e8aaf19ce2a32010c011007e00845768aa913ae1ed49f08987130a31bc00e8c2d17da2bbc397872d044212ec0b6860b21924dbc1ee83230d52334c5724021807e0cc43da89870042035400e855300020f3c46e801b01d500863da8987190e30b45ff8331004203a439781d900022f14016805a81d300fc3da898517da261c6438bff13e62c9c588966321920ba41044021807e1ed44c38c87185a2ffc19880210e5e00040b382db01d200b41409337034a563c91340e98f6a261c5ff816705b630b43d0805b850249f40d240218cfa1ed44c78c7b130e321c5ff8331091627cc074802100b608ac08d8935151103a64f987b5131e396c4c38bff130a122c3be87a10f463edc14781671c5e0bbc54486cd01d10a3e01f8b2719062fb457d8a5112fe39dc0974281807e0a543da41d9807e1ed44c38c2d1dc21cbc5ff87a10f460bd417b82cd03b21accafe857e81d70bcca4d402d8f3e196c016405b807e2c9c3da898519062fb44c3952f15f62944140897f237e237473b90cd0832016c34c402d8cb201ec0164021807e1ed44c38c87178a263461f8bff031e2a848fb912d057e0c642bd8de5215642cc07586591f6e234c010828f03ed0bbe01f87a30f421ed44c38c8717fe320401282cd05de2c62198c26f156e397c55c432f86a60282196c03f0ea25ac2166c03f19022ffc616912d11ba1cbc77082cc837700fc85081bb1de10ca62ad855d0577019424c88e30d56111415d43278c2202440dc42c3807e0b0a14ac987225a00fc3978b690e5a126440f924105ee07644ab88b8837306e43d841d591720a540ea4219807e1ed44c28c8317da433410c417f848a05fa191c7570cc63e2c238817f82fe08d45ba41b99416261a009c013047e06e2177d62105dd0c763a5900c86370c1c3d8422984c208a405543138462056c13cc27904a205e400b425f845a097a188c30908e234a215ac5531e9100163038727000900b60fb831d0cda00b2089c5530fc233dc5ff857f087616045d78c8311b604b482081130caa24e415a411395e63cdc7d696171536044a183c6070aa61f644c38985131e051c5ff88db17da22cc72d82f90afe17944bf8ca7082a25ca0b4c1690c6d082632a86b30f6a26145f689871902334c89683070cd22054141820919d5055e5db85ab109e1ed44c38bff02ae1acc3ff849911e659dc796403b9b0259dc01d430f83c20eb420443078caa1acc3da898517da261c669912d248220e435441ed83da07fc6c942f98c321faa074c98f18f6261c6438bff01d2099c49a42ef86221c745ff8657225a0bba178c23105da09840ad42ef903e237417b81d90b060c4ca20412fa19223741e380bf025e193a176c0ab02420854a1285c085d34134b104025804e008c012925f13950b8e40c865085b7311c4ed41df8d8a1c9c5ff90c72192315c89686a9102a20e4b104163a17e077c15c8162859f0bcc1d491991a550b3617b81d9286e19ea165c6b315e50b2636e8030806b154c3ec87b51c56261c4c28b6d11b62fb473b90c90fe2431c01a42c78d5e3cac02042c58cc61b8c1128307105d087627e84ff1b3d07ce0f9821c806b01740068034858732045ff88dd286e2e82142d3af195e0734163408181021d4a0dcc23503710a0e17a83e283530074062414982921cfc29f872505060b0a0b8c225181101ce2b281a902e201cc0bf880708fa0a12161c1170c9d0aee10088b8856b0aa444142aba016333c393828302921cfc08b42a983c21834325404f9786381c23b907f278a049c69482572b02013c9e0425f847e097a006c00d082e211a0b1c2b502c50a9e3bf8498854b1fdc24c42a39d5e0aa433283e707d256049d685c08543199c5154249847600dc0d3c24902f21d6a08ec36d023906760d3819d0b32457401b429b852616620f7c165037a01020eac1ef03a90a664c2899117da20ac6bf8a771b062a2a149c037207a) (q (ReplayFast.packedGroup 6 0x35435987b30caa0074034898716321c7464381db1a56080400a4003801a000c9cf803f001a000c02087b3130e3204652898517da26344a79159294a334c864800b2ada4032005cc2d0e5e08844fd4003801a00142bb877d00162c445578b13000630445888c2d010a086c56186050c1603ac000400b801a001435987b3130e32046168ca500162c9c55c80850436517456686050c16069c116803704a208fc1238309005e056c00b86a703a2072a017c987164e02146ee8acc801700fc35987b3130a2fb44c6894f00162adc39790c90ac6011a005c03f0d661ecc4c28bed131a253c1968cd31906261c6438c810efa016c86486a9005e002c57d80751a76156c2ae804f0f0d00be01f86b30f6626145f6898d129e0cb466990c90b56227c35489090cd226444158987190e320402f8061077a078416b820721820c6439882830826337a005c03f0d661ecc4c28bed131a253c1968cd321921aa442889911056261c6438577001648cc01782f722921dfa005c03f0d661ecc4c28bed131a253c1968cd321921aa44288987190e15dc25d96770246002c077806c824700fc54486b30f6626145f6898d129e0cb432a8cd30d522144334898f130e15dc09187a32c720afc88081d6824700fc25d88dd05ee0a0c0ee8e0309e6115c43b405b8efa048c01f86b30f66261c64383c5186601cc103805a82471acc3d9872f130a2fb44c6894f18de011c1ef936e8213056c12381a281d70c4c0d38ddc800700fc4f18af30f6a261c4c2898f18de321c5f68e5b1d821cb4397897f093203ac3d189890402000c18c81090d9624943f29062821300fc3d187b5130e321c6378ec10e5e1cb424c898904020c643cf854b12d226145f6897f131e396c194871907a21f9441f40eb807e320c5f690cd072d03a65888d3b163101d601f865511ba46fc17b80748183093c1244075807e2c9c4f98afb00ea433441d40b796222cdc1358b1080fb08ac039c03f0d661ecc4c28bed131a253c196872d0e5e26444158073036a0f7c92a857d018101ce01f86b319a60cb4023808b078622944408c32809f195435989f305ea080403681b1063219ec0c982fc805700fc3d9898517da038c24c83c31c9d00962af88a2801b009439180251666263461f877d001a013c015406980fa2c62027c005287e15ac3318769168205c4039918480571df41378aa123ee1c5458c86630ed2050c364821518121a9403484751b4a00aa012c00d009e02dc074814113d60354000872d0cd61da4163802515ed03a6135800c816f013c006826f0f66261c0428001003a198c3b48ac70e1a0424015838f171d013e006826f163e00741e7804e80fb261443c81da809f2c7c00e804f0cee12b40ed404f963e00740ed87b3130a2c7c00e8b1901aa21e42ac812315f5003603e93c900fa1c8c00640218eda1c2a006c03f000a0034116807d00422ccc4c38985190e22ec5f68e910dee315c86390c90116226cabb803f1596559c167400d80fa1c8c01f807d0efa00144f981a1166609f45978987130a263c3998f1b0e862fb46418e5b163200340278add1bda327c30681b50c89013e3318b40801b236c4f98139001a09cc56e400d81f619f4245804f007e31342ac800d1e6d01f603e80b7164203ac59340b7807e03a4002807d045a008405b8b1f077e049c0a087b3186631bc302916526de2b1c00083d5044a0c140fe8071069a0c4c3538278824f2c7c371943f0cc625543998cbc823707f469c40b781d2084c05b40f98622097c3ab8663045a06dc1138109049a094407c86a701b102de074807d004202dc063811b15ba1b2c956898517da05b405b86dd044a049c67082650f220b9c00b4127860a05e4093824b07d207040e9416d807e1fc480683d5044a339c182873308d23bcc1a689e506da4b947cc411b807e122c6258985131e339c1828bed1cb62c6486487f10fda0f543a588d11de624041b68050816f00fc5659567016d03a601f807d004203a40b28b1f13d655e454e87b3040e0efc4c3898518660004397872d190e320c302805b00e2471c18c84fb062622e41418ebd15ed03a606380e90063000433187570e1a1c2c15986db238649bc01840e9807e008406381391596063c3d98985131e396c182811b15ba2fb44bf87ed21922644415898d187e47dc4f9867d01d205b4040818309fe418a0b6c03f0f6626145f6897f0fda43244c78e5b130e321c18e87ab00b6252208dc03f17da1fb439987f107aa001436d878f0f2214cc45b82e50c92193c30281e71ff903ae002822d0002198c3ab82451d2d01f6075807d164e084c590407d8f6a01f40758021130e26146378c2d010a2fb46418213007e1cbc2eb89eb158e4dbc0f28f750e5a0f541ee807109761aa411283050a1e0d3400b87ed024e146c1d94107807e320c5f6855913d23164866897f0101003600681fa80fb03ac01080050f6a00fc063816d0d962b7458f867d130a2fb408381e50fda01f407d87330236013e0278afa82db2c7c36e87b304fa26144c7873317da396c3c781071b063134299807d15960f547328f5d06da2a2203ec4ff00f9046e4c285591c2222ca083c71d19ce2c6203ec991105626145f68b1f045601f41de819105ae227c6738205163103ae01080eb164e2a8c083910881d7008407580010e5a046c0b286cd219e) (ReplayFast.packedGroup 6 0x2b40c8401581322b3401d801481470bec355401580062c4c35987b3130e30b43978e8b09fe26444158985190626344a788bb0c0a0ebc57e89f701460ee4af9822d0016126442c801520862a2c86f927308c22b7a00acc6b07ae1aa42338bb3198a16a43d189891f9e005204cc0992b8e1ed44c28bed0049026635987b3130a2fb44c6894f130e32043978ca5036a011c1e18621032900560f880148077016401d809916222b2c5938aed0d661ec44c2899117da20ac6b3902300d2559c1878156813300ec074933b08aa261c6408c2d194a342c04c898701f31cbc4c78e5b130a2fb44c6894f102601a407ac0f92b962522074c03b04561ed44c38c2d1a161acc61687231a163204652807301332b3443f8e8a80eb1acc589403b80ea27cc5888acb164e1acc3d9898d130a26444a78bed105601a419690230d52026406b803b1511026659387b3130a2fb404680e880eb000c04c933b08aa261c637898d129e26145f6898f1cb6035c0768e8b000218141d782ff0aca01d4029829907aa0f6c7b494a52b0204943ae929681db32046528ac3159a29dc196872f00d206d40f180dd8b56077a06bc2290005028e305819481330004046c00306ce0bfc2b28f690f5a024c134958104b6317c06c407580060ebc2e1859d032a18145aa9035088e024a02cc30b0005013609381b10431004605d8066800f185430b849902be001a001c011000500de30d81b6800f22540a4400380060442002cb2f05a9000e0018005000e000c046800504263ea2003c1150eae0312002c003000a007413783550189001600880050142028c1a98002800b04ac0268011014a01ac14f80a301c202f400180050aee195403a80a90d6a11843968007253a1ccc1a8813301ca083c0a280c305b2016401b89ab115e33946f0872f1a1233142c484990f4615744c481eb10aa0c3201bc02507aa00da03ac005014a0a7c05180e1017a000c24585d106a203940d780d7028a0b640f38075135230b410d86050c1608b413c40758caa000c3be81b52b3e009403486a90cd20f541fe803703ee182c2ac899d132e268403a88d71cb60a0c027864d0992077203bcafb16222b740dd819e809b00440518003000a0cbc14f834f0242405c2e38e030a5603d412b8099038a07440ac81551a8240141a58fe11e8e013407f8305045602a45e8825901da01dc97d80dc81eb405c701852b053e171c09080bd069e092c0ad83512262039402680f51f7231fc62e895b05b10046008800281f330b41dc9023008d007e1f4801e81d7056c15140c980d22ffc57d952f14a244a4a8c805f05f219fc0974085849a01e2006c17501b1000e00180bd001a0322033cea7150636940c2813e801b000c0d48003022200340638003017a0a7c051800500ce03ac4d48c2d010a057410d82d901ba182c05380f881d70014001829f018e003407580678efa02f409980a301c215dc03586b700ce26ac4d489b1115e30b4415872f0e5a08840fb85890cee228442a831906420b5c17b9148806f03ec18280c1034e237c8e5839f00f206ac13c8037047e091c0b4406780d602f40998117014500360638003017a04cc14f80a301c2001400680a500ce01ac0b389a9185a02140ae821b05b2037430580f98cc61d5c03880f90061059e03580c7053e03ae05e8b671b061ccc16c83370189019e32a8067135626a44d88de1185a20acb3281f7063e1aa41ee8751251e4c1a006c0c70006028c00680eb1352059a075c0bd010a03aa0b3c003018e003414f8d8301d70b64053c0c502ce01c63ab866300e21c2c05391c305910036001829f00d6003406280bd0266028c0fd89a9185a086c302860b01d507ee14f8117817a0384033c72d0e5e06d4034959f00be019c08b86a90e6612640fb8237134614cc415846c83ef1cbc39682210975003605e87190019079e38c80dc807f00fc18e412f807e04ba0c0c03f0301078601f90a080cf00fc03340c3807e030a0efc03f0581077601f83c6828f00fc0a340d3807e034a0edc03f1c41076601f8cf683af00fc10b41d3807e48da0e5c03f2199070601f827e836f00fc61841b5807e43220d8c03f218d069601f8e76832f00fc9204195807e30ca0c9c03f12fd02be01f80ae832300fc49c4187807e41420c1c03f19d105c601f925482db00fc8064149807e0ac20a1c03f18ad04e601f9336824f00fc7f34123807e3162077c03f245102de01f90a6811700fc8314075807e2272036c03f10f901a601f8cd280c300fc646405f807e1fb202dc03f0fdd013e01f85e4805f00fc1c44025807e1fc200ac03f0719003601f80a3017a038416c8085129626a4669832d2046022c354889b007e0ed4179872f00160884310899717ea0dfc5e5818712c1002e39782ac8007003400180b7007e000c13780d5001a00142bb86b30caa002c3d98987131a26144c78c8112e223c44a78c831cb6329400a8b1f0e4e50fc05d81491d024d4c1548f370ab2119446e82f70e4a0aea00ac6b3001a002c3d98987190232940018001007e035435987b3130e30b432a898d129e182c39687232b321f9c08c83a715ee0c1419d87331dc60ccc96f400b800600743be86550d6609bc06a800d0f66261c4c689911902321c4a7882b194a000458c80690e3a1e8c00583bd03c209b418c840f040e080401282e08017)))) (q (q (ReplayFast.packedGroup 6 0x26001809501fa182c245822b0efa04ac0038097029e0024048832714160b2c48d89a900ea0ad462689e9039642a415c86b30d31025604a800301de2b74956898d129e1b2c593812b000e025c092c07705e22c42077c00301fa2bb4593877d000e025c0a78b110d6635bc0f08987130a263c1ee8bed1906396c064409780060dcc36e8f5d195e02cc0fa4095800602540038097022e1ec44c3898d17fe253c0778a1508a60bc411c40ef81de000208bc00306e6001c18086af05a23d7411280b31cb903be67382d1008708d400ac0150085034616887b1130e3204652898517da26344a78acf14362b943978b35036a030c4fd40978006040407d8a6b243603041278599052611240bd4095800603f4374848b04561df40a7809f035e08d40048095012e1acc11c4097818e025c00040cf8d6657f204bc003000e069c04b8c6307d202ae00b875b01a1025e0018007074e486c2a3800704921e3c30287331fd1025602c812b0f62261c6408bff185a329404a8afd10fe26f40e9872f01de363c03d84fb0172346204ac0150002010e0018007034e318c1ea81e0802b000c3d88987185a001c1d3921b036e314430282488013275c577815515ca1ec40398985131e07843968bed1cb60ff41ef83dd03ba193a003c0070156005406a80090282025a004c003000e02ac00a80d503de025a003c009012a001a004c009008605940038037002a035404bce6d0289010e003814d0013005406a80090086033c04b898717fe30b40a28132819f000c00482ff01f63624535811f296e4c5c0988eed0095010e004801501aa007402180cf05a21ec44c38bff000204ca067c6710005010e0018015003a002417f80fb1b1229ac08f94b7262e04c4227841f0086033a004c003002a03540de811703de1ec44c38985131e30b472d814500122c7a08bc003002a045c0de812482ab1acc57241539cf2009c0dc414d802a007457340ab84d6005600380ab002a00dc1af90f6802b001c00a80ab02430d846b54015800602ac00a8153023a4ebc0a083d50f6226145f6812115964444593412182b20002055c0030156001c1a7801501f200dc144964f05fe04d41af809881f3000c17f86dd013e08949d78caf1c1239740e6823d01664b8a055c00305fe0054003834f01ea593c80282611c123b942b88121186a02aa07ac161000503b61af8a92813b0d84540403786be2a8200ac007002a00dc14440999cbe2a4a01bc00726760a2a00ac01516222c9cab386b303c1005600a8099000600dc003809d05a203f4051c3610d662a0204ec0030f62261c4c68985131e31bc616894f17da396c05193b314d5005601b80ed000e0274168814f06c2005204ec7b1130e26344c2898f190230b44a78bed1cb6329404e950d0e5e329c19680f481db000c01b82ff000e047c1b08a8b040629da01bc14d006e026604c80750d66514a04cc7b1130e30b4685950d0f62261c5ff809901f100de0a6800702aa0d845408a7714f60ebc35980368147001c1b080ed01462a2a0aac0030462053c1308c4f0242056c1fa85c103922f440d1414d800e05341b08a811516567453b414d800603ec07e8a6b1b1252dc98b820d033a01e208fc11f0005045655183631515043e39681188147408c61683b91502270c0348262802b2a04545889114f5001e003810f0029001e0038b2722ca2b2a045c74d00b502062c49624809b154410c4007800e0002025c2870005001e003804b02821ecc4c38c2d028a0132003c115003a013437b804b02aa433c3d98987130a22ec641808113ee2b3456f8afd1d160ebc2ac872f03b242dc30b86150932028c0034081809601340aa90cf0f661df437b80150cfa263c72d898517da31344f482b90c1606d40458080822b000c00e801519ce053402590cf0f66261c616804d0d060452026c15701aa012c0a087b3130e30b44c28bed17fe0054331815d022602640af8acd158e2af455f947f0e5e01320afd153009605049ac4113845a044a0aec003046239820acc2850005055e00a875702fd03ce06380308157000c62780ab14aa03cca8d415599ce0052085c00302161d5c331870b0e1a09148c2830304ee024c1118a1117c5042e11881128097016400a804b0216422c391810b22ca2c8209fc00306ce0b12097c7230b19044e0e18002821f0164025409f800608941b3809e8217016400a804b018e005408587b5130e30b449686db0cc61d5c67391710f222874175410b818e005400080030db61d5c81d84710f1e03ec04984a7093e165a00ac13f002a04bc565811315122c4458f86b90f7203544c78e5b130a320c4f980b115f615647d68f37055211940ec810f021502c602c80b0822704fc588812f163e1ae44f9801501aa2ce44c3898d130a263c4b888f1129e396c00482ab15b9002656580d500122bb4303811702250026001810101fa0024a95414993d606e457441458c16061a09fc12f002a035402094b30f66261c6168a28825f005402c80b1025d04ce07b8adc825f000c092c01d019d045e12e8002822b182c6a840ff837229ea074caed164e0c6c3a2827c81330b6c4eb403b9cc2000a00ac01516222b2c59386b326b1005601d8099162627dc57e8acd0caa1acc3d98e8b131a26144a78c8309fe1c8c38c872f002a26f457781d90c4a2ecc005849912c6) (ReplayFast.packedGroup 6 0x8ac3be803900b2000c3d889871902329446d8c2d17fe001c1be82b50c224a1494480ff024e0f042bf80df09fa075c0328589001e23fc439821080b308ac0118003002e1ec44c38c81194a1df401c898f1cb626146418bff046a00544de8b1315162bf4082887f22061cbc03d812d176601ba00bc00300b204843d98987190232944c28bed131a253c6168bff1ad6008c780800700fe010c00f8fb9002e143c03386110aa64a248a39103052e454c27e81e5093200140d885aa80cf010c7dc807f003e005c2b88055062605cc0bd8fbb037d00e6001803914f5016602c877d004608ac001800700fe010c3d8898719022ffc6168ca501fe00e4942928901b60e9c048403995de00e45724059800e069c02ac23100fe010c00f8ddd0212005a009c22d00fe010c0a9809102be004c06880931e9601e42248f850c6d008e391802280971df40038043009607e41f58653042a026c39981888047000401180d5003a27ac586872d0caa02c402a8af680230074008403986c201ca011c0230002000c01c8037013a1cb432a8361138629f402ac1190f6100e601180010dee1ecc4c2803900aa015e57981071625015601187b3131a253c4c28c830072261c6408ca5185a000400386f70aee08ac001837d00fa2bf454585590e5e1cb432a8055176a052c036896902c602b40b8800b09f6016435488e1088a118415b4039800200de00380358aca01fc0218eaf0196199c0af834701260d0a011c0010456000c0048b0d22a604844f58072801308b4003800300fe040c06081a701d601e41cf80d1049a06b2001c009000606840048003163e27cc003837d00462bb401c80670aa62c9c02b803715421ecc59782df130a26445f6882b036207942d588830c2648f409683d5006a051457d40578006001c0048067164e05f40f0804987aa03b201cc0030012008c5768b1f13e604ac06a8b2700ae00dc55087b305be26344c28c3f17da06c401c8afb2a5e06940da86690b5620cc4419585088219e40248242807300e400380830e2d015e00180d5164e00240118aed163e27cc115807715f654bc02b898d130a253c5f681a5036a06c433485ab110a220cac289990cde047403689b5162207cc96f407781aa00e40018009000e01fc041900516220f541054023800e00e4004807f016a019c0748003164e04ac003807f023e03f4011807680cf006c1f581351dc6026a002c2631619000e0028003010e025c05982b50c16002400380bb00ce529403f81650f6206dc4c283a7011d02ce003800301660024066c11b287d02ce1f48134812f00e4004800700fe40141ea83eb1c5e529406681e0810f000c004800701da047408b83d507d60784a5240238166021a001c003001202ec003802300cf0fac29c8e3f026a3902011c009294a001472f8f00800b025c003814f01d60e9c05a800901fa03ec08b943f036e18143058599047611240c54003801202ec0038169000600140338000800b182c00480410256529478082410f6207840618149036e051c01183dd07ee1cac0024003801201043d8898d129e08c40ac815b00062cda0b4c00700fe047c06b4009800e00240b3c01d0035000e176800280b301640ea40198032000a0b0c2910005057e134800282bb5044001415984c2000a059c0b3000500a6014800282af0c5c0014153ad52000a07ec0fd0005053e53580028127024c001414d9b12000a0a2cc4f000503c602c80f0826b12940014133a9c2000a098c1cf000504969398002820759cc0014101ad56000a07bd5bf000503be7eb800281db4ebc00140eba436000a074c9f5000503460818002816b040400140918656000a03fc301000501d61e5800280870d9c001403986d2000a004c00900722a840c780372212261c4c6898517fe253c03f804315ba03dc5938bed036a2bb456e8c830256001c03a80832a5e2bec52882670246064c05a4083800608c413080ea80eb000c593812b0249010e001803900fe2bb40048037154244244c78e5b130a320c5f6898d129e261c593818f0efa001c0218b1101d20bc4acf80c8808f2b940f2804680574cec308861513ae2a4c0768ae50e5e070401540438106000a01cc0090256001c0638039219e010c03f860b00ea00040488aee812b01c40004043801200e4867807f0f62261c6408bff185a263461f898f1cb6010c0958aa305120252021d0cf008501fe0048096807300243be812b000e122c03f89f7031a2a8c0e38289130e26344c7872d19022ffc61688db187e396c04a803901a2182c57e872f0c921564154804f0a220a7204ac72d13ee21fc577872f032a049c0058499106209d433c81ff103e39e203fc009012a01fa023c3c3008d0346001810110e23f5c2258259272e2eb204ac003000e025c04a80838db602cc04140958c1604ac99d80750129025e0018369000e0c0409a407f8012000c0038369012e1abc99d807f0107020c1f484a4812f001c01c80438086000204ac7b1130e3204652898517da26344a78ae5036a1cbc06180468073000c080822d0ba249cc2cb824d049e111c03c817b039d00260018009164e02541b9812b000e025c56e86cb00720f547ae8c4f00ed025e00480ee812301c40684009801202540958007012e045c048860b00ea034457740918006045c53583a70c1606da03ac55302a5)) (q (ReplayFast.packedGroup 6 0x304042822d018203ac009400d80060014007860b001200cc2b2800b0022003405081e3018e01fc0658f69012603640ba816f0eb6006402981db0f220e9c09985928023000c0058009006a00ca007c003005a000c005800f0189003606b8003001601fc08f802c8017000c00282d900120a7c03580330016039400694b101410036002800300d6039435b82d9053e080c116800907b602d401290f3135618144a081250b32457421985df0299002e0018007000a08ac16c829f018e0f6c1d786550efa002c05081e3011a029401290f3018626bc4d884ff0e5e12ec72d882b1142240c327840b0a660b4c170879701120abc357929d0a81002e0018005000e0b6414f820307b60ebc07e80a90e5a002c052802508c2060c06189a9015e1e8c3978081117600ba005c00301fa057407786050052457490781508013000c062400780060382002c0bd0007001400381a10006001c002818f0d96027c56e4007801200140b2826b00020024002818d000e1b3404c4009800200240028141027e000a004c00119ce000a003c02b00070014020800b04d6000c00587b5130e2ffc002800902aa033c0008007059619d46cf4007800a4cec1688041018e0014357800700fe010c00f8fb90155002e086800480130014020826b00120002001c0050006028a004c0050082002499d82d1006e0b2c2ac800702061abc03f804301f6031c12a800b01ee0244068809300f2111c15084dd0a8e14343cb858b04a606ca005c0050d5e000c003807f01d601d4225854703d21e3c3ad83e900c6002c049803d0019002e00380eb074e1374218850d0e22115c3028395231e087a002c01b287e000c0028a8900162bb43d8898f1cb62614641801501aa001c00882710c0e2a6c57d401b800e059c00ac005164e002c57680031512375c4c28bed002a2c6400e898f1cb60d844f98ffd036a00fc38e801a803b0f74045401b8d5220643254015800a2c9c0058aed00062a246eb898517da005458f8007132220ac4c78e5b06c227cc03f8ffd1dd2006c331801d07aa01245509001074e0e7c1ce817902d6008200ec1b1028606d4354805b081a0b743c082e2803705f459340158efa001c37b800500162bb40018a891bae26145f68b27060e069c00a8b11004a0f545bb80eb047655ea00ac005164e002c57680031512375c4c78e5b130a2fb47fe8061036a1bdc18389911056320c4c6894f130e2ffc1b089f3000e195419680c90b560174354859d11d2015455081ed107204ec7db82a68017002ca1f802b000a002c00a80d51622195458f800315120d84599898f1cb62614641898d129e30fc4f980072cee006c008804b15f62a842ac8f3705523eb40a58bb508ca065c05f83148037002ca1f4015963e000c5448361166626145f68b27136a017a005c0070016006c002800b16320054593871d000a000c54483610f6626145f681e5131e396c4f98ffd1d4643ac46882a4802b0054002800b0f62263c72d8003000e3ff43258605002d00560058007002a006c001800515120d8459394e704f90056002800b00062a2406a8b2729ce0d840b6400b80560024002801d164e1df42bb800315122c441b087b3131a26144c7894f17da31ec72d832d00d2038c427890100162a845448ffd0fee014402280f080172c44004877d0006001c028848b006a04da002c001002a008c00280d50dee002a00ac26b000b000400a80230dee002c00a8023000e0014066817907d22ddc1d3812f036d008e0118000805704a40034023800e01fc4b68004802b00540004017845a00ec0ab866502f60a6a00ac005002a001c06380950cc61b6c15e401599ce0012004c0070012009a002c00501621ec44c38c81194a005406a872d0e462c3432a811915ed00561358005800a0002005c0171e010016001800b000a1ec44c38985131e26446378c8117da396c4158ca52c9e000c6b594a503c606d43bf806101ba567c0d88b0c80171bdc0028003004600e400a82b500161ec400b898513ae29ec5728a9315c21cb401580d28017000c0028aef154627dc5898a8b022a2bf430894a1109a442432a84430876039c06f898d130a04f461f894f190608cc5d48bb500161aa200ac0050006593c22a8987190232944c78e5b130a320c4c6894f187e30b45ff8235004600e400a8aef15462c4c5458afd10fe511442681270caa12c4aec9677027210ec05c83148073008c37b80050006593c22a8987131a2614640894f17da329401c802b032a0a5c00b804715dd00ae0158cec807308c40028003004600545518a8b10fe37aa00ac0150047001c0118005004e1bdc3be80032c9e11544c28057000a000cb278455130e3204652898f1cb6182c4bd8655021d009e03f822d0182069c07595432cbe0582011c005018e001c007856500fe032c7b4817701b205bc0ba80190eb6014c3c7819b0a42095a007c56500fe03040d380eb064a550c189827b01090016000800501aa1bdc00780178aa61844003837d0f6206dc73c898707860f040138bff11b64a1427e80650b1223fc439804f082a0842007c023000a007477a40058002008c0018017001e4d4c0908f010c363c043d88987185a2ffc0e98551190232944c28bed131a253c0db9153043a0a5c0da8123121e013400287431ec1003e01180170f62261c6408ca50dee) (q (ReplayFast.packedGroup 3 0x76c396892f0782060424c40118226066400b81570cca093c126817b026201e2007c003001a031c0538008801b001400480f30012010c07a80f88003000c0d480050002031c01880088003000c00480fd018e000403880c48003000c00280fd00120b641d7800d135230b40008be102150036001829f1b060b62004c00303520022005c0031aaa0282004c003001a00240358003053e1df40018005000e02942ac872d0c1602dc061800b07ba1d44acf822f030626bc1e0829d1ff5002e0028559016e182c3968005000e1cbc4a48499030224ba004c003005a000c0058009004e0312004c00b001a08b402181010012) (ReplayFast.packedGroup 1 0x400181108003000c01680030352000c0028007001a0a7c00080a10012078c00780a50186004430585590016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h47 h48 h50 h54 h58 h59 h64 h81 h91 h114 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3258 u123 123) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u50 Z854 50),Z3942,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1599 32),(R Z2327 u125 125)⟩,⟨⟨(R u7 Z293 7),Z3491,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4026,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1794,Z2613⟩,⟨⟨Z463,Z3689,Z463,Z463⟩,⟨(R u121 Z1249 121),Z4135,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1935 70),Z2726⟩,⟨⟨(R Z630 u69 69),Z3841,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1433,(R (R Z2140 u44 44) u58 58),Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z929 91),Z3962,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1673 65),(R u48 Z2345 48)⟩,⟨⟨Z315,Z3546,Z315,Z315⟩,⟨(R u70 Z1097 70),(R Z4046 u126 126),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2639⟩,⟨⟨(R u91 Z510 91),Z3722,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R Z1295 u58 58),Z4164,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1993 71),(R u54 Z2762 54)⟩,⟨⟨(R u70 Z670 70),Z3878,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z3982,Z976,Z976⟩,(R u50 Z1707 50),(R Z2431 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3598,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,Z2656⟩,⟨⟨(R Z553 u44 44),Z3778,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1362 91),Z2034,Z2814⟩,⟨⟨(R u71 Z717 71),Z3902,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),(R Z2222 u123 123),Z3098⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3432,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4006,Z1000,Z1000⟩,Z1754,(R u57 Z2503 57)⟩,⟨⟨Z428,Z3635,Z428,Z428⟩,⟨Z1186,Z4113,Z1186,Z1186⟩,Z1889,Z2682⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,(R u32 Z1394 32),(R u57 Z2083 57),Z2838⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3922,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1549,Z2276,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3295,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u50 Z863 50),Z3946,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2331 48)⟩,⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),(R Z4030 u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,(R Z2618 u59 59)⟩,⟨⟨Z472,Z3701,Z472,Z472⟩,⟨(R u121 Z1261 121),Z4139,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1946 70),Z2745⟩,⟨⟨(R u6 Z641 6),Z3860,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1451,Z2154,Z2894⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z947 u81 81),Z3970,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u65 Z1681 65),Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3559,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4052,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1832,(R Z2644 u123 123)⟩,⟨⟨Z522,Z3737,Z522,Z522⟩,(R Z1317 u122 122),(R u71 Z2000 71),(R u54 Z2767 54)⟩,⟨⟨(R u70 Z677 70),Z3882,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1482 32),(R (R (R Z2195 u44 44) u47 47) u59 59),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z163,Z3386,Z163,Z163⟩,⟨Z981,Z3988,Z981,Z981⟩,Z1724,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1857,(R u50 Z2660 50)⟩,⟨⟨Z562,Z3784,Z562,Z562⟩,(R (R u91 Z1372 91) u123 123),(R Z2059 u112 112),Z2819⟩,⟨⟨(R u71 Z726 71),Z3906,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2257,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3437,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,Z1768,(R (R Z2537 u81 81) u114 114)⟩,⟨⟨Z437,Z3651,Z437,Z437⟩,⟨Z1202,Z4119,Z1202,Z1202⟩,(R Z1900 u69 69),Z2692⟩,⟨⟨Z607,Z3824,Z607,Z607⟩,(R u91 Z1404 91),(R u121 Z2098 121),Z2843⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3930,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u91 Z1572 91),(R Z2299 u47 47),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z895 u81 81) u114 114),Z3952,(R (R Z895 u81 81) u114 114),(R (R Z895 u81 81) u114 114)⟩,Z1640,Z2335⟩,⟨⟨(R u71 Z303 71),Z3514,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4036,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1811,Z2623⟩,⟨⟨Z481,Z3710,Z481,Z481⟩,⟨Z1275,(R Z4156 u126 126),Z1275,Z1275⟩,(R u7 Z1962 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3864,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R Z2164 u122 122),(R Z2907 u118 118)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z962,Z3974,Z962,Z962⟩,Z1687,Z2420⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3568,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1836,(R u50 Z2648 50)⟩,⟨⟨Z530,Z3759,Z530,Z530⟩,(R Z1321 u122 122),Z2005,(R u54 Z2777 54)⟩,⟨⟨(R u7 Z688 7),Z3886,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,Z2200,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z189,Z3413,Z189,Z189⟩,⟨Z987,Z3994,Z987,Z987⟩,(R Z1743 u114 114),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z408 65),Z3617,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,Z4103,Z1158,Z1158⟩,(R Z1874 u5 5),Z2664⟩,⟨⟨Z574,Z3791,Z574,Z574⟩,(R u32 Z1386 32),(R u57 Z2067 57),Z2824⟩,⟨⟨(R u71 Z732 71),Z3912,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1531 u96 96) u126 126),Z2264,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3445,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z4014,Z1022,Z1022⟩,Z1775,(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨Z446,Z3656,Z446,Z446⟩,⟨Z1216,Z4123,Z1216,Z1216⟩,(R u6 Z1912 6),(R Z2696 u114 114)⟩,⟨⟨Z613,Z3829,Z613,Z613⟩,(R u91 Z1411 91),(R u121 Z2106 121),Z2847⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1578 91),Z2304,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3958,Z905,Z905⟩,(R u1 Z1656 1),(R u48 Z2340 48)⟩,⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4042,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1823 u44 44),Z2630⟩,⟨⟨(R u91 Z503 91),Z3716,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1291 u58 58),(R Z4160 u126 126),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨Z656,Z3874,Z656,Z656⟩,Z1468,(R Z2168 u122 122),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z3978,Z972,Z972⟩,(R u50 Z1699 50),Z2425⟩,⟨⟨(R u1 Z376 1),Z3589,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1841,Z2652⟩,⟨⟨(R Z549 u44 44),Z3763,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u91 Z1354 91),(R u48 Z2022 48),Z2810⟩,⟨⟨(R u7 Z700 7),Z3898,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,(R Z2217 u123 123),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3424,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z3998,Z994,Z994⟩,Z1748,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z417,Z3621,Z417,Z417⟩,⟨(R u32 Z1172 32),Z4109,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1881,Z2678⟩,⟨⟨Z578,Z3811,Z578,Z578⟩,Z1390,(R u57 Z2076 57),Z2834⟩,⟨⟨(R u48 Z746 48),Z3918,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1537 32),(R Z2271 u112 112),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3467,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,Z1783,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨Z454,Z3663,Z454,Z454⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2703 54)⟩,⟨⟨Z622,Z3835,Z622,Z622⟩,Z1421,Z2124,Z2857⟩,⟨⟨Z814,Z3938,Z814,Z814⟩,(R u32 Z1589 32),Z2317,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3259 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3943,Z856,Z856⟩,(R u32 Z1601 32),(R Z2328 u125 125)⟩,⟨⟨(R u7 Z294 7),Z3500,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4027,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1795,(R Z2615 u59 59)⟩,⟨⟨Z466,Z3690,Z466,Z466⟩,⟨(R u121 Z1252 121),Z4136,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),Z2738⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,Z1434,(R (R Z2141 u44 44) u58 58),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3967,Z931,Z931⟩,(R u65 Z1675 65),Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3547,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,(R Z2641 u123 123)⟩,⟨⟨(R u91 Z512 91),Z3724,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1307,(R Z4165 u126 126),Z1307,Z1307⟩,(R u71 Z1994 71),(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨(R u70 Z673 70),Z3879,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),(R (R Z2192 u44 44) u47 47),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z977,Z3983,Z977,Z977⟩,(R u50 Z1710 50),(R Z2432 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3602,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,Z2657⟩,⟨⟨Z556,Z3780,Z556,Z556⟩,(R u91 Z1365 91),Z2040,Z2815⟩,⟨⟨(R u71 Z720 71),Z3903,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),Z2251,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3433,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4007,Z1001,Z1001⟩,Z1757,(R u121 Z2525 121)⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,⟨Z1190,Z4114,Z1190,Z1190⟩,Z1890,Z2683⟩,⟨⟨Z599,Z3820,Z599,Z599⟩,Z1395,Z2086,Z2839⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3927,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1550,Z2283,(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3313 u96 96) u112 112) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3947,Z866,Z866⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2332 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4031,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1799,(R Z2619 u59 59)⟩,⟨⟨Z473,Z3703,Z473,Z473⟩,⟨Z1269,Z4153,Z1269,Z1269⟩,(R u70 Z1949 70),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3861,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1452,Z2156,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3971,Z951,Z951⟩,(R u65 Z1682 65),(R (R Z2379 u112 112) u126 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3563,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,(R Z2645 u123 123)⟩,⟨⟨Z527,Z3739,Z527,Z527⟩,(R Z1318 u122 122),(R u71 Z2002 71),(R u54 Z2768 54)⟩,⟨⟨(R u70 Z679 70),Z3883,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),(R (R Z2196 u47 47) u59 59),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z164,Z3388,Z164,Z164⟩,⟨Z982,Z3991,Z982,Z982⟩,Z1730,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z402 65),Z3614,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),(R Z4088 u126 126),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,(R u50 Z2661 50)⟩,⟨⟨Z563,Z3786,Z563,Z563⟩,(R (R u91 Z1373 91) u123 123),(R Z2061 u112 112),Z2820⟩,⟨⟨(R u71 Z727 71),Z3907,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2258,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3439,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1005,(R Z4011 u126 126),Z1005,Z1005⟩,Z1769,(R u54 (R u50 Z2542 50) 54)⟩,⟨⟨Z440,Z3652,Z440,Z440⟩,⟨(R Z1210 u96 96),Z4120,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1901 u69 69),Z2693⟩,⟨⟨Z609,Z3825,Z609,Z609⟩,(R u91 Z1405 91),(R u121 Z2100 121),Z2844⟩,⟨⟨(R u1 Z795 1),Z3931,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1573 91),(R Z2300 u47 47),Z3226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z896 u81 81) u114 114),Z3955,(R (R Z896 u81 81) u114 114),(R (R Z896 u81 81) u114 114)⟩,(R u1 Z1644 1),Z2336⟩,⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4037,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1812,Z2624⟩,⟨⟨(R Z495 u27 27),Z3712,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1277,Z4157,Z1277,Z1277⟩,(R u7 Z1965 7),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,Z2165,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z963,(R Z3975 u126 126),Z963,Z963⟩,Z1693,Z2421⟩,⟨⟨Z368,Z3569,Z368,Z368⟩,⟨(R u7 Z1126 7),Z4059,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1837,(R u50 Z2649 50)⟩,⟨⟨Z532,Z3760,Z532,Z532⟩,(R u91 Z1349 91),Z2011,Z2806⟩,⟨⟨(R u7 Z691 7),Z3895,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2203,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3415,Z190,Z190⟩,⟨Z989,Z3995,Z989,Z989⟩,(R Z1744 u114 114),Z2488⟩,⟨⟨(R u65 Z409 65),Z3618,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1163,Z4104,Z1163,Z1163⟩,(R Z1875 u5 5),Z2665⟩,⟨⟨Z575,Z3792,Z575,Z575⟩,(R u32 Z1387 32),(R u57 Z2070 57),Z2829⟩,⟨⟨Z735,Z3915,Z735,Z735⟩,(R (R Z1533 u96 96) u126 126),Z2265,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4015,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1777,(R u50 Z2551 50)⟩,⟨⟨Z450,Z3658,Z450,Z450⟩,⟨(R u57 Z1223 57),Z4126,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u54 (R u6 Z1915 6) 54),(R Z2697 u114 114)⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,Z1415,(R u121 Z2107 121),Z2849⟩,⟨⟨(R u1 Z806 1),(R Z3935 u126 126),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1579 91),Z2306,(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3959,Z911,Z911⟩,(R u1 Z1659 1),(R u48 Z2341 48)⟩,⟨⟨(R u71 Z312 71),Z3524,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1824 u44 44),Z2632⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,⟨(R Z1292 u58 58),Z4161,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R Z2169 u122 122),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z3979,Z973,Z973⟩,(R u50 Z1701 50),Z2427⟩,⟨⟨(R u1 Z377 1),Z3591,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1132,Z4078,Z1132,Z1132⟩,Z1846,Z2653⟩,⟨⟨(R Z550 u44 44),Z3764,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1356 91),Z2023,Z2811⟩,⟨⟨(R u7 Z703 7),Z3899,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1492 32),(R Z2219 u123 123),Z3095⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3425,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z995,Z4003,Z995,Z995⟩,Z1749,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z421,Z3623,Z421,Z421⟩,⟨(R u32 Z1174 32),Z4110,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1883,Z2679⟩,⟨⟨Z579,Z3813,Z579,Z579⟩,Z1391,(R u57 Z2078 57),Z2835⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3919,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1538 32),(R Z2272 u112 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3477,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z4021,Z1039,Z1039⟩,Z1784,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z457,Z3665,Z457,Z457⟩,⟨(R u57 Z1235 57),(R Z4130 u126 126),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1923 6),(R u54 Z2707 54)⟩,⟨⟨Z625,Z3837,Z625,Z625⟩,(R Z1427 u96 96),Z2126,Z2858⟩,⟨⟨Z845,Z3939,Z845,Z845⟩,(R u32 Z1590 32),(R Z2323 u125 125),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3260 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z858 50),Z3944,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u32 Z1608 32),Z2329⟩,⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1056 u69 69) u81 81),Z4028,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1796,(R Z2616 u59 59)⟩,⟨⟨Z468,Z3692,Z468,Z468⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4137,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1940 70),Z2739⟩,⟨⟨(R u6 Z635 6),Z3858,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1438,(R Z2142 u58 58),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z933 91),Z3968,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1676 65),Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1105 u118 118),Z4049,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1829,(R Z2642 u123 123)⟩,⟨⟨(R u91 Z516 91),Z3733,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1312,Z4166,Z1312,Z1312⟩,(R u71 Z1997 71),(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨(R u70 Z674 70),Z3880,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨Z978,Z3984,Z978,Z978⟩,Z1715,(R Z2433 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3610,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,(R u50 Z2658 50)⟩,⟨⟨Z557,Z3782,Z557,Z557⟩,(R (R u91 Z1370 91) u123 123),Z2043,Z2817⟩,⟨⟨(R u71 Z721 71),Z3904,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,Z2252,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3434,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4008,Z1002,Z1002⟩,Z1760,(R u121 Z2528 121)⟩,⟨⟨Z433,Z3644,Z433,Z433⟩,⟨Z1193,Z4117,Z1193,Z1193⟩,Z1892,Z2690⟩,⟨⟨(R Z601 u5 5),Z3821,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1399 u27 27),(R u121 Z2093 121),Z2840⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3928,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1560 u27 27),(R Z2297 u47 47),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3314 u96 96) u112 112) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3948,Z882,Z882⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2333 48)⟩,⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4032,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,(R Z2620 u59 59)⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,⟨Z1271,Z4154,Z1271,Z1271⟩,(R Z1952 u118 118),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3862,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1453,Z2158,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z3972,Z952,Z952⟩,(R u65 Z1684 65),(R (R Z2381 u112 112) u126 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3564,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1834,(R Z2646 u123 123)⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,(R Z1319 u122 122),(R u71 Z2003 71),(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨Z682,Z3884,Z682,Z682⟩,(R u32 Z1484 32),Z2197,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨Z983,Z3992,Z983,Z983⟩,Z1741,(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z403 65),Z3615,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1155 71),Z4089,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,(R u50 Z2662 50)⟩,⟨⟨Z568,Z3787,Z568,Z568⟩,(R (R u91 Z1374 91) u123 123),(R Z2063 u112 112),Z2821⟩,⟨⟨(R u71 Z729 71),Z3908,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1529 u96 96) u126 126),Z2259,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1006,(R Z4012 u126 126),Z1006,Z1006⟩,Z1773,(R u50 Z2545 50)⟩,⟨⟨Z442,Z3653,Z442,Z442⟩,⟨(R Z1213 u96 96),(R Z4121 u126 126),(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1905,(R Z2694 u114 114)⟩,⟨⟨Z610,Z3826,Z610,Z610⟩,(R u91 Z1409 91),(R u121 Z2102 121),Z2845⟩,⟨⟨(R u1 Z798 1),Z3932,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,(R Z2302 u47 47),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3956,Z898,Z898⟩,(R u1 Z1647 1),Z2337⟩,⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4038,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1820 u44 44),Z2626⟩,⟨⟨(R Z498 u27 27),Z3713,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨Z1283,Z4158,Z1283,Z1283⟩,(R u7 Z1968 7),(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,(R Z2166 u122 122),(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3359,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,(R Z3976 u126 126),Z964,Z964⟩,(R u50 Z1696 50),Z2422⟩,⟨⟨(R u1 Z370 1),Z3570,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1838,(R u50 Z2650 50)⟩,⟨⟨Z533,Z3761,Z533,Z533⟩,(R u91 Z1350 91),(R u48 Z2016 48),Z2807⟩,⟨⟨(R u7 Z694 7),Z3896,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2211,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3417,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z3996,Z992,Z992⟩,(R Z1745 u114 114),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u65 Z411 65),Z3619,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u32 Z1168 32),Z4107,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1876 u5 5),Z2666⟩,⟨⟨Z576,Z3803,Z576,Z576⟩,(R u32 Z1388 32),(R u57 Z2072 57),Z2830⟩,⟨⟨Z739,Z3916,Z739,Z739⟩,Z1534,Z2269,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3458,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1028 u5 5),Z4016,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1778,(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨Z451,Z3660,Z451,Z451⟩,⟨(R u57 Z1225 57),Z4127,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),(R Z2699 u114 114)⟩,⟨⟨Z618,Z3831,Z618,Z618⟩,Z1416,(R u121 Z2109 121),Z2850⟩,⟨⟨(R u1 Z809 1),(R Z3936 u126 126),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1584 u96 96),Z2309,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3323,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z919 u27 27),Z3960,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1661,(R u48 Z2342 48)⟩,⟨⟨(R u71 Z313 71),Z3540,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4044,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1825 u44 44),Z2633⟩,⟨⟨(R u91 Z506 91),Z3719,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1293 u58 58),Z4162,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1988 71),(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨(R u70 Z667 70),Z3876,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),Z2170,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z3980,Z974,Z974⟩,Z1704,(R Z2429 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3593,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,Z2654⟩,⟨⟨(R Z551 u44 44),Z3775,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1359 91),(R u48 Z2025 48),Z2812⟩,⟨⟨(R Z709 u47 47),Z3900,(R Z709 u47 47),(R Z709 u47 47)⟩,(R u32 Z1493 32),(R Z2220 u123 123),Z3096⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3427,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z998,Z4004,Z998,Z998⟩,Z1751,(R u57 Z2499 57)⟩,⟨⟨Z424,Z3629,Z424,Z424⟩,⟨(R u32 Z1178 32),(R Z4111 u126 126),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1884,Z2680⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,(R u32 Z1392 32),(R u57 Z2080 57),Z2836⟩,⟨⟨(R u32 Z751 32),Z3920,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1543 32),(R Z2274 u112 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3486,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4022,Z1045,Z1045⟩,Z1786,Z2594⟩,⟨⟨Z459,Z3666,Z459,Z459⟩,⟨(R Z1237 u27 27),Z4131,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2710 54)⟩,⟨⟨(R Z627 u69 69),Z3839,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,Z2135,Z2859⟩,⟨⟨Z847,Z3940,Z847,Z847⟩,(R u32 Z1593 32),(R Z2325 u125 125),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3263 u123 123) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u50 Z860 50),Z3945,(R u50 Z860 50),(R u50 Z860 50)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2330 48)⟩,⟨⟨(R u7 Z296 7),Z3506,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4029,Z1057,Z1057⟩,Z1797,Z2617⟩,⟨⟨Z469,Z3696,Z469,Z469⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4138 u126 126),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1944 70),Z2742⟩,⟨⟨(R u6 Z638 6),Z3859,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1450,(R (R Z2143 u44 44) u58 58),Z2893⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z942 91),Z3969,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3557,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1830,Z2643⟩,⟨⟨(R u91 Z519 91),Z3735,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1316,(R Z4167 u126 126),Z1316,Z1316⟩,(R u71 Z1999 71),(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨(R u70 Z676 70),Z3881,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R (R Z2194 u44 44) u59 59),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,⟨Z980,Z3987,Z980,Z980⟩,Z1721,(R u48 Z2450 48)⟩,⟨⟨(R u65 Z396 65),Z3611,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,(R u50 Z2659 50)⟩,⟨⟨Z560,Z3783,Z560,Z560⟩,(R (R u91 Z1371 91) u123 123),Z2049,Z2818⟩,⟨⟨(R u71 Z723 71),Z3905,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1506,Z2253,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3436,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4009,Z1003,Z1003⟩,Z1763,(R u121 Z2531 121)⟩,⟨⟨Z434,Z3645,Z434,Z434⟩,⟨Z1196,Z4118,Z1196,Z1196⟩,Z1895,Z2691⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1403 91),(R u121 Z2096 121),Z2841⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3929,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u91 Z1571 91),(R Z2298 u47 47),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3316 u96 96) u112 112) u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z894 u81 81) u114 114),Z3951,(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,(R (R u32 Z1613 32) u64 64),Z2334⟩,⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1803,Z2621⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,⟨Z1274,Z4155,Z1274,Z1274⟩,Z1958,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3863,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,Z2161,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z3973,Z953,Z953⟩,(R u65 Z1685 65),Z2419⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3566,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4057,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1835,Z2647⟩,⟨⟨Z529,Z3758,Z529,Z529⟩,(R Z1320 u122 122),(R u71 Z2004 71),(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨Z686,Z3885,Z686,Z686⟩,(R u32 Z1485 32),Z2198,Z3052⟩⟩,⟨⟨⟨Z188,Z3412,Z188,Z188⟩,⟨Z986,Z3993,Z986,Z986⟩,(R Z1742 u114 114),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3616,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4102,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,(R u50 Z2663 50)⟩,⟨⟨Z569,Z3789,Z569,Z569⟩,Z1375,Z2064,Z2823⟩,⟨⟨(R u71 Z730 71),Z3911,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1530 u96 96) u126 126),Z2263,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3443,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z4013,Z1019,Z1019⟩,Z1774,(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨Z443,Z3654,Z443,Z443⟩,⟨(R Z1214 u96 96),Z4122,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1909 6),(R Z2695 u114 114)⟩,⟨⟨Z612,Z3828,Z612,Z612⟩,(R u91 Z1410 91),(R u121 Z2104 121),Z2846⟩,⟨⟨(R u1 Z800 1),Z3933,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1576,Z2303,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3957,Z902,Z902⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4039,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1821 u44 44),Z2627⟩,⟨⟨(R Z500 u27 27),Z3715,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1286,Z4159,Z1286,Z1286⟩,(R u7 Z1971 7),(R u54 Z2755 54)⟩,⟨⟨(R u6 Z653 6),Z3873,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1466,(R Z2167 u122 122),(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z3977,Z970,Z970⟩,Z1698,Z2424⟩,⟨⟨(R u1 Z373 1),Z3581,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),(R Z4061 u126 126),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R u50 Z2651 50)⟩,⟨⟨Z539,Z3762,Z539,Z539⟩,(R u91 Z1353 91),(R u48 Z2019 48),Z2808⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,Z2214,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3422,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z993,Z3997,Z993,Z993⟩,Z1746,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u65 Z412 65),Z3620,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1170,Z4108,Z1170,Z1170⟩,Z1880,Z2667⟩,⟨⟨Z577,Z3810,Z577,Z577⟩,Z1389,(R u57 Z2074 57),Z2833⟩,⟨⟨(R u32 Z745 32),Z3917,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1536 32),(R Z2270 u112 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3462,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,Z1780,(R u54 (R u50 Z2554 50) 54)⟩,⟨⟨Z453,Z3661,Z453,Z453⟩,⟨(R u57 Z1226 57),Z4128,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),Z2700⟩,⟨⟨Z619,Z3833,Z619,Z619⟩,Z1417,Z2117,Z2855⟩,⟨⟨(R u1 Z811 1),Z3937,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1588 32),Z2311,(R (R Z3237 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨(R Z923 u27 27),Z3961,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u65 Z1670 65),(R u48 Z2343 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3545,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2636⟩,⟨⟨Z507,Z3721,Z507,Z507⟩,⟨(R Z1294 u58 58),(R Z4163 u126 126),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),(R u54 Z2761 54)⟩,⟨⟨(R u70 Z668 70),Z3877,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),Z2185,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,Z3981,Z975,Z975⟩,(R u50 Z1705 50),(R Z2430 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3596,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2655⟩,⟨⟨(R Z552 u44 44),Z3776,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1360 91),(R u48 Z2028 48),Z2813⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1494 32),(R Z2221 u123 123),Z3097⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3430,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4005,Z999,Z999⟩,Z1752,(R u57 Z2502 57)⟩,⟨⟨Z425,Z3632,Z425,Z425⟩,⟨(R u32 Z1181 32),Z4112,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1886,Z2681⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,(R u32 Z1393 32),(R u57 Z2081 57),Z2837⟩,⟨⟨(R u48 Z752 48),Z3921,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1544 32),(R Z2275 u112 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4023,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1789,Z2606⟩,⟨⟨Z460,Z3670,Z460,Z460⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4134,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u54 (R u6 Z1925 6) 54),Z2712⟩,⟨⟨(R Z628 u69 69),Z3840,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1431,(R (R Z2138 u44 44) u58 58),(R u54 Z2862 54)⟩,⟨⟨(R u50 Z849 50),Z3941,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u32 Z1595 32),(R Z2326 u125 125),Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
