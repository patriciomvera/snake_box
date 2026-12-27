import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2314744 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 14161584323) (lf 9298167940976811344076)) (node (node (lf 1433745) (lf 3260715) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 128657491050586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 129207314784459) (lf 141302345474257)) (node (node (lf 14429708439) (lf 3342685) (lf 14429708439) (lf 14429708439)) (lf 11363464596172407341076) (lf 5839151123) (lf 1024107)) (node (node (lf 14832345243) (lf 1105925) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 136903762026649) (lf 140754200363192))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 17046839422) (lf 96218610196643) (lf 96218610196643)) (lf 1630279) (lf 52232909938767)) (node (node (lf 1450129) (lf 3309887) (lf 1450129) (lf 1450129)) (node (lf 846773498580123812) (lf 138555109113976) (lf 846773498580123812) (lf 846773498580123812)) (lf 663629) (lf 1900708)) (node (node (lf 88520954912905) (lf 3457383) (lf 88520954912905) (lf 88520954912905)) (lf 104465954128022) (lf 1531274456545771588) (lf 8523735119)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 1024061) (lf 122610379350171) (lf 8389615709))) (node (node (node (lf 1368199) (lf 3408153) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 123156577386536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8486466157489704943750) (lf 140202833862863)) (node (node (lf 12013756563) (lf 3342663) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 5302214727) (lf 130857454854310)) (node (node (lf 50031738707987) (lf 3391859) (lf 50031738707987) (lf 50031738707987)) (lf 16711622825) (lf 1761367) (lf 1144045712696983758)) (node (node (lf 2214846489) (lf 1187975) (lf 2214846489) (lf 2214846489)) (lf 69823216705583) (lf 53332555816989) (lf 14093884496544365527102))) (node (node (node (lf 9887797121271134814212) (lf 3457315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 1044949476048404616) (lf 53332690051153)) (node (node (lf 117108525703317) (lf 3539285) (lf 117108525703317) (lf 117108525703317)) (lf 97318457409680) (lf 8781650092566125297862) (lf 16712016041)) (node (node (lf 981886983952621714) (lf 3219847) (lf 981886983952621714) (lf 981886983952621714)) (lf 94902964506261946789871642) (lf 999917328870719638) (lf 811091)) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (lf 4228259873) (lf 123709890978005) (lf 141304291885280)))) (node (node (node (node (lf 548871) (lf 3178761) (lf 548871) (lf 548871)) (node (lf 11342749859) (lf 14630920282) (lf 11342749859) (lf 11342749859)) (lf 945866985711370435) (lf 9298154428528259072156)) (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 368683) (lf 126458870415456) (lf 368683) (lf 368683)) (lf 129207314768067) (lf 9445746397716005191840)) (node (node (lf 31337759301653) (lf 3342687) (lf 31337759301653) (lf 31337759301653)) (lf 1387141673934684180) (lf 14430150867) (lf 8389484589)) (node (node (lf 12684861589) (lf 1089553) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 16711884953) (lf 8523849851))) (node (node (node (lf 565253) (lf 3490067) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 117657945423896) (lf 127005338443943) (lf 127005338443943)) (lf 12027664488512300269574) (lf 69825364451359)) (node (node (lf 1812111379) (lf 3408193) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 14027432139) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 3195245) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 1531274456545656852) (lf 61030076833839)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 122610245066955) (lf 141304224522429))) (node (node (node (lf 9740061023700435124228) (lf 3522841) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89464347826477860678565896) (lf 138549740404776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13356277897) (lf 122610245099679)) (node (node (lf 1677893651) (lf 3260747) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 7449862223) (lf 1908841)) (node (node (lf 102815008792731) (lf 3539315) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 12617996332616565440534) (lf 1144045712428351662)) (node (node (lf 53328528777241) (lf 11275395112) (lf 53328528777241) (lf 53328528777241)) (lf 12819325087) (lf 68725718605901) (lf 141304358887615))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 136353669906516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1663051) (lf 1585320401457348688)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (lf 483379) (lf 12396644407632502292496) (lf 7449960491)) (node (node (lf 4093878299) (lf 3441021) (lf 4093878299) (lf 4093878299)) (lf 94905178115550791936065562) (lf 119311441764505) (lf 1728691)) (node (node (lf 2886000675) (lf 16644104312) (lf 2886000675) (lf 2886000675)) (lf 1441185969646010400) (lf 121510733455565) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 15436226662) (lf 1368103) (lf 1368103)) (lf 14295802051) (lf 53332690034767)) (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 368677) (lf 139653010145376) (lf 368677) (lf 368677)) (lf 1053962173263995074) (lf 7181492323)) (node (node (lf 10330428900450345598996) (lf 3473761) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416606359) (lf 14698602707) (lf 1957999)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 51133398278171) (lf 8523833451))) (node (node (node (lf 1613957) (lf 3227925) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 128653061865496) (lf 15503515811) (lf 15503515811)) (lf 15503777987) (lf 105785658228184424664121374)) (node (node (lf 82814444134824463330082835) (lf 3522881) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 14832771277) (lf 13208364209916567371846)) (node (node (lf 7969822190145161576584) (lf 3375473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 138551150198940) (lf 999920078253867210) (lf 16980345020))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 119859250413626) (lf 101716705222821) (lf 101716705222821)) (lf 14564253833) (lf 140202699579551)) (node (node (lf 1946361877) (lf 3211601) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 14966989007) (lf 8121032745)) (node (node (lf 120409073885339) (lf 3424633) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487979) (lf 12617996332616565440534) (lf 860241)) (node (node (lf 88521357631641) (lf 14228185172) (lf 88521357631641) (lf 88521357631641)) (lf 17114325167) (lf 53332555767837) (lf 140754603065534))) (node (node (node (lf 253969) (lf 3375401) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (lf 58829979607107) (lf 1585320401457250336)) (node (node (lf 10256777031044682629126) (lf 3391835) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3959840787) (lf 1008921229322190992) (lf 61030076801067)) (node (node (lf 6241394717) (lf 3359103) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 16711885015) (lf 206716307046456)) (node (node (lf 87650737709102135901454371) (lf 17046757502) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1597507) (lf 139103053766813) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 16644186232) (lf 56628003266595) (lf 56628003266595)) (lf 14295867589) (lf 69825498701911)) (node (node (lf 401425) (lf 3506491) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 139653412798566) (lf 12684992683) (lf 12684992683)) (lf 5167996997) (lf 7181459491)) (node (node (lf 88520954929301) (lf 3309923) (lf 88520954929301) (lf 88520954929301)) (lf 12819259543) (lf 14698569875) (lf 7449960495)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 104576584816600607743361050) (lf 8255266875))) (node (node (node (lf 319495) (lf 3227927) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 14161191059) (lf 3342661) (lf 14161191059) (lf 14161191059)) (lf 91277957943850287122169894) (lf 5436465227) (lf 13208364209366475784230)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 990910679573217428) (lf 140203773485263)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 999919527894007962) (lf 69826438225983))) (node (node (node (lf 630789) (lf 3178785) (lf 630789) (lf 630789)) (node (lf 8560118005452542083208) (lf 136351925076026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15637979273) (lf 9371954918371161129118)) (node (node (lf 83418980732527781374738436) (lf 3375445) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703017) (lf 16040714443) (lf 16712016103)) (node (node (lf 120409073868947) (lf 3539321) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 999917878962176198) (lf 1657385142991847472)) (node (node (lf 725166411895472272) (lf 14630838362) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228358193) (lf 68725718556701) (lf 141304359002337))) (node (node (node (lf 647199) (lf 3522857) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 138552827412566) (lf 129205167055019) (lf 129205167055019)) (lf 120410416455883) (lf 141302345490649)) (node (node (lf 118208171548823) (lf 3539291) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 5704933443) (lf 15973834922)) (node (node (lf 85837127663781805736280084) (lf 3473791) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911276699) (lf 136904298930389) (lf 141303956185305)) (node (node (lf 11476983971) (lf 11275477032) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 139103322218701) (lf 3326211))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 2751766563) (lf 14362001425) (lf 2751766563) (lf 2751766563)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 1053944578930204834) (lf 136354072559706) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 120410416439491) (lf 141302345474209)) (node (node (lf 7895918115861830975622) (lf 3162463) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674337452068) (lf 6107586627) (lf 876621)) (node (node (lf 10805813397) (lf 1089543) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 16711950553) (lf 140754200232120))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (node (lf 11342766243) (lf 92369177608216) (lf 11342766243) (lf 11342766243)) (lf 47834057990211) (lf 69825364451415)) (node (node (lf 1712273) (lf 3326271) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (lf 6241755205) (lf 15570862244)) (node (node (lf 101715094446217) (lf 3539303) (lf 101715094446217) (lf 101715094446217)) (lf 101167016493206) (lf 1531274456545771540) (lf 8523735087)) (node (node (lf 6375858207) (lf 14630821978) (lf 6375858207) (lf 6375858207)) (lf 8389107757) (lf 121510733439179) (lf 8389615677))) (node (node (node (lf 1630343) (lf 3424537) (lf 1630343) (lf 1630343)) (node (lf 89464347790445215167578120) (lf 126455112319016) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14027382981) (lf 140202833862815)) (node (node (lf 14161240211) (lf 3162443) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 7449731147) (lf 127558852591782)) (node (node (lf 10404224882845128286226) (lf 3424627) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622809) (lf 52232641470535) (lf 1144045712696983726)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 51133398294605) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3178789) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 1044953874094915720) (lf 53332690051105)) (node (node (lf 702645114753925252) (lf 3359063) (lf 702645114753925252) (lf 702645114753925252)) (lf 97318457376912) (lf 1712209) (lf 1908905)) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665770) (lf 123709622509781) (lf 811059)) (node (node (lf 2885984291) (lf 15704342535) (lf 2885984291) (lf 2885984291)) (lf 4094107681) (lf 123709890977997) (lf 141304291852512)))) (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 15033171985) (lf 11611185315) (lf 11611185315)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 128657893703776) (lf 3288703013) (lf 3288703013)) (lf 981897982156300482) (lf 9445746397716005126304)) (node (node (lf 18143619768329) (lf 3375457) (lf 18143619768329) (lf 18143619768329)) (lf 1387141674337337364) (lf 14698586323) (lf 1024077)) (node (node (lf 14832345237) (lf 1187973) (lf 14832345237) (lf 14832345237)) (lf 499771) (lf 9150593986187843240088) (lf 8389615723))) (node (node (node (lf 1122437) (lf 3522835) (lf 1122437) (lf 1122437)) (node (lf 15503532199) (lf 119856968712216) (lf 15503532199) (lf 15503532199)) (lf 12027736546106338197510) (lf 69825364418639)) (node (node (lf 3422724115) (lf 3440961) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 13758980293) (lf 61029942616135)) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 466985) (lf 119311307530437) (lf 69826438324303)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 122610245066907) (lf 17181941980))) (node (node (node (lf 11342651529) (lf 3162395) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335525) (lf 139649252048936) (lf 101716168335525) (lf 101716168335525)) (lf 15638077639) (lf 140202699612367)) (node (node (lf 46730922074131) (lf 3342667) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 100949364644900102929465414) (lf 8121032807)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399027) (lf 1540282755446358038) (lf 909393)) (node (node (lf 6509830173) (lf 12482723847) (lf 6509830173) (lf 6509830173)) (lf 17114325179) (lf 68725718605853) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 138552693194836) (lf 102816082665643) (lf 102816082665643)) (lf 50033081294923) (lf 12986944728738600452128)) (node (node (lf 47830433718291) (lf 3490135) (lf 47830433718291) (lf 47830433718291)) (lf 417827) (lf 14027448525) (lf 7181459531)) (node (node (lf 6241361947) (lf 3473789) (lf 6241361947) (lf 6241361947)) (lf 94905178124557991190806554) (lf 15101272279) (lf 1720498)) (node (node (lf 3422871587) (lf 16912449543) (lf 3422871587) (lf 3422871587)) (lf 1441185969645944864) (lf 139103053766869) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 15704342545) (lf 25841275035683) (lf 25841275035683)) (lf 1614019) (lf 69825498701915)) (node (node (lf 1187857) (lf 3359035) (lf 1187857) (lf 1187857)) (node (lf 499757) (lf 128658296356966) (lf 499757) (lf 499757)) (lf 1053962173398212802) (lf 6913024067)) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819308711) (lf 14430134467) (lf 7449960551)) (node (node (lf 2214846491) (lf 11275378728) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 104576584825608357357961290) (lf 8523833435))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 136349643374616) (lf 15503581351) (lf 15503581351)) (lf 14430101703) (lf 123710025195735)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 14832738501) (lf 13208364209916567371814)) (node (node (lf 7969822190145161560200) (lf 3408241) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 121510599237781) (lf 140203773485287)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 138551150084252) (lf 999920078253867162) (lf 140754468700348))) (node (node (node (lf 630801) (lf 3440925) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (lf 15637995657) (lf 9371954918371161194702)) (node (node (lf 46731190542357) (lf 3244369) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 16040730831) (lf 16712016103)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487963) (lf 119311441748119) (lf 860209)) (node (node (lf 123705863954589) (lf 14362001415) (lf 123705863954589) (lf 123705863954589)) (lf 17114325151) (lf 68725987057741) (lf 140754602934462))) (node (node (node (lf 385041) (lf 3408169) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 126458199326806) (lf 129205167038635) (lf 129205167038635)) (lf 12175256455500821782594) (lf 1585320401323032608)) (node (node (lf 10268893331) (lf 3440987) (lf 10268893331) (lf 10268893331)) (lf 1532083) (lf 1728595) (lf 109412288176132714901618730)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 14564384921) (lf 25233924152)) (node (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 123709890928845) (lf 3260675)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 16912449553) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1679557) (lf 53332690001951)) (node (node (lf 663569) (lf 3522875) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 136355146301546) (lf 11879686309) (lf 11879686309)) (lf 630859) (lf 13060772241828601151522)) (node (node (lf 101715094462613) (lf 3359079) (lf 101715094462613) (lf 101715094462613)) (lf 12013854871) (lf 8043744303020015894674) (lf 8523735143)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 104576584825607806998102042) (lf 8255135803))) (node (node (node (lf 581639) (lf 3277079) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 116559507521576) (lf 57727649128487) (lf 57727649128487)) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 5436465223) (lf 131407277777063)) (node (node (lf 32437673615379) (lf 3506545) (lf 32437673615379) (lf 32437673615379)) (lf 8120639513) (lf 972894631594852500) (lf 140203773485231)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341883) (lf 1810525) (lf 1720444884832075870))) (node (node (node (lf 368669) (lf 3211553) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638143185) (lf 9371954918370892693662)) (node (node (lf 86321931657363) (lf 3391829) (lf 86321931657363) (lf 86321931657363)) (lf 3288703017) (lf 14966972615) (lf 136904835915945)) (node (node (lf 837756402579759250) (lf 3162491) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576050203) (lf 999917878962176150) (lf 1007715)) (node (node (lf 1008894837821505680) (lf 15033171975) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228358177) (lf 105180088500219139439820828) (lf 141304358969569))) (node (node (node (lf 647215) (lf 3162411) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 129206509478091) (lf 141302345490641)) (node (node (lf 14429659287) (lf 3178845) (lf 14429659287) (lf 14429659287)) (lf 12550824083) (lf 5704933395) (lf 130857655943338)) (node (node (lf 10805813403) (lf 3506559) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 123709622493337) (lf 141303956185273)) (node (node (lf 12013854883) (lf 12482723857) (lf 12013854883) (lf 12013854883)) (lf 6644359235) (lf 139103322218653) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 14362484822) (lf 3020234789) (lf 3020234789)) (lf 14161600707) (lf 9298167940976811344028)) (node (node (lf 1302663) (lf 3440943) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 129206509461699) (lf 9445746397716005191888)) (node (node (lf 1253401) (lf 3211615) (lf 1253401) (lf 1253401)) (lf 1387141674337452052) (lf 6107586579) (lf 876589)) (node (node (lf 12684894365) (lf 139269) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 15101272217) (lf 136904768684216))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 56630687883331) (lf 52232909938719)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 139654889193596) (lf 3288719403) (lf 3288719403)) (lf 630853) (lf 1605796)) (node (node (lf 119309428007061) (lf 3391851) (lf 119309428007061) (lf 119309428007061)) (lf 104465954029718) (lf 1531270608053633044) (lf 69826438324327)) (node (node (lf 86441664369572614550798358) (lf 15033171973) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107741) (lf 121510733439131) (lf 8389369917))) (node (node (node (lf 1122313) (lf 3473689) (lf 1122313) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 128654135607336) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14564253893) (lf 122610245099727)) (node (node (lf 7748434236364146507923) (lf 3195211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 3473779) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 52232641470487) (lf 1076488969238724782)) (node (node (lf 6509830175) (lf 10201653272) (lf 6509830175) (lf 6509830175)) (lf 11732696719070832476190) (lf 68725718605909) (lf 14093884496544365527102))) (node (node (node (lf 1417361) (lf 3195173) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 126458065109076) (lf 58827831861283) (lf 58827831861283)) (lf 1044953874766020744) (lf 53332689952801)) (node (node (lf 954846693886673028) (lf 3408215) (lf 954846693886673028) (lf 954846693886673028)) (lf 97318323159184) (lf 6510223439) (lf 16712016041)) (node (node (lf 2214830107) (lf 3391869) (lf 2214830107) (lf 2214830107)) (lf 94905178124558541550665754) (lf 14564384981) (lf 679987)) (node (node (lf 3422855203) (lf 15704580202) (lf 3422855203) (lf 3422855203)) (lf 4094042145) (lf 139103322218715) (lf 141304157634784)))) (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 11611218085) (lf 15033573472) (lf 11611218085) (lf 11611218085)) (lf 46734412128323) (lf 1826911)) (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 401453) (lf 136354475212896) (lf 401453) (lf 401453)) (lf 1053955576194228418) (lf 9445746397715736690848)) (node (node (lf 31338296188951) (lf 3408225) (lf 31338296188951) (lf 31338296188951)) (lf 12819308723) (lf 14295916739) (lf 1024045)) (node (node (lf 14832607389) (lf 10200743941) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 1794139) (lf 8389615707))) (node (node (node (lf 1220741) (lf 3178773) (lf 1220741) (lf 1220741)) (node (lf 11745419427) (lf 123155503644696) (lf 11745419427) (lf 11745419427)) (lf 13893165251) (lf 69825364418591)) (node (node (lf 1812127763) (lf 3473729) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 14832738507) (lf 56631493189671)) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 466969) (lf 121510330785989) (lf 69826438324271)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 103916332482716) (lf 122610245001371) (lf 17181941948))) (node (node (node (lf 6198790635083801870468) (lf 3195163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 116560715481146) (lf 128104447402149) (lf 128104447402149)) (lf 14027382921) (lf 140202699612319)) (node (node (lf 1946329107) (lf 3490127) (lf 1946329107) (lf 1946329107)) (lf 16040583343) (lf 14027448523) (lf 7047274537)) (node (node (lf 102814874558611) (lf 3375481) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399019) (lf 1540278906820018198) (lf 909361)) (node (node (lf 6509830169) (lf 12483354682) (lf 6509830169) (lf 6509830169)) (lf 140200551866543) (lf 53332555767885) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 139652204838996) (lf 129204361732267) (lf 129204361732267)) (lf 58829979623499) (lf 1585320401457348640)) (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (lf 417811) (lf 15101206735) (lf 7181459499)) (node (node (lf 2214830101) (lf 3506557) (lf 2214830101) (lf 2214830101)) (lf 105016045559987) (lf 136904298930391) (lf 2039929)) (node (node (lf 6644097059) (lf 16912539772) (lf 6644097059) (lf 6644097059)) (lf 1441185969377509408) (lf 121510733455517) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 15704662122) (lf 56627600613411) (lf 56627600613411)) (lf 13758931139) (lf 53332690034719)) (node (node (lf 139273) (lf 3391803) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 136354877866086) (lf 11879686315) (lf 11879686315)) (lf 1679437) (lf 6913024035)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819308695) (lf 14430134419) (lf 8523735147)) (node (node (lf 2214846487) (lf 12482723845) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 104575551798932480008470554) (lf 8523833403))) (node (node (node (lf 73735) (lf 3162391) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 138548666662936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15503843527) (lf 123710025195727)) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 990906280989769924) (lf 13208337187768711561254)) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 999920078253801626) (lf 2089087))) (node (node (node (lf 237573) (lf 3408159) (lf 237573) (lf 237573)) (node (lf 128105521225897) (lf 126456320278586) (lf 128105521225897) (lf 128105521225897)) (lf 15638077637) (lf 8265145767599913156766)) (node (node (lf 5704458261) (lf 3342673) (lf 5704458261) (lf 5704458261)) (lf 3288719401) (lf 13893198023) (lf 1908967)) (node (node (lf 120407194820755) (lf 3473785) (lf 120407194820755) (lf 120407194820755)) (lf 33539064422427) (lf 122609976631447) (lf 663601)) (node (node (lf 123705863954585) (lf 14362402902) (lf 123705863954585) (lf 123705863954585)) (lf 1144019321196232862) (lf 68725987057693) (lf 140203706269886))) (node (node (node (lf 647185) (lf 3424553) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 128657222615126) (lf 102816082649251) (lf 102816082649251)) (lf 12175328513094859710530) (lf 123710025212121)) (node (node (lf 118207768879251) (lf 3473755) (lf 118207768879251) (lf 118207768879251)) (lf 1466531) (lf 5839167571) (lf 131407411765419)) (node (node (lf 6241361941) (lf 3408255) (lf 6241361941) (lf 6241361941)) (lf 103916399648923) (lf 136903762043033) (lf 206716307046456)) (node (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 139103322218709) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 10847144904496058220550) (lf 16912621692) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1745093) (lf 69825498701903)) (node (node (lf 1187977) (lf 3162431) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 138554169589866) (lf 12685025453) (lf 12685025453)) (lf 5436448837) (lf 15637979301)) (node (node (lf 101715631349911) (lf 3408231) (lf 101715631349911) (lf 101715631349911)) (lf 12819161239) (lf 1744981) (lf 7449927759)) (node (node (lf 4228112411) (lf 14362001413) (lf 4228112411) (lf 4228112411)) (lf 499757) (lf 122610379350227) (lf 114248139091603012690067514))) (node (node (node (lf 1122439) (lf 3326231) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (lf 127008023044291) (lf 140202833862871)) (node (node (lf 12013723795) (lf 3211591) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 6376005711) (lf 131407143297191)) (node (node (lf 50029859659795) (lf 3539313) (lf 50029859659795) (lf 50029859659795)) (lf 66524279021593) (lf 990909030104334484) (lf 140203773452495)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 53332555817045) (lf 1720444884832075838))) (node (node (node (lf 630813) (lf 3244321) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 139650460008506) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1044953874766020804) (lf 9371950412022486253726)) (node (node (lf 117108257235091) (lf 3424597) (lf 117108257235091) (lf 117108257235091)) (lf 401453) (lf 16040714439) (lf 15638257833)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (lf 32439015923739) (lf 972895731106496662) (lf 1007699)) (node (node (lf 1008894837821472912) (lf 15033491552) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228325425) (lf 105181121531399715726917660) (lf 141304224751841))) (node (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (lf 120410282221763) (lf 141302345490593)) (node (node (lf 10671546515) (lf 3195229) (lf 10671546515) (lf 10671546515)) (lf 4094058517) (lf 6107619411) (lf 15772237994)) (node (node (lf 10537361557) (lf 3539327) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 16711885013) (lf 141303956054201)) (node (node (lf 12013887651) (lf 12483436602) (lf 12013887651) (lf 12013887651)) (lf 13356277955) (lf 139103053717709) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 10773096719422698307588) (lf 14630469649) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14161633475) (lf 9298167940976811278492)) (node (node (lf 1433735) (lf 3375413) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 139652607492186) (lf 3020251173) (lf 3020251173)) (lf 129207314800843) (lf 8302034753247350751392)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (lf 1387139474911428628) (lf 102157552558725185994768402) (lf 8389484621)) (node (node (lf 14832378013) (lf 1187845) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 136904298930329) (lf 1153058409375531192))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 11745435815) (lf 116558433779736) (lf 11745435815) (lf 11745435815)) (lf 56630687948871) (lf 69825364451407)) (node (node (lf 1543675923) (lf 3375425) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 761933) (lf 15570862244)) (node (node (lf 119309428072601) (lf 3441003) (lf 119309428072601) (lf 119309428072601)) (lf 104465551376534) (lf 12544200348022960848916) (lf 61030076833871)) (node (node (lf 10805829787) (lf 15033475168) (lf 10805829787) (lf 10805829787)) (lf 8389107741) (lf 121510733373595) (lf 1711436586065559612))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826477860678582280) (lf 136350717116456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15637995717) (lf 140202699612375)) (node (node (lf 1220629) (lf 3244363) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 7449731143) (lf 130857387475110)) (node (node (lf 10404369013426501156891) (lf 3506547) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136351858360472) (lf 1540282755446358086) (lf 1144045712696787118)) (node (node (lf 2214830105) (lf 11274616839) (lf 2214830105) (lf 2214830105)) (lf 12819325103) (lf 51133398294557) (lf 141304358887647))) (node (node (node (lf 1679505) (lf 3227941) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1044953874766004360) (lf 53332555735073)) (node (node (lf 954848892909928580) (lf 3424599) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466419) (lf 6510223437) (lf 1925227)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550600218) (lf 136903762043093) (lf 1666398938913718322)) (node (node (lf 6644080675) (lf 16643981319) (lf 6644080675) (lf 6644080675)) (lf 1441185969646010416) (lf 123709890977949) (lf 3162371)))) (node (node (node (node (lf 548899) (lf 3326217) (lf 548899) (lf 548899)) (node (lf 774711505958748292) (lf 15435874321) (lf 774711505958748292) (lf 774711505958748292)) (lf 1459208065340948484) (lf 53332690034775)) (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 138553498501216) (lf 4094009381) (lf 4094009381)) (lf 1053962173398221003) (lf 9445746396616225063072)) (node (node (lf 18143619751945) (lf 3440993) (lf 18143619751945) (lf 18143619751945)) (lf 12416606375) (lf 14295916691) (lf 1639378441197944876)) (node (node (lf 8117414157133615939732) (lf 10201636888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124061) (lf 52233044189211) (lf 8389615675))) (node (node (node (lf 1351813) (lf 3195157) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 126454038577176) (lf 127005338427555) (lf 127005338427555)) (lf 14430036163) (lf 105784551419033653416149022)) (node (node (lf 5570256915) (lf 3506497) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 14027432133) (lf 61029808136231)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 991289) (lf 121510330785941) (lf 69826438291535)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 138551150198956) (lf 120410684874907) (lf 140754468700348))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 117660227125306) (lf 128105521160359) (lf 128105521160359)) (lf 15638143175) (lf 140202699579599)) (node (node (lf 5704425491) (lf 3178833) (lf 5704425491) (lf 5704425491)) (lf 8781505959783715651750) (lf 14027448519) (lf 66527500754985)) (node (node (lf 120407060603027) (lf 3408249) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399003) (lf 1540282755446259734) (lf 7449747505)) (node (node (lf 87046200935750735069642768) (lf 14227767303) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866527) (lf 68725987057749) (lf 140754603065566))) (node (node (node (lf 918828892453732484) (lf 3260711) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 119861129461846) (lf 102815948431523) (lf 102815948431523)) (lf 58829979639883) (lf 12986944728738600452128)) (node (node (lf 10256524826167014998022) (lf 3359067) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840803) (lf 15101206733) (lf 61030076801099)) (node (node (lf 4093911069) (lf 3539325) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 123709622509721) (lf 25233924200)) (node (node (lf 6644129827) (lf 17046683655) (lf 6644129827) (lf 6644129827)) (lf 1441184869865881632) (lf 139103053766861) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 14295802051) (lf 53332690001999)) (node (node (lf 270353) (lf 3440955) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 138553901154406) (lf 11611234469) (lf 11611234469)) (lf 5436448843) (lf 7181459523)) (node (node (lf 10330428900450345582600) (lf 3539297) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416508055) (lf 14698569923) (lf 7449960527)) (node (node (lf 4228128799) (lf 12483338298) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 104576584825608357357961242) (lf 8255266907))) (node (node (node (lf 188423) (lf 3211543) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (lf 15503909063) (lf 140202833862875)) (node (node (lf 12013707411) (lf 3227973) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 1695823) (lf 13208364209916567142438)) (node (node (lf 32437673631771) (lf 3457393) (lf 32437673631771) (lf 32437673631771)) (lf 3825541145) (lf 990910679573217476) (lf 131407411994799)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 990912328639266970) (lf 69827243663455))) (node (node (node (lf 368645) (lf 3440927) (lf 368645) (lf 368645)) (node (lf 8560081976655523119240) (lf 128655343566906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15638143173) (lf 9371954918371161194654)) (node (node (lf 5704491029) (lf 3227987) (lf 5704491029) (lf 5704491029)) (lf 401455) (lf 14966972619) (lf 15638257833)) (node (node (lf 120409073901723) (lf 3506553) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115755) (lf 122609976533143) (lf 7047094321)) (node (node (lf 123705863938201) (lf 14630469639) (lf 123705863938201) (lf 123705863938201)) (lf 4228358201) (lf 68725718556749) (lf 141304359002361))) (node (node (node (lf 385055) (lf 3457321) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 136353804124246) (lf 129204361715875) (lf 129204361715875)) (lf 113813212455107) (lf 141302345490653)) (node (node (lf 10671562903) (lf 3490139) (lf 10671562903) (lf 10671562903)) (lf 1466515) (lf 6107603027) (lf 15973834954)) (node (node (lf 6241624093) (lf 3441023) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 15101272277) (lf 206716307046456)) (node (node (lf 12013838499) (lf 11274616849) (lf 12013838499) (lf 12013838499)) (lf 6644342851) (lf 123709890928797) (lf 3293443)))) (node (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 17046683665) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14295867589) (lf 69825498701855)) (node (node (lf 1319057) (lf 3277119) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 139653681234026) (lf 12684992677) (lf 12684992677)) (lf 6241787981) (lf 1900740)) (node (node (lf 119309428007063) (lf 3424615) (lf 119309428007063) (lf 119309428007063)) (lf 104465954128038) (lf 51132995624981) (lf 7449927727)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 499741) (lf 122610379350219) (lf 2072701))) (node (node (node (lf 1237127) (lf 3375385) (lf 1237127) (lf 1237127)) (node (lf 89462576903014139050622984) (lf 119858042454056) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 14161207443) (lf 3227975) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 7449747535) (lf 130857454854342)) (node (node (lf 50031738740763) (lf 3359091) (lf 50031738740763) (lf 50031738740763)) (lf 12416524441) (lf 990910679573102740) (lf 140203773452463)) (node (node (lf 2214846493) (lf 1105937) (lf 2214846493) (lf 2214846493)) (lf 8523341855) (lf 68725987057755) (lf 1720444884831944766))) (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (lf 972891882010476680) (lf 1843297)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (lf 401449) (lf 16040845519) (lf 2040041)) (node (node (lf 981886983818403986) (lf 3195259) (lf 981886983818403986) (lf 981886983818403986)) (lf 67623924883483) (lf 999917878962077846) (lf 1007667)) (node (node (lf 1335331) (lf 15435874311) (lf 1335331) (lf 1335331)) (lf 4228325409) (lf 105181121517887267174711324) (lf 141304291885304))) (node (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129206375243971) (lf 141302345474265)) (node (node (lf 14429642899) (lf 3277149) (lf 14429642899) (lf 14429642899)) (lf 4093943829) (lf 5839151171) (lf 130857655943338)) (node (node (lf 12684861595) (lf 57349) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 14564368537) (lf 140754200363224)) (node (node (lf 801734203301724323) (lf 14227767313) (lf 801734203301724323) (lf 801734203301724323)) (lf 13624713411) (lf 139103053717661) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2314744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eaa57ac5090ace156a1bdc4dd06f52bae39f84dd01212b9613d86fe86f70b34048437595ca2a2c3c58a8f06f61ec41ba8aeb06f62b94545879115221e2c547879714fa28344ee89a707560ea40378af50b6a11e459287d495eb2b94545837515d61e4454883710fa90dd65988b3506ea2bd259acae515161e5c53e8b310b561daa598cae515161e4454889dd141a1e5c53e8b0b079a269c598876915f22cce13a838696632b94545878b151e1e4454889a7141a1e5c53e837b13ba2c2c1e687ab0fae191c5388a8d155a253c3fe8889129a201c471860d0ebe1d742db87b107120eac1d4806f065e11f418280c70a9603a45778387018a09d400f4b2f8e262a22575c37b15ca2a2c3c88a910f162a3c5758b2d8f8e1eaa593c91b12e621c2575c37b15ca2a2c3c88a910f162a3c3cb8a7d141a277457587c9164a13642da83710f5d2bae388837b15ca2a2c3c88a910f162a3c3cb8a7d13ba269c593873d09b22a242d885b50ed22be43e987d7151a1ec41c4837715d52c9e1bd8ae515161e5c53e8af5164e2ca63b483750b652c9e5728a8b0f222a443c58a8f0fa61f5c5468af5164e28344d383ab00de0dec3cb8a7d13ba2ca42d983870b6a2be42558b2b83ea1a92594cae515160e24388879115221e5c53e8a0d13ba269c1bb815701221cfc544876b15d62be2593cae515161e2c54783a915eb0dec5728a8b0f162bd2592c3cf079a02421bdc2f306f52c7e205852086f72b94545878b151e1e5c53e85ef141a269c2f8806f07520dec58a838095d31484210840b08110dee5748ae515161e2c547879714fa17bc50689a70be201bc1d48791152227741e68b0b06f60e1458ac5a50ed52bee4b3894e95ef03545164921927224821bdc26f06f62be42dc4ae995ca2a2c3c58a8f0f2e29f42f78a0d134e17c403783a90f222a442d38b2295cb2b945488a0d13ba2ba413c8b2501220f3c58f8a8f15f61bd43af87d50fa22c2c0db87d7151a2ab44a787fd11122c9c3d8838915ee0dcc24584ab162a2aca593cae5152228344ee8ae904f22c9404883cf15f61bd43ea8b1f151e1f440d987a916012c9658f8a8f15ca2a445748afb04f609cc50689dd134e11ec242806f003e0eac0a682fb16470f2c1c04ae5963e2a3c57d8ae904f209ec1398a0d13ba269c3c98ae514fa1224243848115f2007c048806f02b20bec2f88b20963f2bec574827904f609cc50689dd134e1e243c68a9114fa1224243848115f2007c048806f163e056417d83cf031a0e02590c381037216ca58fcafb15d209e413d8a0d13ba269c3c4878d152229f42448b0b003e2c760ac85b295f72bec37b4b198b1228b2584c54b0a462bf658988e295f7269c4ee8ae904f62bec57c8a7d0f1a2a3c3c98a910ed22bf43ad8a0d0e222b8c39987ad079e2a243eb8381151a06bc5844afb95d22bec1be876a95f72c6457d85b914fa1e4c5488b1b87961f5258cc9dd141a2bf457d85b914fa1e4c5488ae3079e2c06179838095f72bf4574827904f609cc57d8a7d0f261e345488a8f0dee1f1c3d64afb941a27744d385b716162a443c48a8f15f617c40374afd95d209e413d8a0d13ba269c1bb8afd15222c04547878d14fa2be42dc8b0b8c9a192c0484b0195fa2a44574836f06e60e2413d8273141a269c1d5806f0ed628344ee86f70e222b8c3998a8916021eac3e984b3036e2c645858a8c9633269c5884b17819e148a58ac32906412c4e40388d896231a9434f86e1041d2c3e364869e961b201c471854696171d6c584c6cb160f0cbc3b9894d100e246c582c6b3160708441934b01934e27743af875b0fae2a3455686cb065e25344a788070ffa246c44486b306060844580801f017e0c9a580c20115ff10043524afd95d20ddc13d8273141a27744d387890f262a3c53e83ab00de2bee2f785b715f3146428b801e95e717bc0374ae993ba28345798a9115d22b8c37c4ae995e62a4457489dd134e0f3c1c1838705f20bec00f86fd15ef28344d3848908fe29f43c68a8f07560ea40374af395d227744d3879314fa1bf42448ae5070a2bbe17c82fb003d2b963c48a8f07562b92574ca0d13ba2bbc0bf8ae902ae1be45718a9115ca1bf2574cae915df2bbc0ac82fb14fa0dfc3c983cb15212bbe4ee89a715e62b5400f82f915dd2bce579815d030229f43c68af58f622a3a579ca7d0f262a441e78af185e60dfa577c37f0df206c450689dd059a0244576c4d90df92ba653e878d151e1e4c54886fd141a27744d3838906e205fc1ba83a900de11fc23d8ae902a606cc00f86f90e221ccc5448aeb151a1f5c3e94aeb8ebe1d6c19786cb0ee225344a788070ffa246c44486b30606084410081fe95d329f43c98a91141a27740488ae78e761be2572ca0d134e1e243c98a8f14fa0ea4240806e95c71cec39c809095c3258442d4adf903e2b7603087ed10252b6e38986b295b31fa40678ad78fce004256ac4890df92b4e06b8ad1802201843f3895d10212b3e1d487b0959b121c32585b0959710dc2ac442d885a120c2044ac9802201f43f58961103d2b1e40f807c958b1ffc4b44ac3927e25cc4a64ac187fe1bda55fc33f02612af62898515003d2aee11286c2957303ec2ae4ab78d961dc255ac22b0d852ace1818ab184021a92557c4170d492ab619787729557107434f4aa98d961dba553c6cb14c9) (q (ReplayFast.packedGroup 6 0x9c01283e5110e2eb6403897117571c6c3de4b0b96162ea60e689a4974f10dc2af4ba58c1a1efa5c9c5090ab92c2e2b687db0dca1dfa3fac10d03360154000897f01e220dc3f6884d0fea050a436c6130f7d1fd61748b0a847714242b1863d0ab5087611d887680af00a4012894d129e201c3fe897111b614944cc85090ac6156c306863d1725000e086819b01d2084402b89910fea0874364800310da2e8c4d8834106460bcc3c089950f1e1e540e689b513721f644d24ba38ebe2c2a5cfc50b173d000e4c8821100aa000c000897f076a0acc10d886b0fda21340a18359069e0c941a089b1004e2d065ca830290db03a40cd810d00ae1fd410e86c9132208440138025168226c41a0832506460b9c1798781132a0e2c185886d110e26a440386c112e21c443e487bd13712d06074819b021a2d04173821100aa2614000897f064e0ba44ca814316b60f2c42684b713721fb440f877300fa253415a8b9896830434585c027004a2e5a10ec991042204d44c38981043a26c41a08323064a0b9c3b482f316ca0ed44ca838b168226a443687950f321e6c4dc89ad13420f445858b9d891216e25a0cb650db6224e2188ab490db01544c28027004a000c000897f0616221c403889311c60d8c156821b10d621b43f687f1109a20840a28b4d00f908760138025168208743af8b8e96830154001800112fe0acc10d886b0fda21340a18359069e2d0210ec21100aa000c000897f17222e7410e886b0fda21341748142973b2e443b28775129a201c4b8891b11c61d8c45f8b9c974307344d287bf0c1a188c4d08b9f8bc216ca5cec2e700aa2614000897f064e0ba44ca8143079621344dc87ed0f7a207c398807c912320144484b9b87561ec25aacb5511b52e6640389710f792e5e1838b9591122d563fe886f929e1dca3fac057021a066c02a8003000225fc078883710761fb43fa884d10de050c0a2821b0f360acc15682e916a6221c403889316a92e4e3df89b89723009c0128b8f8eea253c5c6c96711120c1a5c5c80311bd2e261838b8791be2e1648a888e9707259c46d4b81883a1a9a5bfc5090ac6156c31e863313721e4c4d04b7d8fb21eb25bdc71b16f31ddc5bbc7bd16eb25345b9c97312e12dbe3588b6d966e25325a5c6470ac10d762df87a6847724e44aa4057842204340cd80e90052009c012805706ba1b2411d8b4b0da226c45b78b6d0eba1d7c183888f1006237c2928999039a26942bc877f16e31f6c3ee89b90f1226d25b6c4b7042201544c28027004a00044bf8b6d132a050c179884d064e1fb41da83cb103e26e403e81cd056a26943de8971100e221c1858389074226d43ee87ac96db2d4c1748887111e201c401889311be07341c589a516da0d8a5b7cb5b132a07341c58b53134a222444787fd100622a446f83e716db00a401283b5077626e43ed87d30efe18dc2bc89a1133213f42924b6b8f7a2da64b8880716cf25343b94b65930200845b1c2f705ea007a5b0c985000625fc03e821f10422d664a5886c96970d7402b810d033601544c2800112fe03c441b883910761fb43f887f5109a20844378143028a0ba45a9879b110e201c4498b4b00fa0acc5aac38b06c52d2e001897f00f61b3410f435d80ae0844086819b01d201544c28027004a008c000897f16aa0d74124887110e6201c3fe897111122d4c4ca814305e62d6c4268327096e1fb41da83cb103e26e403e82b50f7a1d7c18343e585d20c1a1aec21100aa2614001800112fe0a9c1f28b59043e0d7403e881f0fda21340a1879b02890f9610883e1054e01544c28003000225fc5ac821f06ba01f440f87ed109a050c17483e516962d7e1b18b5d900e224a1aec4b707ca2d6c4ca82e906ba2d2c3ad875d100e238c48d88be96b70bcc5ab832696b30154000886b0fda21340a181450f360d725abc98713020f241e3809096ab015c086819b00aa009c011800112fe03c441b87ed109a050c0a2879b16a622243fe887306ba09225a9c2e9167f009c012830686bb0ba41f28b4b100e0f8444983e506c50d6e21b8b4486ab107423343018da61dfa02bc10d0336009c01282ad167e0d6c1ae835500ae0c0444487fd11520f9a5a8c57d0efd2d262fa87aa917f109c2a384c90d612206473895312ed1c9e21b86c286bf252c45f405783360ab459f835f06aa0d74086805700aa2614001800112fe08ec44081450e4e267427e8b491696201c471893f169a01f440f87ed10fa09a45a7c6910ecd2d3627e8621084e151a5a5c027004a221c1804b4989fa0ab41088985004e0094001897f1352087c43687f1104201f43108b4113620c04443880711c61b642a384210d851c9e15680e900ae26140138025000600044bf854101e220dc41c883b0fda1fc43fa887d104221bc134807d043e1a443938b4113620c04443888f100e200c48d88df0ae22d2421086b0969300a40128b450aba26642798524968f13dc2924b458a1215942ae4b438daa1b0a5a0c027004a0c043ba8afb95f62222440c23b055a015c4c2800312fe213442887ed0fea207c41b886b110201f4134810d004e00941808887100e246c001800112fe03c410f84270d221c9c3584b3f80ae015400180010286099c59ec851167724bc4404b3985d20e5c1814b3792e6246a59ac18d0c0e12b437e4b318e161c340304b25895a) (ReplayFast.packedGroup 6 0x3a45d280010ada159c3be89a513320ed401480250046073408b88410ffa236c29485cf136a1f5c4dc83bb177e2652000c99d01d200a40128023000226e43ed87d7134a26d40e681171082210c3fe87ff11b6243c02a8af51782266202ac60d0c8e19b42df89a080032e940d083b5133a03a44c08985004200044bf83bb077a265407882f3064220e419383410fe208444c8882100aa01f4403887112e22f5c4d48231157a1daa5ebc72f0f752e964ce8571004a008c5d289b90fb61f5c4d289b5039a045c42187ff11562eae1d083e8974b26740748c0313322e944d28bd711b2201c4b88baa97af00a40128bd6974b00a40128023039a045c41f8841100e1ff44b888db0a5216f44d08511174a156a601c99d01d22bd43068509004a008c3df8971100e20fc08b81cd134a19dc600c41d0a6d2ffe0ac838690f3201443c487592a621d2438c60d0c4e2ffc2ad4055804e00940118871110e08fc1ec830a8007000c02a832d0ebe009c0128023171b045c5c6884097ff14444d0434f80de107c352405580060d3c02a4ac5958a222a1a7c3b5026a0cb45f38389069e2c044ca47ed958a237202ac19b000601543f64bfd866226445fdc6e10f012fe62be8bf58dbe1e1202ac32d17ce01545fa89b897ef08ac3604bf5826a0e24591838b13292c8e1798b2280ab008c0128117107e201c4b888430ffe22ac02a83ec97e718643df405580aa2614000897f0f7e1ef4315862305560f925f8c6df0efd2fbe3278bed8e7a1f3a5f5c4370d7d2fa65b9890a97cf009c0128023022e0c2c5f0cbd910811fb602a819b000225fc07888370fda21340a1800317c12f96164809097c71ffc4874be1865a2f82589cb1312e12f860128023022e21043fe888916a52f7e5ec88a897b7211c4018bda97bb187433884bf897e1eea5edc9570ee52f664b3888897432e843dd4bd78a4a2c2c27989a117ab18cc2ad4bd3922a211a5bbcab70e362dda5e8cb5b0ee12eae5d587bf135218345d34bcf8e4a1ae25d7c973114d2e8e3ff895097432dd455b484b92ba212a5adc95112a622aa5abc7bf09921ef21f2c07d028a207c122c961109904362a384c70f75016639087ba80070f94001810d037a04d407481cd134a01641228ba3136109161228ba1175e2d5c4dc42458ebe009c0128b5b13721e2418389b50fba09125d0c9b50f1e1e244ca83cb13712d5e3ca87930f2226544d089ad16ae179431a84870b6901660e683e500060434074805907c20f6c5d04bcd86822f2e11f899097430ed44d28027004a008c5d0877313620c2c44482450ffa1f6c43989b9047e0eec4c8899506822efe17983209743009c0128b6480b301640e689a507ca000c0868027004a2e844d88bbf136a2f2c12283a10615091601380231112223c3fe880310e6237c5e489990af21e0c3bf83410d9209144c84bcb934a1f6c4dc8bc7804e00941d0830b110e2f1c4444bc9805200945e14bc7900e1ff44b888a90f7a1d341f34bbf837a009c01287dd175e26e45df830b178b0e243d64baf8fba261c4c083d107a6024432087cf09a6160c3464ba180b207344d28003021a261c4c08027004a2e844dc83cb07a20f4c4ca8091178a26d41c88bae978b19043ec87cf0e221cf439c89a9135a1dcc365869115c7255449086b28a8b107c037405987ca03a409a810d000607344d28ae31372066c02c8055130a00a4013802512fe2e844d88bc5136a0e8418588871112222c44788070ffa1ffc4018971115225a446f87bd0f7e0f9c3d385450c56188c155852500fa176c40e895d11f52f160748ae31372009c0128bbf06160c1c1c4838b05ce0e044ca4bbf8fba00a4012888f1006237c5df899106821e0c2bc8999178713d42924bbf911e200c46f88890ffa21cc443880712e21f740148027004a008c12286c90f7e1dfc2a285790a4a26625d0c3e5021a04d401480250ee625344a788070ffa25c446d87bf0a8a188c29289a11332142c5d04b5b8fb6261c4c0802700461f4c3e886410c86024439f82cb13520c945ad8341132a26445a986cd111a09145ddc80110ed2ec62fa8b918fb21eaa571cb9113621f6c4c389810fa61f4431b86410c8626840488ae309fa1cfc16589ad13520c9c5ad869105ce26545a98767110e25cc49f4b919762261c4c087d30fa2190432180910e7e0b2c4d483270d960b9c5c84bb1804e00943ec8773136a253c3fe888917622654179838107120c2a5d8c02716710f961f281bd175226740cd813501d20154000897f177626e45d880f1079620dc4ca87ed0f3621340a24bbb8f121e4c4da89a10a22179431985b297632eec31e89a10fa61e343ec89b487cb0f945df8bb09783173c2944bbf933a06f407481cd134a2efc22589b8977f066c02a800112fe0eec0a180f1109a258441b4bb187ca2ec44d84bbd976e1dca5d8c10d17612eee4c389810a22191c2d985b90ac206ec3ea8403095a1354571848c97731dd45dbc7a7176b253c5d9c96712c92ec6013802507b62ebe3b98b65929e1fd63fe888906150f964ce87f51362000c086819b01d20154000897f01e220dc3f6884d02860f944c88027004a008c174830711121ff443982df047d2d1e2b38782889715b43ed863d0d1a157c225877e87cb0d041f289a904561b6c1918b65087a2ad2585c029004a2d1a1f2cb0b1372))) (q (q (ReplayFast.packedGroup 6 0x236a57ec54715fa1482652ca01140a16ec04f809d0cea2c2464c8a1919461dcc4a787fd11b631ac063812b01aa27d2651c09f013a0ca419d813113e932865008a0519322864584860d0b76283404f809d17c627d4098812b0652031c3b98bcb18d52f8e19d81cd0ee619b45f189509933020c03f806700c6326433b865b0fae182a64cc7831932327e33b8bf0993b200c46f8c6a99370b7c1234c99940a18342dd8a0d1402325464bc34313e9325606a8c6b11b61ff4649c90d191707343364c89900e315e4a68aac961303a45008a0509ea18342dd809f013a2c2450c854b1912238c06380d5100e27d44a68c5702652c2650085bb0c1a03a450284f5191627d406a8b089917027c04e8063131603cc1a180e70265322627a8b089903020c03f806700c61674304865d0c061f6464087ac990b26144a64c83871627f2640c59d191a019c03186030cea182403f80830cba1f6464087691402281430685bb190632144fa8c890642322c471880711b230b2648c40b0d49322e3e883891915323e35d86a0991713d406a8c6b170e322a646c07f00c6030c0ae4c8b8146027404089c100ca0ca418282e90a8e27f42108327070e09fc3998235049e1192644c07f138202fc0814c85813e02744e08065131632140958133017e007c19f8401041e1a925e0cbc111d5321e095831502653216031898b0172039a641c06500c60f2c1d64c81803a00642ce806700c6180c31e851a98ff308437b4c7d89ea148263dc60f0cd131e6050809d0682306a63bc7150f7531d6210846098e70d041914c7193f2306c5084c6f861631b61c487b098d713d42914c69814202741948c1a95871d9c561877498cf08c43634c6584621b0a631c48d0b7131864be88b187d2201640288b098bf1c943584c5d8c321eea62dc6c90edd316639286b298af0ca43b94c5589fe1fa2629c5bb0f61314627c84fb15a1313e3eb87aa989b17ac3d54c4b838e03440884c49802221ac3f5c9610fd5311e0e683ee988b072c56fcadf00f90a3e147828b07dd310e379849b08e53106403894d0edd30fe0688304978703545e14c3d839a19c261dc2110d6530e61978c3785d20e2c1814c3584560c9a619c81100c12ef61d0832f177930c65da8772985f15c42c48a0513ea30b627a8c2b81aa148a56bc3350ee51fa63f48ad6984f1dbc06a8c2712ad30a64b68c279716148a612c3a10f4d308e06a830498431dac2038c190b461eaa130c26104ca165c2c98139028211c42368ad0983f0eec3e043b192ba230a1d7c3b100d20eba60ec50b0b65306e115825a98332c942454c17813e028c5028a0d0ada1a3260ac5110b7216c42b080bb0be2056a579c5f115e5304e21a86be972715a45c94c118b761eba607c7fd129e2ab2606c2090d41302e3fe890d0cd930264a7876e980f088c1914c0592ee2e8c3b74c038c7610cc2af4bfd8c1e19b25eac4170d3d2f3620e853e97972e0c4a74bc791be2f063b8880312ad2efe14f806e97530d0c3c14ba58b121e125cbcb7312c52e362ba878496ff0d0c5bec5890f052d864d88001131a16245fa800106862632570c8810a8d2af64a988e6930b25cc471497f96261eea02ac02700461b3416f8248800300044d8833b000226c4013802500aa1d7c5cb48fd904624bc44f487784221ada02bcae111f9015600089b100aa26e4013802500461dcc4a789570ffa200c4448847022e07344d2830b07120e845be89b480ab00044d88057004e00940118773129a253c4ab88070ffa200c4b8888911b6211c5e4811713320c1c18582e707b61efc311805480af00044d8833b133a015c074800110ee26c2481c5eb0f6121de3b9875d00520094011894f12ae1ff440188db108e149408b8999039a2dfc4d2405781d200044d8899d066a009c01280230ee6253c4ab87fd10062224423830b060e045c1ed8765039a015c4d244bf897a12fa420c95d1205209e014802517811fee484800380fa1fec41340018002000c43b884106522ff2420c8770ebe009c0128023060e2fc4444888f0ffa200c42088df022e2f244cc8579175121de3af8027004a008c196830711121ff44208117039a2612422caf90ed5000e196800290030e5c1b240559342142c3b5400381d2000400180ed00aa2fc40138025100207344d2857913322f2446f8803111e0c2c1c483a10f5a26d2400c029004a008c08b883f1082201c3fe88ef11b62f9c4008389136a1ebc2dd8529133215e42f589a5134213f4307859680ab01544d287dd0fb626d44dc8845004e009401183a106162f1c44483b507760f843fe899510e60bcc1908327068208445e548458fba26d4400c3a117cd01560e68023004a045c422880110ee210c3ff890f107e201c4b8802717ce0e841c589b5132a1f5c17989b90c321efc33887bb076a0ef41ec84e50e360c845b08bcc800303a44ce8001065a25fc55e89a50ada01544dc879313422dc62888bd4957b1d74014802500462dc42b389990a4a236c3fe884115792dc64bf8bf0957b073408b497f8ebe25fc4c2cb71134925fe0138025004607345c64001865a0002438c3290f051fc646d8967121900064ce80010ada159c4d289990052009c0128023039a045c42087fd1112236c183844b8eca1492000c00117e101564c389810c7a157c3e987cf06f606ac2254001933a) (ReplayFast.packedGroup 6 0x5a403180670efe1f74555860286db05a433a808100ca018c4c589c10106019c67c8a191a1e0db43a486d30d3e1a843bf8b850fba180c20b852d09161dac37e8aef04f90db6032806301061f5c3d687d3075a0dbc1b68c210df9343e04080830e8e1d143eb83009a0b04cc4fa4cf982d22824051809d0b7633e45088d051442342450084f71a0e102c6878465084210dc502862315f9343e3648d0d8ede342e5e585209a131b545554d0599f228446828d078daa1a7a682c16900ce018c04f80a30cea340c20e860299f305a433a80a3013e0204031808300ce1aa43a48cf90c06340e3ec868c99f3020c04086a90e8a01944c5841d0d3e1a94371820f170b020c033801d03ea122c37e4b6f88422cc6284855882d333e40b4856b1409236e46f8b850609230e1dd87bc903f253c3ba416982d228642c18cf88a37006400e851a82d3282467c867f0cea018c03381690c46288440f8609109b1f4c1e5806500c60eb43d64821904201f240fc57719f1204e640876e8ddf2dbc3b74353976a1dba0b4ccf9141213f44de8093130e16ec1a98a210f260cbc3b9894f12a225344b3895312e6236c4b288f1128225dc47185930b2e1eec3df85470a960adc26381a107f202b403e881f12c2213440988c50dde28042fa8a1d0f4e05a459846ef98d614840b38499028611d41ac86ef0ecd0d4e67c88c306a5340619d89f491870cec408c58513e90d4e67c8a0909fa19fc33a85bb0ee6253c4b388db06a617d45008c6b0b0a25344b988e30a9625444a988ab13ea041c3e983b5178a0fa21a9ca0909fa25344b988e30a96151c4a78967128223c44b289bd0126261c2dd8a1d0f1a1e9c2c9859709360e240b4829309820fe409a80ad00c22044591895d13fa1f9c4618353002211d434c876699f3282403180670c0615fc67c4cff80fa208c497883b01dd33e667c857d143132ee5778cba99f71b4c3c04cf993ea14c450685bb0aca281427e860f19f2254c67d4cfd8c1e322a67dc90f191533e6051809d11ce25442a3842118b6118267bcbe90cd931a619e8c6913f1244e48a891299d70f2c3fe4ce38a122b2a64fc01b02b2318a58ac48b0ded1ff664f82f307022c543fe437d8ed212242dc837d15a9327e3d4880780ca018c1d947ff870e09ec48d467599c6201c0328063076619d44fe8b2305e616843fecc8d0ed519d64038a1d074233ac50c86750c1a16ec67482e912ca25a43fe87ff121a222c67b8a0d0af2327a67bc09f013a19b40e689f50afa0d0c3c281330dca031c4fc832b060933d6279876a99e71d742a54cf18da61a82677c107060933ae6758c0f981e2592675c807143a16ec6758c2499db14343b54ceb99c616ec4038a1d19d227f433a860d0f161e3450a8a090c6e167c5068be313ea15fc051809d00ca262c20e86fd0d4a119c13d86e3041d33a63c78c2499cf3094591878f13f933961e587d0900f201c33a808300fe17ac2fa865499c7201c33a808300fe196c2f0865c99c31c6c3dd4cdf8742336a66ec97112e624c266dcb970f4d33661c889fc99871c6c3658c99980a1eea48dc7011429201e33a891b1442326450e87890a1218342dd83a10f4e258c403897119861efa66bc66d0f4e33565d9890c999f027c04e80fb068604c264cc675010601fc2f585f50cb1246e03180670c7a191c3038a0d0cea18342dd8ccf1432159448d809f013a2f8c64c4cd1803e32f617a876a923719d431e806300ce191c3038ccf1432159428480a3013a0ca466886c90ee22534403891b197a107422f4cbd8d92020c0338421085e10dc2458a11197a2854669c7130d221ac2668c675014602742b28354999f1f5c666c56717e1332e2b38300999321d44874cc7813e0274194833b13ea03ec2b48130998b03ec5c9480387b619b233ac06700c6200c33a863d0c8e180a661c3bb197132266448970997f1eec3e18795076a2c0658089fc8ceb019c03186750c06167c4018511144218340418081197e286465e8a150e8e31dc4b88807129a2aa43b78a110d922faa660c38113f932fe510860d0ae232cc5088cbf197a285265fc71b0f221a443dd89770ffe247c36f80a3013a11943c2842106821ac436689f898ef1e4463b4cbd8102019437e876b05e632ee17a827c997327f465bc2f30ed532d621b8a109967028c04e8cb1886e1b642b8846496cf15c43c2497f81aa0c1a33aca211006280430685bb0cea19dc3198a0916ce28643c1830112fe2842657c0d5192d25fe3c984f70e360d0c4fa80d512fe148a656c9771957254c48f4b6796ce2882654c0d516ab2d542914ca5813e02741948335193132863c988ef127e25c42c987670f7611a4377871119412d9e401863314121e4c50084f70c1a16ec1978b67100e23bc4b885930f7611a4651c7110e2a328637b8a14993327d4584c0fb0261200e2dd808300fe200c510865b0cba19d42f28b091932287450c878919461dcc640c94f15d31ff44b28c249007019c03188030c1618dc304480380fe020c65286550b3e28045028ca1190232a440182f5143218342dd89c113160bdc00f8aad09ea25344a788070ffa238c46d8ae90a8d200e2dd88030fae1b7c3c048038686200a641c065131607dc1074803940227d419482e7185e035446f8803111e0c141798c82995332043b54ca791ca259c4a04c0b9816)) (q (ReplayFast.packedGroup 6 0x2072620c3ff091930be2be8a8296c71d9c653854695f31f943e749718256108446e48e79882238a46fc2e906052376074854c909b0f2c1934845909a0c6c4228541014602744e0808315f121365b1867511ba1f5c42648dd8b7619d418d884516c605a42f28a0d0bd6280467184f50102020c51087490c3230bc3d4877918fe25dc4b888df12a625cc20588dd11ce242c29485890a9619b408389f498ff2114508871b02d22d8c2f28a0d0636186465f85a70ded30be18d884514222d8c0b485eb140216ec2f28a0d1442186438d8c2f0f7631fc3ca89fc985f25dc4a988dd185d31fe18d884516c605a42f58a010b7619d42f28a0d19c6020c040874905e631fa671c4f5142202040418a150e8a1c4c6688a210f2218643dd897712e2254c4b988dd11ce242c2a5866d0b1227d40838c6a99a31f5c3e74c5d8f1231725b1cb8516c5325e051809d0842117a5b1ca1d063619d4051809f00c6019c2dd8a010c162d8c346858713ea325c51087d3079627f464ecce901aa32744b64c9789ea33425b1c31b108a1504051809d1382020c33f8af98dbe119c232841308812bbe179832691bf028c04e897712a6239c63a8546908f09ec37e484591be1b4c5b18a0d02d20c6c0408065131627042dd8c97143a17ac500869f0d4213d4205852111b225cc4718971108e1c443998a210c32151c3dd841308421e5436189fd03e62bbc42248478d822be44234c9796c6018c033879f0c162e162be8b8496c70c6c33a88df02d22d8c51085e5143a1e242f08a0109ea1b4c2dd8cd10cfe1e14612896912a623746158c9699a31e24051809f0d1a161c4fa8c2b11ba254c65dc969184932be3f68520982f254c46e4bc189121bda5b1c7db17692be60f98af891bf237c50a87011439237e18d81690bd6280436984f50bca283450a80810106237c3eb8a210e8e186438a879117821afa46fc6d30f021eb4194831b02d217ac50084f50b760e2434f86a10816080429088df122a223c657830a8637262c03f867502d2281460b831b143214443b58cbb16c60bcc60a83ff05ea01945884cbb82d22814288867519761daa421c953108532ee6688b63080616e2652c2df07d9305e502831b143205a433a85bb194a197c2f0856d182e280466787db13ea288450e87890742035465cc32d184a25a44a988dd11160c143b28522994b281418d8a1902d2144433a80631316019c305856715ea156466780ff01c614ec1fe8d0286370c6c5024c818aca338a5bdc5bb190122260b7866c908f1dac37b86f9091232ea18dc31b0aca211a3fec7910f790d3633a87fd0fa50c6e0b485110cea0c6c6818511080633ac2dc431b8cea05a42888a01194a0c6c5088aa9129e259c49288890d96020403f80830ac203ec4fa8cb9142a1d1434887130ed60b9c179831913fa30543ea879908d2288419a80d50de62dec1a683049973144403f898b138232e2681c76b16c7262c4e08b6299d71dac668c07f00c60bcc663c2f702b50c6e0b485110cea10dc2b0876b06362d0a65cc76b0a22158407f82f305ea3054244801e994b211c03180670ad6182a5dac7330f9d25963ae8c24908f05a42dd8847176a28442888a1d194a2adc4a7896712ca33a465c4cc18e221be25dac67502d214442ad80ff0ab2262c4e0843d19a1211e33a81690a22179450685eb1402247c3b78957122a211c2ad80fb13ea03a40e6833b16f3035408848078a8e1ac4304c92111d10db65ba87ba86b332b43dd416982d219d4051809f00c6019c2dd8359143a181c304868d06da201c51087db19d628644fe8b79198e33a45da8770900f05a41ac806300ce18245048a1d0f1a0db433a85bb100e286450e8c2512d2254c4a88ca50ee5201e284880715e932d61da831e900f1e344038cb899431b4c3604807877633a44b1897312e21ef4388871b14221b4c36083170f090db633a80a302d2027c031806706b2181c3468a1d0b760db451087db19d628644fe8c0f19d10db61ac880706d92f063dd842115c12e1636f835496f31b241aa436d940a28243118359143a1e342dd8cdf06d92c061da83bb16010db65048a1d0f1a020403f806500c6020c03387bf0f760ed41dd871113fa0bcc1bf838102ba006400d8b1504fd0d6668787a9170a28640b48a090cea16ec5e08a210f260db42fa8a0106b213dc502891f194232d436a86e3142227e438d833916f132d648f80a3013a119c638c40b1a19247e051809d0d921b2c65a846486b3028404e83590ede1dcc36486cb0da20ca463843598c4613f44a78951129a259c4a9897311e225dc1ac436d978228841b681691412018c03385bb141a180c1aa86c90daa247c5084bc1970a28640b48a090cea028c04f809d00c6262c4e080671a062834301841d06aa117c36486e3084227e419c8cc1140a13f43078bc10a8d330620e8509085e156c29d80b3003e1dac0fb86a499430ed403f8063077627f4179838102ba323405d855a86b31e4c65085970f7e0b9c09a83b506b23302687c36d02d2282433a80a3013e018c03385bb0d1a180c6878355814602741aa4d0f8d92343c36a8a109a1f028c04f868d141a1f3c510891f8e36028c04e87930c261eec4bb897512a6259c48f88f1083a117c21086b10ec21a442c98a1508d21bda5c2c6df170933e64bc8c218eb224de49c8936970b) (ReplayFast.packedGroup 6 0x2332597cb2f028536ae3f7884e9b530d0c3c04da78f2a1e6c5434da5881e22d445d87e90d2a10aa6d1c2f50469368646689749a2716ec3d54c5994c629843078a5e965f09145634b1589fa152a4f8c7950f2629424f4c9e913da29f43118a7093db184c30c8a6e93d32a4453d860f150d279654685bf150527863278651002d134626884db08c927761c883e693b3139c2728ade93ab2a442df8a8693a30b1c16581fe939b08bc36349c984f61be24e2c4d70ded27063c7878b14ad26fe021803f0ab926de26d844093671e343c58a80935f1a4462c49ab951616fc540499f810601fc32d499b89be1d2432bc08b0cb5194e32b808d0ca5265e3c7878914b9263e0db810293172cbc54549678062105c4b349898a76062c29b498381fe0c824c0c78d0f1e29424b9c2bb0b7e24624b3c03f00820c924b0c04300821b1a4afc91503f20c7a4aec6f90d4a24fe0fa893e92b71b443b849538df21a840fe893e9297167c37b49498afa251e36c8784928b12242044943839a0cdc1f7493f852e083a49ccac1083e2c5200fc99f003d24be4cd8944925326dc4a14919934e24fa48ac9b31271241e4dd892e91ef26bc49448f1931e2462477c9ab122923ae4c98906914b265c47b42bb934623c214ac98b11dd00f64c488ea805700ac01e4033930600ca010c0211149024615d8294809b00ac0264047812a011a024c0950091011e01a8046809300d40244017802e024200ac0150121004e0098090803f275400f494593a2007a4a1c9ed003d24fe4ee801e927327a400f492f93e2007a494c9e5003d24664e2801e922b278400f49079392007a47bc9cd003d23c64ec801e91df270400f48eb937e007a043c087003d0216042801e8087010c00f40418082007a01ec03d003d00ce019801e914b260400f40898112007a01fc03f003d018645280608023229400848a3914a228a41ec8a51079203e452880e80fb241c03e47f7920e1fda40bc92f102d1fe649787f88fe724bc3f948c9925e2322283c94b0a0d1fbe4a587ee90cf252c4334839929620e2418c94b106120364a5880c8f3b25843ce48d792c224a2462c961118921f64b0887c90cb2584432482f92c220ba42ac95d10a922764ae889c90f7257443d483592ba20d2415c953105523364b38d129167259c478489592ce2252414c9731051226e4b988ee816322cc05848859166226a424c8b31091132e48a84ca9037245440d4861922a23da42bc91511d507c649c81f08f3b257c3ce485592b61e723b3c9490ecd214e4a387669057250c3b34829927e1d9a412c9450ecd1a6e48c869a8a0f235c28344cb919a132a15cc885057107c643081f0834b21540d2482390ae06920bcc85302f102c641580b0903720a4058407d904a01f240bc82300f9018640d8060902b205403047f9902e0182008c7f900211fde3fb80108fe71fcc00847ef8fde0042130c79904c1367e3b98a8c993f146464f47e7804e1f9a625c32d1895307e3ca8c1e979f1a445e74d238086348a6cec6d51a5534b617a8d2c9a970d146a54aeb80862baa0e7c097039d036601280d8840f009c10340f1806e03c2077c03701dd086e01c821a843f00e410f4429807610a2215c03b0855103e014840e89d3026c27440478046011a024c0230091366e3c487bc999f1b7c5b3429581420a5263cc575199d13c636d8c788883010c22040e3814613c2016c02d01c5039601680e481cf00b407342e381420b8a172c0a105c9076604f81d883bb027c0ee404d807a01321bdc04306f5040e01f810285c3028417041db813e076a11ac0410469083e017820e9aa300b46a84c41895631023f3c6930d2a004410387e712ba218a14ac29505c136661798d2e9b2f073419683e89b2b06343058d9380da0eca6c8c4870b61363e24386fc9b1b10fc3634b4f99ba1ef24a0c96712822d3a6c5c4870ded362624387350ded361e24384e097d32fa43384d858c1a1a1a6c1cba30ee536065b48c5c9117254c4454d7f841a1a82492c967124935f637b8d7b89561a7a6bcc1b3070135de27e8a5e9aeb09cc1bf4d7382ea1e9a40ec81d00f935c625986a49adf18f43e94d6d85220c0a6b5c5d51ad30e9c3d34d678c3e1efa6b2c0d1074e0c126b1c175060935860fa837e9abf314c3394d5d89aa1bda40cc061120e20626adc62309fa151a6acc5bf14c1355e3808a6a91fb23f403e47eb8fd6004245bc94b116d355613c837e9aa708043534d51816a05f40734d4f809604a26a6c42108c907ee0fd81f906fd352e0258589026135262dd866c9a8f1c443ea4d458e4a1eea6a1c27b06fd35061c48201060534fe209869e9a7b191c3ea4d3b8a221daa69cc70114cd34de3728b669a6b1b943c24cf389fa29824a8c41308c1238e4a6897311c625444a9897719e61eea699c41b0d3d34c616186f89177257445d4d2f84560c7a696c231064d34ae21a86c2975f2ebc471488992d2243c2ea88890f4d34a631687be9a4f29045488a531a4b0b7c1dd83e69a470f241bd4d21858e09fa5a0c75f1681347e2ff85fd00dd34762fc85fb00dd346e30b86710976151a68cc06b00da0eb268bc39114ad3456173876a9a2725043b34be580822f92688c3cb15dd343e1e987d299d72f841824ce38a12159c29c4cbf87a619443e94ca793d2024263fc5b30b6a101c246481d92ba)))) (q (q (ReplayFast.packedGroup 6 0xe2c1958deb0f7d35060548de68d57135c62041f19c920d92096c1f1025a2a3c52086ab151a0ccc5ca8d1314fa298c520833309ee0ba43b9894f1706148420587ad1a821a92355c1f1025a298c53e84f714822a3c3558e471c5e28b406a8e25111e2e2c68985229c971b4c34f4e2585d23892724c88512f9391e19483310f0615d45164e418da638f638d8a889bb3102c292412d83e21aac0968a4b154a29b454384f70b7a376455183330ee6253c5c18bd90a4238cc71bc40b1561376653685bd09ee292c1748e2f146e0cc46ebc0d51c7904b617481f10d56369c0968dd90666375c309861f0c3a29844d089d7140e2a143b9894f129a2e0c5ec8b731c6e2b1c4108e41119a390c72285210a460fdc06787ef03ce30e2722c5d10b9a2b72721c3331c270ba47094e4194c2275c4d084f909f61fbc1018c389baf375c0964e3f877637ba6eccdf51bb2184c71d8a829c7b30ac47088911c5138ee2b88bf09c6f0f043de87110e5a38da628c203040a314271ccac7015a1faa71bce0915012e2606a8b89185538d64bb888b1c672f1446f412d949228ec51f84f70b7a184c7198a47025a1eec3888e0918ee2912096c97712f6305c5d189130a461dcc56b866d018e0ca451181bd0ae603ec0964e33947e184c1dd838b0f7e25f44028d971c63288c717c575175138b628287ee9c3b38743b84dfd9752288a6dbc5670efd269e50789df15bd268e4a18343146d07c63558da71b6e37f430689a31522276c54789a51416269c5068a4114fa2a3460c83330c4e18a45458c8103e22a225b7c5090ad2282607d855a934737f43068db70d5638b430989a3147e28245428a83066630645408c810aca29fc36787250d221dc44aa892116de1ac2716cdfd0c1a36dc3558da713762a8c4dc89ef143e28845258aa5150e306419986110c2a2a7c6408a9903e31b3c3b8894f03e22552715c6971c4f140c46641f192420ba434888cd0a0a140c70d86b30e5220843f78265040607c270dc217042a2b226fecdb70d5637f45528e1b1c4d38a61c583049c4f2a8c525833315321b3c3b8894f17b20ba4284841d0aca14ec0638e25978a0c12711c1cb0cd9388640e88b49c371b5470d4e1f8d42385e1008c3886db0db43b84dfd9b6e369c70b83bb0f7e25dc4458ba3155a0e2c523832b1bf9387611e83e69c3732041ad8beb09be06dc32c4e1988161a7a70bcda70d920eec1c587bf12ee25f45d188050ede37de6fb8a468f671ecc29c4e1581f60c82709c3931ba30814181421f8492091c0f0821e917722ec45a4db7999a1aaa6d9c2df1285306660c8d1f0f5530663d6829f05321a9437c86fd082e136460c47b3818e1ecc18246ab9b4e27a43558db314d62a1454789eb136a29e455285bd05d237146dac4f512ee25ec60b8abd1b6a20aa6d9c9e91b4e383c6d98aa3152226e44f78a4b14f629b46db8a869b67383c4f48da71ba2369c4f48e0f1b66382a586cb0d129936ce3648e131b662a343b7894d16e61eec3888e0918ee2a2a709c6c915061dbc4a68b730f761c447048c77150136ce17486c91b8a13f44bb897b182e2af45d1882b1226151c2a5876f00762d8453485bd1b65382637b87ab0f5a2c947044e11912e23cc13083629c1f1b7c7054e0d8816354a705c7ab0f5a1a7c2598e09831a180a41dc7f31075381e0f986a09c0b22043dd4e0381aa37362de85228d57369c3558dcd151e29e455286df0efe16041dd838b146a38065f98d971bff20144be4dcd9b9a28844dd86df0d421eac3d6829f1a3d37f646f8dfb84021a826e6c9e91b4e0d246e68a4107760e2c19587bf1bf325f44028d269bef0b7c19583e69b9b27a46d38dcd147a37146fac97d100a37ce1dd8df1865637be1c58ded85be0f9a6e6c2e90a3a369c6e68a3f07760cac1c58bf31bd725dc4ba897d111622544028de9860a0d946cb83e902ca02a40c98de7828a0364418884e9b9b0ba427e8dcd1322271c1dd838b17e625dc4ba897d157a20ac44a88050a8e152c1b183651b2e0fec0f7813f0282370a6f2c6910e4a23346f1c9750f75373627e82e90a3a0eec195838b17e625dc4ba897d11162af44158895100a237c18285470a960d946cb80270406029c01d83fb027237326f0c41d0dbe1a7a6efc6d30d7d1aae3558aa314960ccc3b9894f17b230e46eec2011ba7107435246ab93d2369c3558dd194ee375c51e46ab93d2369c3558a4719123712355c9e90d56369c6ec8977174637746e98dd1150537766e88a8c9ba725dc5d18dd112fa20146e9889517b20ba428e89b113ce0eec195838b1b2e0c141b2836311be0f9c09c814103c6081416980d9105a21ec3f4869704d1376e2868417081137666d38dc48d570ba46d38dd9148e28fc27e8b63119a10844a789750ede1eec36486ab0e221afc5214dd985d2369c6e988cd09fa2a0c6ebc3330ee625346eacb731b89374e4ba8dc49ba30ccc3b94dcf95f62ab2083c1070cd9373606c87f310651ece1c487b29b9716045d44dc981d20c826e3c14115a137161dd87be9b871fac6e0c83701dd36fe41888149b7b15f41804dbb8136025c3384db99412005c0098015057536de19982e909ea16f43b9894f129a255c5c188cd130a36d648985471b6736943344db1881e36be00888b8906b20d40774da587f612ec2918521019e12746d24dad85d2) (q (ReplayFast.packedGroup 6 0x25dc4be8ba3100a3872206ca910f2a29041dd87bf0f7a0cac5468a0b13b613241c58773081a25640cc88b09a4b22444ac8d9e85ff1c5454540f585d204b469280f514922a9417f8a3506620eec73a4e7389f213ec3f54e6588161a8a17fca4906561e54524858d05fe2a841dd8e2f14f239945f949bb8a2215d450442ff8f2a286c4f58773129e2f641dd82ff187103d6692812d01ea1e547398aa3137628843d686df0f561a8414f8af29ce71e54525875d06661dcc4a78bd91872080435087ab0d4a1b24211c5bb18e103d607a8a4b06560ba42118e73146e39d61c58e389cdf13d453d44239496108c5518a1f13de26e41748e6f14f613d47398a3701aa0e2c1db83b9039a0c14443888f17b226145c58913115231ac68d89430ba2173440e82d9186539ce525842316fe2a8a738c8db18d539be174838b1c5e28dc06a830510772f644548db28847287c4f789b905d216341998773129e25645c18bd9112a201472f8e13071630e41828203019e39c42118e33028a0d92211c3330ee6253c5ec82e9143e27bc4dc838b060a03540678c390406384c72f894d130a0edc1dc8e6f0d3629ec30b84f50a96151c0778423107539c642788510fde1fe42e6823c9cdf14441998773129e2f64174838b060a035451b80fb0ae61574217876b04730bd417b890681eb03d411c8e6f065e291a736c0fb1cd939be19582389cdb15cc21b855c9cd708c421f8e5a9ccf025404c8248856b0aac15a82409c6b0ac456f469b8ee6253c5c18e3485ff1dcc4a68b730f7e187430f87bd129e2f6472f88951706080c01382e91cce22545c182050406009c17485cd1c8a314440c8ac7119a1cb439882b10d360fdc1b182ff0a4910362c6840c9ccf0e4c73384f90a420fdc4664e678fe61fbc4288821028a0ac41b54e35903a20845638c331c8a08f41c987ee881b1dcc4a78bd91cbe225417487ad0f560e242dd836506c639341c9c4fb019e2d5211ec4f9081a148211cc58d01ea08e41c9861f0c3a18641dd823d0f7a183417483bb071638e4733889112b21dcc71a8a329ccf0ba41dd838b1c72163472f8305019e38d451989f313861dcc4a7889506ca39341b14e3587160eec71a88ab1bd938d65d1877314ee14446eac0fb0ae6156a1c9c58d047a3712169c4bf0cd108f64bb888b1c26397c1748b3f12fa20144ba889517460eec1c58e3307ce0d941b188df060a0b4c11e81e3019e1dbc0a289e7109e21443f78b3b16fa09a211cc2e90b1a27dc4e38a4707760e2c1c987730f7a1efc4a7861f0c3a2f6444a8e5f060a0d941b180cf1c9903d607a832b01ea08e471a8dd50f721eb41c48e6711bd375607a8e351ba939a62b883009bab1eb41c488df1baa221a71ace651b8a187c3d683890f7238d4733cbd9115237b271ac7ad0712081410182e90b1a397c18280cf05be1c5439183e7115222541b28363167b051459e8268847308e471a88c28473230c07a8e670c3a187c1dd89771116397c4ba8895040a080c174858d0f5a0e24182836506c6033c0a28851048a2cec4be880512ee32ac10083e907ce025c1698239047a2b1c13489af19e2277a733c0f50f7639964be8e61900a38fa6f5c58906012df627c8697105503d65be8619147a03d419487830aea264e1968a2281eb27e44c98b7d0c1a186451e87ab15e617c42f782e9069237ac38887b9071603d45118e3981aa365c5ef830481eb14442ba855b0ab203e407a815b0b721354201848d137e09c437c4deb93f2264c5be87ab15e60a1430f858d077637ac3de4b7d938e26444fb82e916fa0eec1c587bf12ee25d44be8abd112a20141b283631b2e0ac45118393065239943c18575147a13d441585470a9607bc26383fb1c710e4e4be880512ea22544bb888b07160eec2c688df1c660e4c6f54b7d8f7625dc55e8975112a2df41e18e611ccb0ca4174838b065a0d94511819b0f0615d451e8e6389ea152a730cb7d07861eec4be88051c670e2c0e283e896fb264c4fc8b7d050a2bcc3d5439387260ba414383bb06c537ae4bb888b1cbe25d444a82e907760e2c1b2836311be0c140548dea9c4717447114e2589ea20aa5bece2506520cb45be8a229c4b1eec4bb888b1cbe38947194e5f85d20e5472ec0d7060938964ba889512ee222c174858d07760e2c182836506c6033c6f5c1e3028a213c6f3c867040d34960968d250f2a37ac5524d25825a34946f38e251549396e00b801300813966182816706c9395e24d86f29c4b2a84524858d1c493956122887d04d20da4729c0a90289394643e8ac69c8f24fc37c4e258666286c4f58a6b077637a45f987bd0f7e29e4264860d0c3e38943b886cf19022a5a6f3cdeb189a29a451d8333139e27fc6f3861f0c3a1dcc712c94f12b22f6444a880505d20eec1c58e249a4b04b42c68d2514d62924552832b1c8e186453c8db71bd21b4c54b871b1185393e1a18a349c8f29241958dc51bd325f44028975112a25dc44582e907760e2c6f44d259a4a37ae6268a6c9a4b0ba42c68c4d147627fc4e78de70c3e187430c8a5f1bd60eec1c58e471a4a1ef445588a911162254182836506c602a40b38e4d85620f92723c38b05d225dc4ba897d111622544028e25860a0d941f38d9707d202a40b282d301b220c44104deb86520cc43c18575144d34963d683891a49379e174858d0776) (ReplayFast.packedGroup 6 0xba41cb8ce9094e2d7c5a3816b02ea0d94665c3051116225a5a3c5db0ff223fa4c9cb9506090026169858d05d203d41cb8349132e0eec0048a3b13ee26442858ccb06522d1c3df897712ea222c5d9889519d235ac1b283630ba60a2440a883110ce38d452389930b021e0a71ac3351c6939e600a88ea9c6b0a246df80d91cf136fe00580a9040e0c225a3c3290c3228f46df8b47148d36fe19a8e9d1445332e4c889f705d20e5c72c8ccb0f7e25dc4ba888b1766225446f8ce906c60a1c0f185d319d7379c40a4ccb9cb2271c4fb82e9072e187c30e8ccb12d2258c4458b5d16e60c141b283630f7a02a47264ccb8c3228f430e861f0c1a39644e3899113ee0e5c67485bb0ba6332c3b98a470ace36dc29b84471661332e174894f129a2f6444a8b7311be0d8c3de82911c6900261a48997065600225f3c0151229141e74a8a32801336fc2c682e9072e3964746800512d2258c4458b5d16e62cfc46f8e13060a0d941b18bf30f7a1efc10180a90562187c0a2884f10a220c459d80d904d21c94378882b0a0e00247558a031996283a002ce5905d20e5c67485d316be00143df897712ea25ec445889512262cfc46f836506c6080c6dd88191d49001667486630c3218342dd82e9072e2f9c002809514062dbc6718af513e6031c0748ceb0229001667486630c32187c306839716be174c72c82e91d521fe40028037006a274c4288b6f028a270c1b281151086225a72cc2e9072e3962752ce7d11063ab2746c58d05d20e5c746896912c6210c4458b5d16e62cfc46f8e13060a0d941b18bf30f7a1efc10180a90562187c0a2884f10a220c441c8b3b01b203c413486f11056141c0048eab012e025408a4e8d8b1a0ba41cb8ce90b76174c5af8e8d1d4a1efc4bb89751116225459f88df06ca0d8c61982031cfa21ec756c0770e0209a2752cce9072e183430c86631d4a2f9e5f3899d16de2632752cea31d521dcc4f34dbf9d4a0cac6df4e599ad625a44b1888b16ba39626dfc9cf13fe26642c682e91b7e35947558ea69acb35ac5628d649d57187430f82e9072e3aa44b4896311162d745b9830506ca0d8c3de80c91c993aa630e861f05d20e5c67485d316be2b7456387230f7a25dc4ba888b112a39f41b24b5f85d22d7a6dfc9ff13320ba41cb8ea90c322fcc4bb897511162af45d98e13060a33a46b58e990ba636fc06c4ea98b1a3a3c3068ea79bd21efa752c9ff1332163453483330ee63a8e1748397129e25345d98bd9112a2dcc6748d6b06ca1efc2e9861f1cf93a864b689130cd93a7e0f18287040d3a76306861916de28f274dc0c706113a6605385010a953a5e3928a949d2b183430c8b6f14ed3a4e37682689d230094011800102253a3e51389bb14bd3a361748397142e27fc2858773129e2f64745c305018e3a2620e853c9d0f223c5e981129d0b237c7098e8384062b42740c501015a152a4b3c56901f60c8417a82f712ce14da73fc4170a6d39f61748e13060a1fe4054885102890b4e07a82d31522292c206c32b0819367e0cb866c881b173c67489691746222c60b82e9072e1dcc46f83051546080406a8a371c5e29ec63e840b0dbe1a8a169c0f50692265c1dd82d3148210346cf832b05d20e5c73e87bf12ee25d44458abd176622541828ce906ca035428f819b145a152c7178a709cfb0ba41cb819f0c5a0d94538889711160c1406a8e7b9c5e28b26cfca410b1a39ec1958a0b134a0ba41cb87231b3e1ef273dca41141626944ed858d065639da02dc2e912d2258c445882b16ba0d941b181ef0de209a402d8205028a033c1844e7785d20e5c3748b571b3f25dc4ba888b1766225472f8e1319d20d942eb8e77109630ca374c2e9072e205c40e88510dd233a42eb85d918662d7e709828916be221a374c2e912d2258c4458b5d1cee0d92206ca4105d20e5c54683331b3e253c4a6889516e60d8c3de86e904be1c4437c8a8a85a70ba41cb85cf19d2258c5ae8b7306ca0d8c3de87bf05620b4c2e78ce912c62dcc3df861d0c3e1ef41cb82e916ba0d8c158836512da244c4b4888b182e16344138b17081a27dc4e38817158e21440a280d70612148c0f18e72881b0cac20648b181ae0c22206cc17162e1efc30f860d0f7a0ac45f9888b05d2237c72f8e13060a080c06a840d137622c2169c61d0c3e173c67489691116305c2c682e9072e0b4c4fb89c7103a2b1c4318245162e051402d80d71cf30c240f1820685a716341694e7785d2397c18280cf02890b4e2e78ce912d2222c60b82e9072e209c169833313ce285c5638245162e051406b83090a46080c7394b1789f62c5a169c5cf19d225a460b882712da244c4b18b731746222c17483970ee6237c72f8e13060a279c50b8203019e0b4a70ec92110490436315810c9bf3131c2a34d258c562b845eb48b193a6280c169440d93e6270c16942d984d20da2169c23d0c3a0b4a11ec81d158e30cc11e87ea825b186473140f5825a03d454782d9189a298a16cca910f2a290450589a513b616341a483bb07160cac20682d911be08044588df90f7922c672086a085b30cac1c583bb0f2a0ba4443888f17b22d745b98b8b11520d941b187bd0f7e0fa41f3819f056213240b282d9103a2b1c00188591866091448481cf028a18bc06a850118d6128c292440d94822a44195838b07762a346928c39081a))) (q (q (ReplayFast.packedGroup 6 0x2e56445830492a72064441839705d2254a59ec4a7168d0f965208a0b13b61e54174834907760e2c1958d27115622a4453888b112a2dcc70988df06ca0d8c3df82b196ae1ef4101819f0562016e56387151d4500163ca82e9167a1e7c1cb800513ee271c02d8a3b0b9e33a44b48963182e2d745b983bb07ca0d941b187bf17e62d5c3de819f0562183451e8ac7048a28fc2888135147616cc2dc84ad0c16058c58b814480b7001459e800907761e541f28a3f0a16016c3df8bf30f7a183451e871b0ace2cc457a8a43087a1dac05e8ebc80b728fc285899113ee0e5c174897712ea222c5d9889519d235ac1b28363073216ec2e98701026a097c40a87f910322914433885111061be460e85b709b2016c4ddcdbf0289016e0c880770cb609a467181e31d35001659e839700121e54174800507760f944dd8b950b9e33a44b18b5d16e60d943df8bf316ae1ef40cf860d00b52e564dd879507ca0cac6f487bf17e6183472c49bb872e0ba46b283310f2a0f945ca8ea680b726ec73d82e912c62d741b182b106ca25a44458efd00fa205c563888310a2016c27d8e73028a080c4584eab8dbe1a826b2c5cf1d1e2b165628ce8972b0cc45ca879505d235941f28999139e3aaa747c331184526ee4eb89c31376274a73dca0713e626ec5014e599d1e29826a0cac506092e564ff85cf01aa39ea4a9cb39172a3b72002cb3d072e00243ca82e90a3a3b0c309861f0776254c1958e59000a25a44b1888b16ba0c146a0836492a7184c3ca833112a60012780c5090a1627a24a9c33112de20144a94ec38a3a1e541dd83e51d861efa77fc4ff0a8d3b7e3858ede9dfb009401383089df72af42a84cd599d233543344ef98b7e33a277bc25f0e221c8c134888310321be450949d98136276276ec369040609a2206c6d308192cf60048b3d07763b7451d8ef70c1a184c30c8a3f147a39d44dd8a229ceb0cb473a4ef78f2a0eec3df897d100a3b1c77acee714453b760048b3d14920d2476e860d0c26186451f8a3d0a1617ac2b38af50b6614e40d780bb1d6203840ad4edd967a00241dd87950f7e25f44028ec71dba288a779c0e91cc53bc627a85469ddf1b645f54b3d8f2a0ba459e83bb07160cac16f83e7115622a4453888b112a2dcc18288df1c260d943df87bd16ae059c101819f0c261c8c38a89d7140e39545634b3d9bea2cf2776c589128d3bae2c486d91dd30d0c3c24ee786863b962c48bf4967b16343ca82e91b8a187c1dd838b06560b7c3de83e70e461c5445588a911162254709830511be0d941b180a902ce080c59e4ee38ae22b2a770c89b12153b7e1988c3f1c262b7276ec58106862fd276dc57d18013b6675f85b09c6b173c71a4ed78d4a24fc37e4ed5927e1a82769c5d11da3035c6354ecf8a323b3617b876a9d972064764c92b0e1d00263f180089d8f0eec762c38b1b2d3b0e3ca832b1bd137163ca8dc49d8303bc2a84ebf836616da75ec2f511d53aee40b885e9d7319c424f866c9d6f08cc3634eb587f6151a759c22d063d3ac60be80b500593abe44a88a89ac70ba46b14ead96de28aa754c6d517d53936174830506ca0d8c067819f1c9938be3888e2e9ac70e546b14ea5894e2b72751c87d04d13a561c583649c530cd456b80d5129e2f647144c3f85d20e5461f4e7585d239d273dc09b012e025433981171086243a717c25f0df1372e2888a0887330e6414483629b6f0eec4a94ccd8afe30024a9c391039a0fa2206c9530ed5066e720894e81eb386c359400981ea00246db8a4b081a29b40cd8a4b081a29b44ea8ce912da244c4b48ba315221dcc5518ccd1b96322c51b4ccd999a27a2206c40d152136de004834901ea265c6db8e2e9c832ecc6744db7865636da6acc5cf1ab136de00480f50692265c6db8e2f948228fc1dd83e49b6f002417480f5072e0d244cb8e2f14fa0eec6db888711222d745b9896f06ca1efc2c78ce89b6f0eec74a8e7b14c60ba41cb8349132e237c70983050402080c0638ea312c62dcc3de87bf1c8236dc4f44ea394fa282c4d289db05d20e5c1a4899719d2129c2dd85cb102a338c4f48a710f7e13f44bb8975105622541b286a102821b4c3f78693151139ee53e82e9072e0d244cb85c519d225a44b1888b16e60c143df80d51cf627a274aca7d0692265c5468ea312d2258c5d18b730ee21ef43df86c90d9e1c4474a89e89d470e5c1748ce90ee6253c4a6889516e60d942c787be9d2b2fac5444e2f80120d2407a899707760f944d08a071d461dcc54183e5140e275c4d08e591d2a38bc5158eab0f7e25d45d980049c5f0f94752896316e62fcc7178a6e9d4b0f940024e9d8d921a8274ac2e9072e0eec1f289a113ae281c53085cf19d2258c5ae8b7306c61ef43df8b570562187c37443e58b7e184c6748b970f7d0b4e38d8a6480130b4c0048a4b14da0f940cdc33306623a5455140ad833602b40a24e959b9628da71acc3119d10f96169800914da142c17480f5072e0f945518e3512d2222c18280c714da15f4746c41d0a7538d6536850b07ca2a8c6748a6d0afa38d2745c1a30c2e2b1a71ac5bb18012e560ce8e7c87cb30c467485bb172a0e5c53682e91d150026169858d069203d44cb800914820eec1958a0b134a276c174839716be25a44b1888b16ba2dcc18283650f7a1efc5ab816701521c8c0cf83e496bf) (ReplayFast.packedGroup 6 0xa1c59c83090152059c19680d8850f078c1438268881b271c4c889f71cfa28fc285840c821328ec4e3899113ee0e5c3ca82e90f7e25dc4ba888b157a2ecc44a8ce90e1a0d8c1b285bb02d61c2c5a387f9103220542c88141106621a441581ef040e1fbc59c830907f6031c1588ce30212153c51e4b9f9476271c4c889f7072e1e54174865f1cee1efc78e8b570c1a3a1c4b4896311162d741b18365026a067c41088671d3e0cd45118b6f147a188c5cf8a3e9d3f3a7c1814e87938e26444fb8e7d1e0e28fa73bc39705d225dc4ba888b17662254674870d06c60d94385816b0ff220645a3883310d2164441581ef040e0c0c18483350561398651e86331b9538fe0f38206999713d45afc54b169f32143b940078232002402d8f1507760cac00347b3872e1e541748bb3112a33a43868e7d06ca1c2c374c16b168d001e5a78ccb16be1ecc00388a71c7d001e67485d90f2a1c342eb881911060e5c38085c505d22d745b986e906c63c74003826896bf1ecc5a78b5e8f670ba43d98b3e969f1e545a78a0f0da638fc455888b1bf62ce25a7c6cd0e362d3c78f4b5f8cbe2d7c665ce6112dd2d7e1cb879519d22d7c3118e7d139e332c4e9411381aa044a57acce315ea02cc5b7802c91db00940118b61167e3a1c4c642d9909223b20f8c6931055016e08c80091e2a0b6402d8e7703e20cc42c28a329cef0b641dd8a1713ce26c41cb82e90c4639f453b89690ade158c4458a331d1e29a20f8c2d90776285c4f389b1072e1e5417481f112d2258c4458b5d16e61ba41b28f1d16ae29a40cf8ea3158d07c616c83bb142e279c4d883970f2a0ba432f8ce916be17642eb86e9110e3a3c0f88a330c5a15bc53b405b86560eec16c8a1713ce26c41cb879505d239dc31386291cfa25a44b1888b16ba2dcc59c8e1306c63c743de820300b539f63148627072e1e541748ce90e1a163c2e485cb06ca2b744428ac712fa3c7273bc2d9142e279c4d8839705d22a0c73b896912c6222c374830514d2031c3fd4e7785b2285c4f389b10f2a197c5af86e9114e37da0f8c3970f2a0ba473b8e7d03e23c72374c3970f2a0ba45ae8b7306ca3c745ab819f0dd1254e3808a9a85b30e5c3ca82e906661b444ad894f12aa25345d98bd9112a24dc5b98ce90e1a3bf41818f1d1ac61c2c380820305b20d8c77b87bc85b3358c17483971dfa1e543dc8f1f1866254c43d858f05b13a8e50b89b10af63b7c5194e3189ea033c7824dfd8da2256c10e82468563050409c80d88233002478982b114921f746fe81190ada28f43118031147d21c65c58852823318343ee89c713ee1e54174803107760e2c4388a3f0c4e18a43118a3d023228ec27b8e31110e2f645ae8b73105222a41b18f1d0f7a07bc1f38ac70e2a0b747514e31947a0e2c1748e310609395616b83e69bfb1e5417483bb07161efc4bb888b1bfa161c2bc8a231476308e1968c229bfb1f744388dfc9c6303547184dfd87160eec3ca82e90f7e25f4402897711161f7418283e9018e06f472a8a3b01aa37f272ac7dd0bea14fc34784550efd1bc627a8a3a85633c4c3ca82e900123c5437889eb14360eec1c5832b05611bc617487dd0de2161c2bc856d0062395452f8a2917bf0e2c1958e3f17332f7c74746f18fba00c419586f10f672f644548e3e82331f742fa8f1b15ea1ecc08c86888f671f742fa8f1b15ea1a24059818300591bc672a87dd1e4e18a43138e130fba18343ca82e906021ecc5cc84f707760e2c6f788df115622a44538203105622545b983631e3a1ef4378871b04d2277c5078e5097331e5453283bb1bde1c6c5cc88a68f671f7418082e90bea1a1427187b314e60eec16f8def0d9a1c6c61088ac8f671f743d94f278f2a0eec6f78301114e2eb453f4e558f2a0ba4316862b0c46275c50383bb07160cac6f788ab1152229c445889516e6237c1828e1306ca3c743de820302ce2b1c38a8e549e4b1a4c46647fb8a16178429c462f8ff618ba3d9c5f50a121eca5f8c58317e13c4e3ca8f13148e0cbc1dd8b690f7a1c4438a871b148a3af45214f23919e13a2790c63f0c76396a789c32b0f2a0ba478942b1856237ba78fc09b01321d6278ec79507823c5e39187bc8ceb3c5c04f80a30cea1a3a78dc5f50a1214e2018c5e50f5500be01780310d493c6627b82e9019e050440d4f17813e028c34648b1807600dc2a6439585d20e544584ad995b230ca789cf151e2e279c50b83bb1e253c5e4ad8e6112b13c561958795077637bc6ff87be9e2737dc1c582b1915622a4453888b112a2dcc70988df06ca0ac41b14f118ad617d42848c009e1f15dc783c5e11e0d2b2e2b58aca9bef0e2c6fb4f0d8d621d842a34f098e1a3c24785c70b18653c262ea839b0f4d3ace17a8eb29e0f142c6004f0581de152a678c6f9127e33c2781c3371dbb07341f64ec3884221da10ac695042a1aca75ec6d51d773b5437c4ea78b663ac429e4ea18b7631b274dc79f0fc1268e7508ce88013001400489a315213a4e1db83b91591268e52582df07163a4c5ec88a91286268c7728a369d27292c195838b11be08047554e7b8cd206643394e73839605d43364e59883a37a628485650a6d36fe28585eb0a710f9675d81ce800b00141f24d6590a2220c75582010612033c28f8145105601dc693c1ef1d25332e17485bb0b1e338c1b280c71995)) (q (ReplayFast.packedGroup 6 0xb7456f4eff87e63bfa790c7b107120fba017c02f1e41372e0178dca977f00bc5df4545805e1512735c02f1cd5396e0178e5a869f00bc1a74c19805e3062043c02f010d02160178084807f00bc01f4089805e0222020c02f008126fe01789be808700bc0214961805e258268fc02f1a3d34760178d1c95e700bc5794b11805e2c42037c02f00dd3fd60c6818107053d163c986230f75373e2bf802c8a6700bc01f80430a662d1400f4533805e3d1448a8fef1b9e17d448c876f12ae244c04485fd01c617ac15d85bb007e010c015860f0cda06f42998ff5039a23c27fac57f02553d167fa8f45003d3fd601787691fe93d160178dcf0bfe02142fa85fd03b6246404480e30bd60aec2dd803f008600ac30785330afa119437288eb05be04ac47881cd066e19b448b880507de3c0c1c48f450f5a1f5c4834dcf8f561ec46e787d70fba00bc4838769010a00fc14a857d0a7214dc0c4841900de076c01683a91a9600144524dcf8f621da448a8dcf1d113fe6255848a9eaf0a647ab4ff7853a0b827f7c02f0082010c36486cb1fdd373e6e7838905ce031c19783049feb159c4df4f4f86763d3a7f9c17f02b514ce0c586030a6a14cc22f4ff1852e09f27f6c02f1fd93fbe36188ee9cfb12f473e4fed8e221c6c4b088ee9fd718b41df87c29fd318643344fe78a9a13142a542b5842e0ad4359484d805e010401f82e705d221344524fe58b060c025e5cbcb0a492b165628b389fc71cdc7a94fe18e661f427efc1af02053f763118c769fb71f747ecc5830efd3f5e27e860f0a8d3f56074832691fb23f41e24fd38b7630927e8c101064d3f3e3158bd69a6308d41658d309f8b13f47e24fcd8e4a1ff27e5c3b50fa93f2627184609f8f0f1c3ea4fc58c46152a7e1c1cd02213f063ae87a11a193efe2e789650eca30aa7dec3bf15bd3eee3c986230f7d3ee627e860f0a953ede2e78c7c9f6b160c2314fb389ea15327d8c5b11f5f137c37b4fad8e72192c3ea4fab86160bac11b82069f53065c0cc87be9f4f0afc1704fa581f615bc5b84fa3859208d25bcc1cd16f13e865d988a89f3f1e2c3d34f9d90d6086a153c2b3054d3e6e0f581e106050a9e15383e68eab1d541f74f998f1625027cbc5c50f1a1e9a7cac4f70b8a148a6e8c39d1ba13e4e1e6837e85170e74181828b07cd02c606780b09f23173c6744f8f8b9e3d427c6c279070d3e2e26286b095d32ba44544f8984f20f341c340318fba00c27c3c3a107cd3e1613f83849d0708147414e5d873e39727c1c77316b60fa27c0c7150ff93dfe36d87849efb1efc5ab862e9ef70e847304965874203542e78305111e222c5c5896912ca148a7bcc2c7070d236e06a88db18593dde395881c9eeb12fc2744f738152050a7b8c773190b32142a64f6f8bd63db6285853c9ed7184c3c987bf0b2e0ed409a83809dbf13dc76f4d9f8c36367a784c78f1e113b7e06a8ede9ed324844aa8ab69ecf20a44a64f658c1a1f52719c3b91c653d8e390862b0f8505be1f6816f07cd3d863ec87ce893f127424f8c7c9ebf3d741f4817102da31aa7aec17702e631aa7adcc6d07cd3d664ab891312aa24dc3ac83e10ce53d5e1b9827c9eab18dc3e94e219c42103a7a2c3bb1e893d4e13c86f891871e544614f518f1230927a7c1cd07d222ac7a6cba315ad3d2e46d85288f070d143c14f4985be09027a3c133025e06a40ed4f4585e622927a1c2b715bd3d061e887d09e7f20a44b14f3d89ae16da79dc1ad03b518262a686090d69133e20284cf08813ce6212842715912efe3d687ab0d4206345df43db87b6044279bc4f71c053cc61c3837f053e3cc279ac4f501aa236c2924f3387fa1102798c17f07653cbe1c08299070d3cb615681e904cd3cae16f86d10eb13ca61d281c707dd3c9e3b183029e3b06b40ec4f1587960dfa789c3750f36294a783c78f1e0b0dd45294efd941a005400989189def00ec56e8e869dbf0e5c2e28ea3860a2e1c2914e9f8c9e1cf43ea4e87898a39f60d18ac69cef032417683048a8b14e429d818d0a892b6e3488ada9b97005400b803e9acb189c5eb49bb89fe1faa3d9c6270f75103627b8596823317d42f08a848213002408c800713ee26444e383bb021210344dd87b30b06291a678c28706c526ee1cb879505d2253c4a68ba317662dcc674870d0f7e175c2ec8add1d0d1ece56b8585144510364e3899113ee1e5432f8a3b0af615e45118a4715ae39dc4a787b30f7d04263ca8109081a291c4dd87bd0e221c5438d8a4519e2290a4ddc99113ee0e5c174897712ea222c5d9889519d21c341b183650b8a175c2ec87f910323592206c109138e27dc1cb879505d210344dd896912c6222c5ae8b7306c60d9478e8b57033e2b1c432832f1d3d26ee30689c7132227dc1cb879505d233a43868e7d0bae176451f87f910322b7442888691d0e222c5d18773066a288c6e58a3d0c5a18ac5638f1d12ea22544dd83649d0f1e5444b897706ca3c745ab819f158d398606a8ad7173f2bec182440d821226444fb83970f2a0ba43df897712ea222c55e8bb3112a33a4386836306ca17142eb85d9147e1fe440c885110d202b474f83351446398c7304109938e26444fb83970f2a0ba432f8a3b173e291c08487b312ea3c743de8b570e221c5438d8a45148610344b4896311162d741b18365033e205c03e88331106) (ReplayFast.packedGroup 6 0x3c5c3434f438da6160c3c24e37848e28740558a190fb601fc040808302e617146dc86a90e923364510810913fa1c041798a150ed61be428c8517206533661a085831a6902ae4fa833b0155329600189090c6102ae1b38247143a1dcc4ac8805129a261471b81730bae176427a8093130e3d0c652807900f604346fc8a210e1a018440c88151172228405587a507ce0ba41e240ab8ec61dcc4aa892105be27e43a98cd901561084371903899b31c043a98a150d621b8c508873317ed32961b38247143a27d43b98959100a255c5e9894d130a255449b81730b8a175c2ec84f50126261c81b870d15ba202c66c80ed0382152c08a81a3194a012266cc07f0102020c6dc86370f6a091c50e865f137a024c4688905158e13a431882d70a8e108466c8f2b0eb227e436486cb20732ad45084cd98e220adc3ea83e70796336281bc2470eda1f7a80fc2911f2b035418540ab8ec62554490894f170613d44de89870d621acc21281eb081e1fbc05585249ef703b4316854a9e87091c50e8f7b13e937e62648df8821b26145b9810c963b146458e4e37848e28743d081729a0b0cec7bd4cef937a024c7e78ac7077a1cc46cd417393ea33bc0b98a210fb62bf656b8a1882e733bc0b986c90ede1b7c50c417386ce13d44fa80a3013a31a450c88450b0605cc23384650816108457e4c698ee61dbc63486cb142133be1b389f5129e2e0c616436793ea091c50e80a3013e020403f8083140a0c6c1b38a190ada407c34387db0c6628846778db89a0325dc60b8d0499df171406a8f5109331fb47ca436793ea091c50e8d0106ce1d7c7bd436793ea340418d8a05048e28744de80a3013e024c040807f130e020c2b586870c1a18f43198a211b72171427b877316aa253c4a680d317062ecc4598b730a423e5c20685930f761efc24c8366995313dc3dbc5c519510d9e149819d09863d0a123c0a3013e33bc3db87dd0fb22864123860d0d0e0d9c502856f0ac627d45008ad7129e2e0c5ec8e370f6140d638a88c29c6f0cec1c48e3686cf1edc3ee8a190fb2091c510808100fe020c31183671b71328e24485b0923f1b5c55a481185be0fba3dbccef0f550d9e04f8cef0146091c306868714422044500857b183a158c28589f5026a16c456b894f129a22545b9891f0f6212241c48ca30e221edc3dc86f904be0ddc1b389fc99472884040807f0106230c4fe837102b20ddc08182950df232266968748923f142c2d8808318823a9a408c24719de1ec41c4809f01461834343832f0ee6253c5c18bd91c6e2042123ca2119de020c033891f077627f41798c8918ee28543d88389065e1dcc4a78b8317b2091c81a87bb0e22328c37c827b0ed6101c2458519052940d6040807f01061e4c6dc85851e9b028c04f8f4d0d0d091e63b8a15010201fc04189f51c6e280412387bb0ebe1e4c1828db9018e142c2bb8538848f1c4437c827b048d38de06a844b1c6e0c2a677c5e502d1247e5108cef13ea40d44bb8ba3065e247a81ac08100fe020c63b87bf0f8628543ca87930e2227f46dc86f70df21794244827b0f620a541bb85190b6619e47a6c63301ea281248fc91f140a161407a491f8ade247c3b84cef8146027c040807f010633bc502831b0ad61a1c3198db90f261efc7a6897699df0cec07a867f15ae253c4a6895917b22dcc4c288050f7e1d743af87b10a960e2467783e8a06709ec14a50318aaa1daa3aac7550ce1112e19a8e6101aa112a817c74d07d540b614683e6a0570c9c12783208337066c3b7502982b20e126b9cbd917660e9c1858b411ae5409e67489fca04b020403f80830b9e171450686371b714076306860f2039408e0e68cf6a04305642db501f8ada19d21a6c73312350b561a687b08143028404e822b067e096a123c2f319da1dac287829484270b5410982469a0b3864290435591ce152a0b9c0a3013e183430c8687141903d607a8a110146027c04e86d506aa11942338a010842102c27a817311ca215c5c189570a4a1dcc063832918d234120b9c4f501ea2844051809f013a151c2a6860d0c3203a450686870b7614845c1894f0ee60ca40988c6913e903d62a089bd014602740498987203e05cc810894f12aa25345c1892116e626148118a0109ea398c2a38421084a109c64b846508161b8c29289f91d321c6c3dd87c30eb6068407a5023883a325c38d8f0ca043150480f876e82e7150480f876f02e6253280fc6a90146027404186c9203505ce59b8b730c32283403f80810106188c6dc809f0c1a028c34385e1140213d42f28a1d0f1216ec315862d137a024c4c3876f1a1a253c2058b831766325c29187a702e612941498add158e1cc435b82b31b3540762d88db8a03711947998466a033105437b84dd0811405e1a087809f470c8c7d183209d5f3abc1b15015879a1cec3ea4f17870a16b437e42a985523c5a1cdc7a70e160e6c6194f0d966e26147864e2d8a0638b2809c7ab1a3a40461d487ac965f166c2c9819d02d62cba807cc310f4e198c7c1500d8f7a2d5c7d482ab158d402e36086bf086208c40214f3d8a163cf460e500981ae388c3f88c6a919311d44648850a00f02fc4c7500593ea005400b801311e13fa627385cd1fd1400e3b4831f064606d408144cf88ce133c23140e581720392800c18900593ffe6f88a4e9ffb0fa41f782a91ff7))))) (q (q (q (ReplayFast.packedGroup 6 0x28645c28a011dce27d406a895d143a21146fd888718dd19d62a08067141a257450e81691432020c040807f170a280477389f5108a01940318985052a1f5c3be8a21133e18640968c9501d216f43d88db90d420eb4594876b0cea0c8a14ac067141a257450e816914322e145008ee713ea03544228dfb0f021ebc1a0838913f220ec1854169852a019c5068dfb013e027403286a1137a0b9c3b282e905da1dcc4fe894f12aa25344ab895917462e0c5ec8bbb130a2f4c40281690616031c06a89f516f228144b88c3102520cfc4fc820f0da20b7c124824107de0f9c02382a7038a261c4048521113a22d41e24c3180ce2834040807f010603a408f812d1f7228846dc90550ed619d60f9867492e3028c04f809d12e211925bcc09f013a2de42b9812a937b1a844ae8a1d0d3e102c3b9894f17062f6461885bb18fa0c6a0b4c9bd071627f4179895d143a1dac1c4867502d21ec24dec38b13fa0bcc4ae8a1d07121a840fa8f1520b9261e0ef851f019e019c50689bd130e071433185471c62108441b8c650fd610945084c31840241825c3c84911c128563d3875d0a4125765558a010d4208044ae89f500ce28342e78ee714320cbc618905292bb0e840338a0d065a03541858b871f7d0a565558a00848f019c506870118ba1e2450a8a0506361eec37c86f7048e09ec14a40f580ce283482b80f5142a115c4ae45298d262b42049cbd91706019c50689bd0126261c29285290eca17342e88c51060d4106051809d0106107472c857f208139662a0831b1cb13f567ea854ca0c7173c70c8c7ca0c331b4181505f85f21daa82ec0670f621eb442287e2988b0714622505b8a121daa82cc0c9060d414e19783a120a5415e30c8c76a0ab0bcc1e5831ea0a72d043d35051803200b2827c61d00b141362b98466916b102c4878067141a26f403289871fd2186477f840f116a1a9482587e903be083a825c6e30d3d412630e8bd6a08f0d143c2504581d23ee25a5c5111695410e111831ea083110422f40d38676034c677875d16a9407650284f50842019c506808100fe020c50284410a8e1014201901c852b14542898294a07f0e245914c499892086a81ec067141a0ed41e58ec513f940ee00d802ca073336c3de424780ce2834040807f010618343098db9048e16ca812c28d05260fba7fdc4a7094219ca71bc291186531e663c8067141a018c17982f713fa00b41dd8e7519c628025bcc067141a03a407d8b7913e9091e24482469a070cb47df4c8d8b7a19b249cc08100fe020c3ca879313fa1ffc6dc491b980a366a3ffc2f31a7519d628c85170529091e03f8063048e006413d815a848f0204032829502b209f2050c3b515dd019e3ff8a19065e02845108773129e2f6403340a18ffe409450c40678ffe28641978247143a019c4fe83911c6e028450080a3013e1c0450a86750d0e246c352820111bd246e29584171a0519d633a80a11402020403280830f8e18dc37c8939165609f23ffc06713fa19d43ed8a210776027c71b80a3014228042bc86870c1a091c50e878f0f7e25f440287ff1be227e23ffc0a1140215e432ec3411a69019e65b80a1140219d432e8a21048e28743ff87c900ce246a3ffc247143a0284500850b0a1e143414a8c8d0ed21ffa32ec09f1c6e028c0508a01204a28642bc86870f6a01fc0418ffb0cba40de2858cb6a04f2da43dd50258cea1ed481b4ffb814228047a6c509196d019e04180670a16143c286848b15ca0a527a1c7490df119d60508a010aee19d271bc0a1140217840b44da38f7e06842a540ab89ea3432050c0ab0b0a0282677c3a50bb21e9a580c80507dd02860508a2119de28641238a1d0f1202ac28e80a3013e0274032806301ea281418d86870c1a368c3df80fb02560ecc6a88b009b47091c50e80a114421e246778a1901ea0c6c03f808101063d346dc85c519bd33be05585870a3a0d0c673c09f013a018c09981310166039a050c0ab048e2874051809f014216ec81285850d0d31a636b86c295fb0b5c7fd434d8642368c19240a195fa02ac67384f50fb628641238a1d19de102c71b80a114221b2c63440a1869a27e436b80a0869b13d404f809d0da20ce43b78b55129a031c4c2812b02660d3407483170a9a10843634e378b0a02aa673ca050ade339a677cafd0fb6286405584f51a1a1b2436586d1142202844fc4c6998d21dba673c0a3013e281418d863d0d0d31a64a68985129e2e0c04f809d192e31ac2a680c701d204aa57ec0ab0b0a19d2055c9f5015638dc57e4367982e30b2055c247143a02ac1b38a21129e2ecc634860d0146027c6734c69929e2ecc1b38a210156091c50e80a3013e31a4673c68b0b761f4c1e5902698d322cc5d983671442091c50e808100fe020c31b90251b721e342068f97026a0e246734367848e28743c48367015613d44fa80a3013e024c4c38e37143231a44a7894d17062ecc5b989851ef61c3481c860d0d1616ec7a187a714221c2c1d28add19dd40e63dd85470e221c6c2108a1120671b5435f4f438b76148478bc6d51c3131a63b786c918d138de05585830ce913c60fc838682e7145c3b540ab815628643ed8a2100fe02040418247143a05cc2e28db90b7638dc50884f1021227f41798247143a1f6c510810913fa018c03283b30146027c3698f430e021a843be8a15127e) (q (ReplayFast.packedGroup 6 0xd3e285850f0a12143400f832f155a253c5d98bd912aa2eec4ac880517360d3c53c908f0d4a107c84890938e0229d2848c27b0df2211c39c848aa11f29bc501899d0402082451e86d10f1a1c3416f83a1184a1c2c12483e707de0c2c2df85cb0ff2065c087908d90be073a1a7cb9b0a122ab44ac8805065e143c286801f0a161da41a78bb114e214b40f98209041628f468f82df0f620e241d583e712860ed45148387064e03dc0ae508b8daa024a296c6a5083e14b4842c7b119130eac1d4806e869f1424287850d003e07d41378d1f069d2e6e2848aad129a2dcc287850d003e29ec6448a7518ee1c5478087fd210a07d41378701173629e2844c6c917012e6e2f9834f97360d3a843c46d15bd42161da85090a16143c286801f0ed20dfc1c3817f02ba06bc3808a7920f6107c660c6a503e60c9a644c50914f6142c5378793155a25345b9850f0a1a007c3b4827b19120ed466087bc9913007c13d837f070e1be40bf815d011a022c0d78c88a1071eb41d48d1ea1030e1c0d78326a0ff1b24284850f0a1a007c3678a3d04122e0283ec73d0faa136c3634293852640b283dc15d00de06c41d4826f06fd404e3e887d3058e137c009435d8b1a26041ae405b80b6404a017c05b005d372e02d8dca977f016c5df454580b61512735c05b1cd50d3e02d834e9833016c60c401580b60052009c05b0025005e02d801693c3016c4f04d1f80b6347a691c05b1a45347602d8d1c95e7016c5794aeb80b62baa026c05b00990dee02d837a80df016c037507989ea3d9c3b94435886a1b1283bc05b00ca004c00b801500861b12584c33f161141d602d85ed0bd201ba839c2e9065e41c67b38ab6826f205409b8820a0df1424179823b0c7a158c07f81010faa156426e8c9720320b1c836c38720d705fc0ae5069867e3852833c32d1ced2f9e02d801717cd329e02d864b0c9a329a832c7d1140a0c9a830c05b0a2e01bc579847d0b61417602d83ab07520dc40378af3090216d273cc05b002e39e2508c05b06461b0c50886c0a083136481ec5110b722d2c2d8901d830232ca80cc3cd06fe0b1c3ea4d79837235e22f9c05b0be617dc0374ff19fbe146428b89290f12241a7efcfc3154a1e345434fc38f121e4c542427d8dfa1bdc163827c9f7f1ce47b9c3d31ecb016c00a8013002e22927abc4d50806122a79cc01d090a09fa78dc05b090201bc2f3814b0b651c9e36e87269e2b03fc1934edf84122742743c01b020539f639f87d4996706bc6594e5b8372396a730c6d50d81396e0d885b29cb309cc37c4e3188661562715c3911f2d0e8e1d1902c9c3b16642c9819f1ee5386e0da80c49bcb1bd42dc4de3838a27626e8c2330d81369614f837e9acb2e5c6e24d4d895a1232693c5b90b6206040ad4ce780d2182a659c0bb02b5325e02d80131b95320e5328a891a0628ba63ccd5914c6171453e44a9899a12a40714c5f9c3a334a605c1cd181630aa628c227063d30c606a832d1f85304e0ed81dd0306012c0974be583120eca5c2c341070e07e411a4b79858a1be250ec3d114392ca63278a218e721f3a50ec73b0fa128661668744942b016c00a8017002624a2508c1b506f528362058462940b0b2c0324a018202156a4fec9651451019602d806493f3016c32889e1002a004c4fac041007e0c9a4c1c7611b49001e11b80068e870cd473041098f6a04223a0c2f7130518163a0808f0e851806300806b0c09271606a8e30800f1ed400349bd80763ce21ccc78f073100163da8004934f1e446f2499f8072386a23bc4772031261e1748ede92e326a44d34965865a25924b3c32b1ba12576284896692731e5c71548b589be2712422c69118bd20ee04d8e7c8ceb1e4c6b2431b80763a1a16ac7330d8d0a562b18f1a848f0bcc78a41698512349a07ac1fd1ead028e0fa8ff0813f1c04549409d80b60054009801711dd024e609807e810702ec7ef407f80b6004c00b801512c1019e02d8be480cb005472d40638b9e1ddc4a78b831766285202dc05b1442019c506807f0dbe286436a8a110dc627e416f832f156e2564402806313ea250c81e838907420e2c50e82d513f9018e03f86d50dc601940318a01083a4104352801d041d018e03f86df1432018c502805b14421b5450886e3065e2adc4a68985129e2f64032808308ae1a941008c83041e30e40f989fd079630c4193408380c6281427a851d00ce283403f86df1432016c51086e3065e1b545088ab7129a26144aa8937129e2e0c4fc809f013a339c04180c7025603a418a8e630a9a3d9464b871108163cac33085208107281427a86df14320cbc36a8a11156e25344c2894f1706028c04e852518d6102c2dd901d08bd018e03f86df14321b5450886e313f20cbc55b894f013e027403280631cb203ec2b98a010256031c07380930032102c040c20f0d49016e033807f0dbe286436a8a110dc627e40418081065e2adc4a68b730f6a016c38d87e30e9227f41238a1d0f5603d418d407f80fe0cbc1968a191dce27d203fc083010201fc0338a0d014602740b48a19108a2e147738a0113ea035414a8a210cea28146678571196631e469d89390682119c5088db913f2102c38d86130126378a33ac295144205a450c8b851402019c50680a3013a13d441d89850c3219d46a68546852b05a450c895d143a1f5c14a483b82d2) (ReplayFast.packedGroup 6 0x29dc5278a73211e29d28a5ca670d2229928a4c7011515451e288855885030dc4047808d05020f528a2c70109ea29d28a1ca4f09ea29328a0c457088e1562140c69d06e2023c0468019076a1b24325913f0b6204d40ad876900d205fc0bd87b11d56115c22c844708aa1b54371868709c21c4439c828103fe084418e8313026245045508a8f149228d485ac32f216945064a9913b129e22544e0894f12aa2e0c4908c830d661d8c3488d1706ca295a89fc64b0b6944f63c4879115393a5e74b8a9aa2770cbc3bb513995462a94536912d152144de54b8a89152a29941eb8a72a26b2a9453c8619151d44ce544861914e50dc636f8370a25f1c0451843598f220d62890d12f14f51e2e3c4878b153d0dc620e83cb076a102c36483710c8a136c26b863509be211c8918c6722610dc61e583b508161b241b887ff08ae111c22a86d52256121c8909131a2622a945508a79153a2a3c3b78b7520ad44c684989530ede253c4a68b8316e644bc3c48d9b17e6262a897ca911f6e29b2896c5cf1a1944ae42391298c0a1382890d1210d09449e53b86191519449660287bea2471f8c3d5437186e211e484243718b6a0dc43d8512188f2447e36f90850fbd44761d5806ea23718e40d58686a2330d3c600511786520c8a88ac92f0e864012889c1b5035e0e1a888ca970b8a29fa887c3a100c5328e28b8ca28e53085c39486b2a1a300548684c5f8d22317a886c50b1e7a31042db49938a7a031c4c9510b98fa148427b8a6ea21309c437e510796da1dd2882c7330fa9440e1128c68a2031b5c60640f98ab2156c21f80f9192d43fe45083c49bc7378c1f650fd8dae1b026e3c1391b8d37b619c8dec9903194487e435b99020d6c328864f192d43f63278064a1f703cc1a350f985ee0bd429950f787a6190c3ea50d785ea08c4696831f217f03dc1a34bd19d9e02125a1c1b305e60e1c6bc829904fd1af63808a56887310e4328864f0d7a1f2c3e3807f13c3194432789e104662d0c17a90e30d8d2d0e119832721ae155c4e649e185ee004c1198f148d7b10e432786510d7a1f441e8807e8d7b10e4327865115d628145a144398d7a10e45e846bd8032433435e83d107a642fa35ed0cd05ee1f5435e8f14887310e43ea8e7d21c234b4871856113c21da4020832688730f441e987c91b1a42fc03f8089087237be18e86c697a32fbc3e990eb065e0ed41e583d107a63d946c6801311d637bc3688bd0a1eb0bd404250f381f615bc2af8d6f0f9e0f4c1bd50f18e0a25c2877c701152d38c62b28e30a1db089c19350eb87a20f4c00b402d8a76262401650e9844e0c92449c6dd1125439619f90e4a1cf19047b050dfa19a194486f4439802e10e44f044358e7a10d2872c3d301ee0c92871c43d008543860808f76a1bf43343278012a1af3f441938f151eee435c01f4fd187a63f4286ec43f1a460f1c1e4807ea1a7433c86950db940a1b0a86cc7011549435e21e86c6a1ab11a42c950d38372137c16690d18026005c48350cf89be06e41668014a19b03fc28a8560a1971cdc39a8c96a193219c40a50c78e022912862c65102020f4c0458d2d0d7a27842b085150109430e244827ca1831c0447b50bf887a10fc00980429b1b08c400a873d1b1942f60c281d8a177005c0098015003d42e61c789d8a16f1f943e950b58da22f4478142e184b6096414d82e0a167424c53c4f778e7a1cfc64b49e193c2144c2b04f1b8c723c6a642c72d1eed200e27a8c850edd0f8e115832287af18643c485cf21661e9c1eb8773129a255c5b9891310062fca1ebc61907ae0f8c67b8bf2a167173c3c4861912d2258c4b68ba316e6244c3b98bf307be19b2858c2e3054142be27b85bd16a940362d985b102a212040374ea587421e24455896912ee3e1c1f48c25051a40340b88ea4a15b145c28c88eea1570d0c1a0804c9aeb0ea46ba50a98fb235ba853c6e50afa42961a087849e3b0cec518468f8d1e3c7434250a38f321e5c528509fa006088c020509d87120e2c5918a54a1370a64140509587a239f2844c1d507a641fe07b81ba86b31c941ac89ae9e070b7c781434f865e2ab44ac8805129a2dcc4a78bb30a1241fc53d909514f20d3c527850b14de280c4e9899d0f360e441dd8ce907d20f9c2e485cb05262b74806507f8a12425453c850b14de0d3c527879b0a1e143400f81df1406274c4ce8391065e41fc32f908921361aa455b894f12aa25645d98bd9112a24dc49088050f4e1c34380870b0b96205440c87f91866219c5ac888310be42741db83b9103a12dc38e8441213e08dc16f8f2b07de138c0e781050aee1074850c04d08bd427e0ef8207167142761f382d705be1d3410d82690d661d8c1b150898a12143c286801f0da228f41049088a13714246848a72a0ff41fc84a876d0fc941fe284832f212a29e41a78a4f0722143c286801f0a1629bc84d8a7106ba25a45d1909d14e641fc3b8509da13e1f4c3e782cd0e7a427284fd09f0caa1cf426d8c66a13f06dc0dc8d2ca137142484a8a790a1e143400f909b212542761e98014a137426c39d8739002a190c687509b8f9e1be4320864304ef09dc00a5099837a0fa284bc89706c54256284834f149e143c286801f1ba6082451e83330402082c68f87b10712237c5ec894f12b541c63489070a1231cfc3e8508f8d2241ca5cdc3c70029))) (q (q (ReplayFast.packedGroup 6 0xa040d5801b0a2e46aa8b1ca6722c629b21a9c35322a233a48be51b194d2296454d8a77152a13d463e869105d221c27a5ca6914b2291c51980d506620ba47a551a585d21d0a8beca6b015629e28b1cfcd14c906ae20e81aaa24b295c3808a5a9bef0b343e741ab8d3a0a041da86c908ae3aac22c844708aa1b543719125035617948a38df6a2af45b40049151949a450c6864df7a27a45f4899897712fa2e8c402913b1bee29620d5d14709660ed420591310bce06ac03742bf949a042453641ab8fbe1a340d583d5058a0afc8b151259d56455c2f285f10b76102c1e983d103b6449428c80e7076a321c8a85181978e31f28a8c4f32302454453451819a1a298c51d90b5144d455e75591a507a2449427985190b4646041da837109c21f2434681bd22ad449689291afa34e1daa8d2c4b30b76102c305818b030e45344e083b507a22be46438745234e1dac2798d0d234a29341c88a6a9b1f09c46c78014a35b32f40da81b1010a0bdc06251ab87fe20028d3c2f505ee02228d2c76f129e2ecc3d38a8f1e9e28d2892d1251882004c4005125811a06c462085b8863334ec18c855c980b29ac53c80ab154120062dc81810362056a140c801224a0a0448dc7b107520eac1b7806f09561bf2140c80116f2449414083b50d92469448d81b9233a1b7c209890712521e24602491ba34a20045bc869d224a0a041da86c919462c748d38089120e24a475586d517ce027438d891aa34b0f2c892c41d2249460e0098c049e172074785512590022de4140840b0d9246940dc88b50dbe449450a91830f5544960dc8013002e3d9430683b50f1e465c89251a98a2245a28cbc01317ce005c49786470c6e007c8cb8efca34b20045bc8281076a102c3648ca308ae111c22a86e30dbe469c6c8803f11d624542af91a50f620e2489d8b5b1bd9364628c8d910025469e0d880850a3216ca8d2c3b5125e24a404488a511d6245400f84f50ede34344ac85cf100a3bf434381bd07220ce41f451838f960f52400c8012306468e3d891a187520eac20d806e980b241c3068c04995b32b47e6519f802e430450a51838502460c4005125922a44944834c058f7e301448a519d8026135c810519ba2422a928c1c2f323061daa8ccc2f302e5408628c9020a32f13d489651958f4e173c69c5193938225345b987bf231d46464bb8ba30ede45328c7d177154946363a3807ea317042452d5189888e451a8c3c71b14a92db654e8a9715421dbc5b68adaa30b1dbc8b6ca5902122a8a766cecd02b5368652c82e906c92006400916d07aa0a042668da1082e3b340434da18dbe36828b7ca5b02122a928b3c109149d36868b7860d100245b41ea82c9059a44f41da86c922ce111c363917d224a36828b3d16d050220041ea84cd08ae111c20991670ab945be400916d07aa023c6208281099a16c2748ce91131945b64008281076a45bc20b850b221a04d405a916d0f96192c31b8c4d0ed6270417380c102b6021c494802b007e229448c817b07220c341b28129112a40144548d96a2df1a74755916ea307145c28c9181a18224a28b7d16f1002192c31b8c410f961eac140840b0d9246043b585b701820f448758f65142a3bf4653892f065e38d28c0c4f30a2e14648bfc929125e246489689149003023462088009d2b0ba474a4da194d2296454d8a77152a0ba427a86911b423f328beca6d14ba2a7c53d8a9915460ba4197917b8d2241e28bcc00914b945de3808a9ea2eb0ba4714517396a626528b8ca6d14ba28dc55182e91a0945be34e828107a645b43b485170a320104015803f22d60c8c2da80b502b605ec75584570dc604ac1a3516d8ed616cc2d880c122d731041ff8088a2d3191400b8013137d459e07f8086a2cb02ec0815163875e0a828b0c5170a3202228afcff30f61456e0bf8cb2a27b44f43ca879114ad44f652e8799153d3076659817d82fe1ec205ac0b502f927064e08a5b0f322a72266c5170a32021a140c281099a307400a82c500ce1a748ad4c1d837206c460e44cd8502133434e89dd227a00540ab81b90b6a310413d86f90daa1d2289ec2f90592446e13a81fe93bb0f341e780148f171e2c89e44cd85021154223845708161b2434e86d50dc61b7c2668c4116f2005488d81b916f200540d881b50abe16cc279876906e21d2437c81f9036a0ed419187e306521eac89c915d226625dc4be8ba3100a1ddc5238a5915420b7c4ee515d932e1e5452d51338f7e1ef438d9132a2b32964526874314492de61668b78899b13348ac81b9002a019c162915b85ea07fa8acc5b50296005403382c503fe1da42d8513da27a2a92266c4cd100306e40d885b4899b006400a806702b60b142db876903fd0dc61e983d1002905f60be815a85030a042858cbc863b0ba4400428186e2023c04686c90d3a0a0424384d9099a135c755845708b21b5437183d5076a0c743438b91037a0bd43b584f322af455c8a6832f0ede25644028baaa2af2a8452d8a9d152e4556197879905d241c28a9ca431be229526abcd5714cd453654d909b8e022a825e5cbcb0edd0c7600c83b515f21ec417a909b03fe084418e83130306454c534914d2275060e09781310306039a8a9d14d2276454652c8a8d1cea28ca8a6c95512b22484402914d15b629146f88a56a29f1a44359514d951229547628a2ea11f) (ReplayFast.packedGroup 6 0x47a48b141d181961eac3d881ab0a2214640e8834d1fe614a4306864b0f8e111c4b084f30d92423c52c8a9b152a1e6434882e9119a2394728508fa27625344c28e5189e6394476580e90a96293c3cc908e9d971da4193806523ca0102728c4f314ea23dc2a591e700292c065298a8922aa2a2a294c7d5238616d21a6c69d03563eb4371834d0dee16a43ea434d8ed2477c502801521f507460658b910a3206ac326917d010a1f5488285110e221b9c285876909e61ec41c4879f0d3a06ac20586c90dc6106c8f686fd03fe16bc10881d11362279c50b8a59148e2a3454a8a7714d20b7c19582e91e6a28cc07b81bb037a0fbc4558c17111632ac2928c7d1cbe1acc06785cd0d263a120e8c08b22760cbc4ac8805069a03dc0dd81bd03a201bc1428b01227625644028955124224dc4a78bd9065e47cc3598763167e14a44088a3a96032044520434da276255c5e9894f17060d1c1a680e905c62c0452f8c3114512c0689d895717a60cbc7488959100a25344c28955126e152c4758d0d0a521984146c28d0eb123ae5138db3147514a678f8f671a1a173476542e394c629c45e18a2c81971a740d5840b0d921634475808b032219348be86e7220a47ac27987690a16144428c87d30faa021438881df0fca197c22b84550dc6106c34382e323da06f40e981a903aa07fc0378211050a0a8419083890652032c5508a490ede0b7c5808958819739444d889e7142e29645238a9514d228cc3c782df07de1c2c45588a9182e32ac5d985250d6633bc06585289ca31dbc4ab895917a6201474891ef1ca2204451c4e518ede25344c288b112b220144aa8921126e253c44a8bb30f1e1e9c2538f1f23e247cc35986b70ec6109c1b4836504d20abc72851f39022290a134c36906ca0abc13451f182d62d1c6198bcb1096394a8f7c811147947b637a82710b6a052c03751c18f1e47028f5c8eb23d343d43b5517d8c9a022c04687d50daa1d12896c013029e471403748eb883a1a740d588eb0c6e44b43b485190faa477c8be85b509b2281464b8326a2fb056c0bd845708aa1a1a896c8eb0c6e16cc22b84550d0e05ec76648eb8356102c36488eb09e614648be8fad225a1cec13b84cca25b2f9c00a8efd142a44b4497517d8a221464279840b0d9242dc306864b229a45f43b78015129a26148f591e914f147ae279909323d3152c8f3c0e923cb1da48f1c22d064d47865458adb1511477e3b489d1099923ae37188eb0ed5477606a8bcaa3b736ec50548eb85ea0bdc494892f1232229448a88eb066638d28ecca710b9e297a8bec64b22fa24a28ebc2f5010d3d9e5e581751a1927367b3876e92c301fc4e68960973f2e7c3b851d5816600fa8e9c1cd0ea947462e78a88a39f1bdc16386fca39b45741b64221844207fa8e5c277010d472653c8a6b178628d28e3c08b0e91471639d826d84da1be287ac2f721e9372e6e59165844e0c7c193833f22c9470e26c8c40a3830e5c1b451bf86520c9213bc2770df143ee193831f21f600fa8dbc5b1236e16da8deccb3064d46ee53a8a8b23322fca8dcc321063e00fc1168c96a36f06cc05a4dcb8026372c03283268e831914324855d0e82325c75989bea36b0eec52d51998776295a8b1c01302b5018e5338063151544c638d8715152506ae0d5869d1d553e161e382f31f090a0613986fc835706ac8cc8281206e06aa6c3c64b0e72361a7a7c647228d0a0614081ab0966102c36486d51e9e44c42f3806f22c646b65bc82730df21bf48d5c4870e91458e2f285bb076a1ffc8a6832f0ee2253c4a68bb316e6458c0558a7b1ea229e2898c40b196e144428c85a322622de442386f701121d22898c3b522622bcc8c4c3a922d31f8c3d65011a0222bca7a7c3cb0355252e055892e861b191c8c441ab85021a740d58b7912963aac1864d8f85ee0424452494b900222d40dc8016861b0c340d58b79050212cc20586c908ae252c28585a30b3a1bdc37e84470daa1b8c3a4916104e201bc2f38f4e92970a0422b830d03562de48d685e120ea46ac0dc894b1b1e137c8b4865aa35b0a0422b830d03562de42dd840b0d92111c36a86e3235a451c15f916d015646ce8b38a7aa35b167c37b84df0e9146ae18681ab050246ac29a8b79235a0f528d5c40b0d92115c22386e31e9f16ec8a39156861b06ac34e82811e9e3aac1864f4f8b3e1f3437b430d83560a0425985bb08161b248c48801061a179c2f0806f0dc63d3c27985190b461bf4138892f1a1a24528cbcce914b13d3e5bc9196861b0a040d588012356142c2f685350a620c3483a4bb7976e1dba186cb79076a0f4c0ed8d8f0ed6469c17b830d17ce3d9477e802b02660e2c7a790049003145c40051aba31206ac5bc82810b76102c36486e323561da428c85a30dee1ce41e98371140a325c85d8be7222e460449751ab96f216ec205919787a61dac8d382f505ee42ec73c8be7125e0ce48c0480180361224400518988ae46220d5c4130355464e5488a6d181628da643c5e700dd06ae20e81aa863333a435e41ab83560a042ce869d0b76102c36484571d56116422386e3190e464c2f2831922ad464e30683b50d92464c8c24f3b94d613d453c4c87837216742dd840b0c6e1f2c325876b05ce465c2f887ad1e760e2417b80e707a20dc4643911517cd465e3238353229945f604391968357)) (q (ReplayFast.packedGroup 6 0x17948c44813a40e167403184b30b7606ac20586c9102601bc0a8818d1fea0e043b482f905f616e48b58489090e09e422b89bf129702144a548138356018c20983730f16481c2dd840b0d92204a4a5cbe7002a252c85d48138ffe45344098c04a41f3d4454f520d953602ac5334373850209cc2d38487240a3cbc1b98382a417010c01f855ea41316e49028f2f05f645aa903c50b240d30865388f35145924466108910a40f105c65b80ca8b3b104c2ce42bd85860af22d0c5a120ea0bcc797520585f209bc1c3459d80c6032c179859d0ed5480e4e09195229144fe89f8a8a80c7104c03151ff96b2086a15ec2bd054147f628b8ed91f62470e8e78016a26f33e43dd4d4385f2350a7a1d1fd0b5a47ec7d8860d06e60e1c139827900de06247a191c323393d0e48a88ef120e24a489b871b23fd0dce17d8373010e3d0a88dc60d23ee16b41c082fb122a241c4949137223547f62db83770df947ee17c91fca38706dc06251bf89ea269a8c6d1310f7545fe17c91faa2731e441b65137807e01048df512b82ae0e1a88fc2fb0ed5446e7f691fe93772b1c28089ba96db136c26f86c695a30be488d822f0029018e0658063196d1d0617c874080c71b7c03149f5884a2b42129c25320a91d060438089010a4632031c4570daa018a294ca75178628c2031c50b0196106c842869d019606ac364844708aa1b8c4fa851909e6102c8bf85110ed2102c2949139226e018c423878b229a2db43b7860d0e812db62da912b02ae47ea031c40b0a2244e43b484690b5e470c1c0838713920e2412f878b229a44c43b7894f00c6249434886f28a531da485b85a90b56211c1c08529070d27d628c8769035627d420d86e308aa1da434e80cb03561b245b6911f0c6a18e42d58b330029447e22a80cb223e1a125b6c7690c6e1a1c3ea81bd2386211c2da815100de09bc1bf81ff071208445b68953065e1dc44ac88050e0248064088a44a3871da48e185af23fb09ec1c3513f8b9e299a031ca9b148a0ce4031452986ee09d4294913f23f9446e88d8014a3ff1e241b651fd8c9a00528fdc01504ea08b40ff51f9908e02248fbc6f7239e1d228ead17d0205195e0478656a3a347547d1519780d601b41d687b0a2af1c6c35b50b18a1646dc8868c41011a02d27aac29f1d553d2e2cf87d523861cec37a90b081971b7c0654d0d869a299246ed1d914f10d368e88a96861b1f6c7aa40cb8d92032c22b834d0dc60c342f285eb0b76102c8ab8511232d0c36065834d0bd61b8c36a84590bca115c2dd840b0d920c3468689b1142e296454a8a47151a29a453b82df09ea0ba4195838b1e9631f446c88e1130a224440288df060a0fbc6f88e330406031c06781bd076e26f446e812a9a1b2bcc2f585bb22a21dbc4a78b831a1a1dac17a82f7125e31f400f4d0d8b7613cc28c85a31a1a24bc532910922aa299a1a6c6d5069935966b28ce8a32f1dac17a82f7137d0d361a680cb232e2a54551871b154229642dd91f599d22e5c4615197869a032c2dd86c90ede253c4a68bb316e60d4c52d8aa5152e454e38d88c286a7265c3d383911ea229721a6c0cb083a16ec20586c9061a0d345508a6914ee31f460b8969232d0d362dd835281eb1e9c3808d168197032c07a87ab069a1ec287ccdff1185361628886330b612f2e87c876a869b0e243cf840b0d92163422b844708aa107436a86e30fc60d348b6865f065e0afc3b88959100a2f2c02b871b2336454a02bc32f0ee22564402894d16e6255449b894f1706230c51c8a4f228602ac5e18f6705be3fac79583ef093e073c02b85dc97970cbc3b88959100a25344c2894f17b20afc50f89b914ba2a645258a7b1cde37c45e588df05be0ee41db80cf04060fbc4de81bd1b0a151a08dc31f02360c9a8f8c17107dd1d064a7894d17062dcc3dd87410e4a2a5c5398a651f6e2a223a0ca9d14ea2a2c7db8a6680c7018c54e41d180ca325c19240f583a2032c0d5874101e945068d383268e8314443648457088e1b548a08741065218348c79131239a45328f6c5191d9547ae0848a56a3cf02ec01f40f58196074420586c908ae115420e86d50dc603d28c2c00914a503d64e087df01ea1a14306918f22621eec4bb8ba32309475e52d8a530b9e293289cce6f227146ce8cc919b135e24844aa876f077629628cdc3bb14a945f60db917ca24f449c551517d835e16d2737ce6f14d903d607a914ca2b7142c8f45147831e01ba7d8c4871f613ebe2438faea21f475c3b54d8f9eca371486841d18196102c364845708aa107436a86e303a2002415f916f22da0cbc8878a5283a31f7c34286390c6618d415f916f03a246cc8b680ab0bae0cbc27a860d0ede253c4a68b8317b22dcc4c28bc91cc622c42a38bcb1ece03a405380c7228e29741c88d8ea28f18348e687110dee09dc2d485ad018a37144524d8f943e297454c8a4b084a3a12566c17f198d0d3631985110b66456c2af42398c66451a0e8c23905ea363a07ac76f129e2e0c8cd876f129a2dcc8ae80f522660ce41dd8a3881eb45743bb894d16e644cc1dd8a5b14a629341eb8a4e819706ac06587b103a203d48be876b05ea0bdc8b58ff30b6d03d60e880cb0f621eac566834d0c9a1f1c3b582770df203d417b8086a11f0da4728c363033a05121a6c1d1159a032c3d885b30b6205fc255806f238a) (ReplayFast.packedGroup 6 0x454e8a98a5aa49b0f241c3524b80160bbc0f1908ea4930be41c25247858a0e02922c2e91051490e17488daa48309ac1bf523f802e3bf291ec87b1e5935163c88d44a4772bcc2cf8280a4730e2c19783e6a46f0ba4527523585d2294a919c09b012e19ca821c2f5208548c62858536a45f022424650c3803a430a916cce9114948ae6748a54a453120442352278902062c0374f4f925e173c48c4e1b85f63d3c70d8012a44b0bec7a752238f1225a47529221877a3ef290fc211063d48761e483c717cd486e04b809907d948660098e78a23b48646ba911ca4330e041bf815124293c163ca8f04a42f03a4088521584e601ba909c03b00721ad2908caf32019483624084b49f7b33bc7de5209839619ca8d5c1a71beb05ec0ec4d73866632668d5877091df03fc217804280af015c5518a9900c623bc3528a5d0402316e5548afb95f630e202bc8ef00ae2a5438d86e3148e29646fa88c280af1b8c0318d7319321a9447786c904021e7c2c68c5b07120a7c57987ab0fc6197c787832f127e083c15f86f90dfa077c17a913b0e22121c69d894f12aa25343a4805717b224dc4908b73054600a478f88c314aa293c1858f271fd6033c902c9bd0d61326664c88ef14b244c41dd88c312fa20146f886e3148d473657987b0a367230c5264c998dc623bc6b986c9226244f41978c5b23d644ec64c838912aa25344ac893712422dcc4028f1f1f5e230c0d191b323360acc4e58a390d221ac416f8f2b098a0fbc250881d0cca3c8a792c08d0c7231fa6b9c6e31ae623bc54c86c914962a9452e878f154627bc4dc8a1f00120ba41998397173e3c3c3b882bf129e035c0678bb317b233a4385851f1e4a3a128d5d183129d45be2ec85d7186535ce3718d7311de042452c5167a3561be2892c0f3007d404634986b09ae723bc80886e322de0424364915d0dc6018c52a8a390e360ccc8e68771129a2dcc3de81a31ae53c2e2b0844f0ab535ce52a8a3906661dc44a68b73129e27ec4e58995224a459c7e7870d0d4a080449f8d730df21bf4243874905463c2a8c8c2090d49460e5ec9182a24b14443b582f505ee4644452501191de449419791310d9240428cec5110d4a1dac49f81f705ee2b5448a518395622ce2717c89712ee0d8c71787bca2d30e5c1748362814f029c88dc3a1173d40a60d1899e967b358c59e50118ee225345b988c29f5f44c43de4af1a33a2c724a5caf1070d23be22388ef12961a9488d837315e61ec41d5806f090240848fc4373853e46b41b987b09e9740443d5494b8dc623bc22386a50c0a252c8918af3053e45a24a5c93f0bca1ec41d583a905ca01bc10784ef03e612d423c894b17370f245cd4f43807e0c8a6f2cded1489316e3d887ad0bca1f8a4a5c2f9070e0b3c0ab8014920f0bec81448ef888e1b244a58f4b1e8623bc88d89070a3237947d78c5b16f206e4868511b8a2e46427a1cf431f5e316c5bc81b917cd3d2e17c884704f63d2c24084870df2082c037874902a22de48fd4f439e86145c7e9c51912293d0e8c88de5122923be4a586c911de3ebc8fb848918b60ed45bc81b9002a28543c4918298b73ebc8fb84890b5a16a42cf848123f63d0c88d48ef9296111c3648c5b12aa23bc490875b0f122a5c38d86b304223f4c28b85191fe247e413d84870b5e48227e9d1911bca47e44948481090e0be413d920503fd23be4a58447129a2dcc35288ef232237947e9892923f22a5c13d820b09021c6c806806f0f7a0ed47fa48ef8a2e14648fc84870b5e23bc13d9209a3f61be45bc874891df145c28c91f9090e1da4043803f11de1d2438d86f90f7a24fc1da902a9fa7111c4a586a5129e2ecc8c88de523f23f4c240848704f6481610586f9201a01bc3a48b791fe9379617d81591e9e2c742dc91ad16f21204243806f1bca004a7e9c4472322022404387490df209cc7e9900ca323122420486f709ba47da7a5c84704f607fc24386f905961d224a5d18f22621e2c364894b076a46443de494b85e6252a798c5170b6616c40a8847d00dd252e4a592051e960824798827f099a1daa903ccd3153948164a58447202b08343524f4f82b22c7479783810b7241d4643818d095a182a798c38706fe2bc60a8881292971b24578894b22992bc67a586c915e2083c17c893f1e61116e643845a95e324fc14f914d12962bc2216c42d01113d2e22386a488b71a2c22d868892970ed44a5469d927e1a741074de5836a37925f3c01317cd37960c580c49aab2de46aa4c878bc6321a6d2cda5041d361e241801699cf01b4673494b865e44ec4a68ba316e6252c7e68a0f13be26a47528a969297284c4f189ad1d4a2a72065c1fb0195204e14f83b28d3b0a7c1c1459d8a2e005c0ab85b8888f1b5403142bd9c5228a2065c2bd0469018e0318413019506ae3a287d480c71b7c409869d00c606ac2238af307521b8c2ce8f4b050116760d58063088e2bcc602859d2412169c4a54c058ed21694797494b9026104c2ce81ab0b7205643b582f90faa022422ac0870e89111e40992070b3a018c25981ab08161b2422b844708aa104c7a78c051b0e252c3058151031a3fd41c087d50ed237924a5d0150b76179c03782810b4e481479782fb129530162dd914d065e453460287710742253c5d98f9f2313483453a4eab9ade19fc7a748138d3a3aac031881315e6)))) (q (q (ReplayFast.packedGroup 6 0x279c4d882e906563fcc62f88290772109c443881d1cbe384c631c7031865056e5348a7709ea291c52c808f09b216c42dc85f11966056c6638019046a0c9c1da8ff283b703d45238acd00ae09f463181db0b62120c8d74acd81ea015c13e8a5915361e6454a869109e62b347e58ff385d237c44028766959b018c28b80f50a3224548a88af304fa3c6c56684d922be16d2566cf1b00c6454457987b11a323fcc63f427d80c603d402b8acd250a1a9413e893f15aa1be437e873b090246745f3844107a643d43e9876b0fb2142c28c925f122a42840f9901581ee0c9a13ec6a5202a082457990c3122a09f428c848125312b3603180f500ae44243b485170a3224548d38acd0e721cec5f383d30d4a07cc18f90bf064d469e07a91090a2e146448a80632321442602b80f500c62b3439c873b17ce4a3c8f44acd81ea015c9428acca0ff2bcc2d1910893eb225c1b241dba52e27d205ad289151a296494b929b17ce076c73a8487146616e419f80f3016a353a566caf921ee27d693987d482fb389453b40f581ea41fc03189f5159a11548a88af30a2e4ab403592af02fa16d28a8c20b0d492b3602b89f50faa0ed428580f520fe144403186c90ede253c4a6895917b220143718acd0f620e249558ded1b3d2b3628c851715e61a94100820b22c21334042929493eb03d402b907f234e3c6c4fa87ab0b6616c43e484d9140a1ec4566817f237927d602b80f520fe4a2403191a71e36499c9508af3050a4ac42dd87110d9244ec4a7895517062f6449086a5040230e44fa4d9f948629143488d9e93eb293458b89f49b3f28ec51e8d9f148927d64ca89cb14aa27ec51c8a4d14ae293c8a8929d19a6085425280d713e94ac603186c91e1603a407d86a5227608044a7895717b22f4c61c92a2a54b0b7c91c52a394a629346188a24a543015c07a907f234e3c6c95187ab0b6616c43e484d9254a4a846e552a3a54603d2957c4d909194ab63d886a5254f0a7c1d651a7a54e16cc02b907f0b624a5c94d8d870ed6331c8d3806b09194aae6f68a38a5532a2c0e68a30a54f03d483f805718c717c42f792972536318c94691aea54b16cc60e8f0aa5472bcc0319014a4cf17ac93344558a32145c8b08454a5432b343d8529f854e26ea94eca4d2286148a94dc3d10fa94a5e1e987d4a51b023400d848302b616e283fc0f500ae4a2407a928d00ae018c352893f0dfa120437c873b15aa4a1425492970a1614442d785a308821ec43d590a1053e1f24107806f002a061483f52998f6216cc14f817f00dd4a5e9468057250a018c3528201127e1be439d86c92276253c5ec929515aa47a294acc391ec94a3607a86c900c640543528af32186080410487b10ede0eb44a7817f17b216cc28c8c3911494a262f28b9099331394262866888b7040464b40f58d9203d432f845b0dc632644da89eb14362a5c52d8a49153a1c4c348833905be1dc44aa8959126e24844028f2b19a61ca42508705097613a446788d1103a2b741dc816ea0833cac5224c9988b6018c36486bd065e326278dc08d01161d126b9c85b039d116e07a904100ae4a1439d8d73142a018c35280a315aa3c3c22d91e89ae7015c820873b01ea1b8c9428f0f00c61b246b98f1b08b7145c28c80850ed21cec35280a3041607cc37e8c87090216bc03781d308b61f241d7818f0236039278dc76b1e361a9414b8ad521e9456e1da8dec9e37321c78d85b0a083015c03192889d9b1a44922419b89ba410207ac19b251a015c07a8823943242da07ac6e303364a3438880570d92023426e84d9207a03d43b7894f129a208c54b8a5b14d62a7453c86911b3f13d49224823976644fc18c45ed8b7216c40c08ecc81eb270403186c90a16499c2dc85bb0bda04d405a815b0a7602942bf876f129e25544ab8ba31766248448980f5136a286c54b8a8f14922a7453c8a3519a61a443948215137a186c6cf80ed0386208a07ac5bb01e942862c590a08337456c94680570e761ce4364819b25270f4c85b52919946339c861419b802e0054009819aa2b74a3402b873b0e72018c285928f22b647a450a515b80ae018c94686e30d921ce439d8d7322b64a3e86186a51cf30a5c56a4d739eca004c6b98e78a51b2be402b528b8d261a543f589bd1d16151a89fc701227d44b613b912d010d4a2693a87d4a50f41d435282970df149be3e982cd24dd4a1639c8d8aa507398c940cfe70c6149fe1f986b0a4fb29ac6168a78a44b0f4c5f35163879e02141a6c5192449069e532834d245505ee0d3817b22c549ee25685b8a4f30e5c7b25277867230e47218e331cbe080c34d51698f1e45a293acb790df2028c352527387a22f9a922c799248949c600d848ca27f44fc54e4c63a2c6005c631526f87a628524ddcbd905d20cbc1c58e33119a3e6c4dd526d94b649ae1c5832f05d2264a934c9c9010d499e28585b3016a14f2932c013002e49928fec48923f949969168928928b145c4a2419b925222947a7819aa4c70f3c4ee8017002624ba73dc71f0e9639ec5634c6198c23f32930c7651cb9203e40788b8a4bf12a407184d30ded497619a8a249b5b1e546d6525b8afe14da92cc3bd13b1495e2f787aaa4ab12046444e2f8f2a0eec1c582e91c5d494e288909ea4a3038c22f40d38bb2034a2eec0611202177284fc5170a32427a927c27b03fd) (q (ReplayFast.packedGroup 6 0x13d45804e3594d6298c1c88c0f232922465348891151938a61de87310f85387e4d889e7152a29a45468a771546449c27a82e907161e541dd8dc512ee25d44bd8abd10562254489812d0d261a546d08e23015a3a046d54c6f8c32351260ec32f0ee62e964a78bd91c3d2466054826891e30ba4448832f1c6a2a5c53c917b153922461748a9514ee2a8454d84f525723e42188ce29146902f603180bd0062224428885710ab61e141888d3a9123307495d80bd174a018c773877d8d3e106c92f86a10402102c3be8a4d14a6293c8a18a250c3203541968bc3181623842dd889118dd1df634f841b177e1a8420987951e123b3c15088f10ed6400c85583410efa24fc23286f909ba3cca478c2f511e2469c48c4e258f2a0ba47124c1da576018c8bc904723d12e9660e834300c62e92724c3bb1186392474a4f438ed2146428b86a1054208247a14c1da4a202f47e485110b6630742b8855a9f9302f490587dd00c64afc84f8a4d14a6293c8a18a2514ae186482b81cd01aa0cb44bb897b182e210c55e89131786045c2a38671081601142108fc8a13f482c05e87dd257649440318ecf00120d0484f85b10ed60bd48b552bfa57602f490587dd23d144be52a8a53149e450c897502394c6297c5138a670c32408c82b52519dce482c05e8af30b761f7495d806324a21444350820b11df15c42ad88ef0ab149468f492511afe00228f4ca6d257a2972712c3bb118638948f452bd94f626e44f78a1f146e3bf4548520ba41602f2630c3bb18c14aee05e87d72417018c9055257860a4914443520ba4ae2efa7d0c84b02891af66748fa11b6d02f635e851100c615c42ad8559085e1dac35080bd03ee482a945ca6d154a29749458a90a487308c5164c558a0231528a2c4b30d3d3ef65168fbd146144be52b8fbd8c32269a566cc410d3d1af635e8a9714d6296c566806305d20e2c6fa8a351846221c5b98fbd22a62a927dec7db1fb1393e14587e6943313a43ac46bd959a018c35e89971bea393c50c8a25132a27ec52a8a4d1396297419683a11f7e25a44bb8ea51ea21c347e783bd0bae3ef27dfc0d5182e222c5e18e0d061528661c886bd00c62b346fa8e4f14323b3c6fa82e91dd204241a0909f0f0a1e043b5867f05ea328c49792bb11e13ba61748a6d257628da6fac5871dd128661c88d39228a0ba404f918f021244c41a088c30f0a25dc4ba858711163e646118a308d7b2b343ed80630f021dfc18687cf059a0f4c2c383290d7a286485d873921251af67df86bc94330f4c3e782cd00c60e4450c87391d9e43ac802837105d24aec4974a198722286426984d91a7244bc6fa85bb248537d63458df50b69393e52f8a4f133a280c4e98a7b14522e561dd8b94959b2b3452d8a6b14f22a3c50d89eb136a018c72787851dfa162451a4efd87160ba427a81cd01aa0cb473a8c231ce20ee41db8887111e2f644c289131152346c1f78ac705ba3912566c0631dfa29946868a731c322b3295dc32d1c323cd249ec87912794ae63488f3ea567473c939c0a30df93bf677e9273149a294c8eb8a4f14ba1864948cc951dce2892939cefd00c6002493990478b12411a939c9971e1244fc9399235240549ce4cb85cf24e61d84915c69f081632ba901c391134a276c50592b3152144fe5168a29146e173c9154f0994c6297c5368a2707763b1c6ff8bf29dfb3bf452691d714a63b9c5128d0312ca305c3af8cba9dfb018c1c88f091dce44fc28c851724061a84150900321563bf43be84cf0836497c942844108c9480e031920312d2305c70c90b31f6e0b8a89fd13f25221dac17382f505ee24644b288f0a27f0e449018969111644fc1c8878f05d2308c5168a310d22499a784c39114c6273c4ff89990f1e0ba495d8bf506860d0451388eb257222ac45484f3111620ac5d990670d261a543f48f08a577018c2c492b909e6146428b92bb257a1df477ecefd0f9d4af64978e0720054aee1c88a672296480c9228962a57334e4948876b05ea0bdc4974caf995e30928b5d16b0d3d4ade0fb86a0a56b0d147724b9587220ba45ca52b387762e52374c3990dd20d92727ca8f14b6393c408c38b05d20ca40e680d5060a2f641a088a910222922712ce2512ed2e5619680d5172a3a92958c4f525573714950cdad12e94a762ba9046a51f26f42a35273a4e62a94945ca3705d22592939d15d05d2499c93947ed8fda340a939ca79226a325451a5267984a25a441584f513f949465278a4d14a6289430c8c94a45718646b251e9949e297c5388e751451471e51d8a411cea288a77ec7d307a60b341da8fbf0e7243ac1b88efd0026401473a892ea37b201447551af81fe3e8a8d3c3bb1ce921c643885209a83350461240638dbe018a8cec7cf0e7249ba7dfc7d30f9e28747df515f83e61a92884c3b72515407638d8aa49f9702348e34f0ba36a39d2663d27d14692f1e021808924a12ea68988713153d2e660c08cc6959b31f43f6922a8de3161c5d442a183e6010213ec6f1147903d65e38c6a80c703d413e8a9b00c6426a0edc5b1203a16e2031c6e300c5056e10682a080c703d402b827d25122a340318a590d92291c56681db1e36499c534815b1e161dac17382df071603ec5198b991285056e78d926714d2291c52c8a9b0f322a54348815b0e8a0a8c62fca7709ea2a543cc8691142e) (ReplayFast.packedGroup 6 0x46a652e86570682494c8d48f6507aa135c2db808306420b9c37b912ea35306e40db8ed906420b9c87a8489225d38965298a4d228618345128c0b0b76313a46dc05f2352236c0048e252383162402586e509a2196c0db81ad1a95389695e871b1c49236e77388da92631f5c5bf48db80be1e0c326864b23520ba430691af0fae1eb41c488db14e228a40e6832d18462f645d688a923dd236e3eb82e9175a24c41968d1311b524c627a82e9145a270c4c690051446470480482a30d9a0b7c3cc8713248a3fcc498888707721d644b389d8a383401450e8a30a35f2a3c4da8a1b14f227ac77e8a34a35318348d48a6d0f2a0eec6e28f0912fa20146f88589068634d451d51a98f0629ac30687d716fe2b4a5fdc34517f53aee00a892e95a71f5c1c58a63144e07345d688eb15a622ba6a4c71314cd2eb63729016963329e49588aa495a71eac4898d488f0718343cf8783149e293452991d725212716526879f23ae294c3068c95144a1b7c5bf8ee50f8e0d1475d47838f3e18348d487e1175a002458c8ad3138a1e0a8d4d1a91dce2b4a8d4cd391dce3f4e531864d0c96183451381cd134616ec767898f185247f44974c29802a0bd41b891e2975b1e7c46e8d6514f52c663c782e90c1a163453689ff14be298c4cc8d651b8a0eec2dd84a70baa25dc4ba882b112a13cc280831d073204d461985b71096135c0a281910cb52b4e3c782e90f3e2b4c27a88dd24ce29c2569c3910f1e0ba44148d91110e490a4e2c3910f1e0ba427a88291b22221c6118b18920b13fc2128b62910b16ec6438523162e0a14569463181aa2f0c706830880bf017c05e8a9500c618c42f288850d222a6c35087b119462e4468c916d253208247e9488580be18c42f280bd14b229dc53484f5152a2e445518dad0e361d9e4ba88c28c6302f43b38aa1017a2a5452c878f00be197c53b8a6909ea279c50b89b10b1a067c06b85d9185233ba0cfc6950d261a44386878f07160ba40cf85d7104a18c444383bb1759067e3c7838b05d213d4612896912c6305c55e8b5d162e1fbc427887f04d202b40a2819f0a9518c63c7838b05d213d441287f91866221c445885110f61fa45ae898512d209a40568e811fce18c2412cc33102a1fa443380cf060a0c2419582068ecf02f45348a5915421e3c1748a7709ea2334472882512421d9c442882912c620ac1c5805f0cbe2a544f38a17136216346748cef094e1c04386914d15ba1fe46198815106e214443d88b71c5e2414318842709923f9c35c80ad213e07a413446318f1e33a425382e90c62067c484c3b91d29241617484f5119a23943b38885105223645b18e63084a02b42078e950a4a0ee44e246318c6224144848add00060edc1cc51a781ae1744291519581ae148a02fc0bd00be29621cdc70d0735057e00c815ea2f71f745a45109803244223a0c2fb0e8145ae32491a893c30f444f04b4383722d0a058c2ed01613c5617b8f149833313460c515d8e663f845f787cf0ca245728b2c7330fb61f3c32087d1037245765bc807e937700e44dd4e4d899239326a9c0971aa541ee3c492209c231e5c708439b8f1e0e6a70dc1591c3538e61968e38930700ec4c14bc780562f1a0afd07b02bd34962138d249c931e54724510985ee46ba879c08b22c9278639f89e09687022c5a149f98c9e27e2804c5d12011086634a8218885b458421650b18a6a42c2869c51723d91ca6348872890db1e4c4364c7b8b7a31ea81ec647207941be1e5906e816313ec0584e0b9832382a855c73b24d12ea63548ba8a13f0ba48e048019002328a18ec78f0639422632190889c63142471850478c7a43ca735c2331cd5401e2f592309e73023c79c50038f6a45727fcc7cd21a515562aa90069f930ffc7fc4da195ba30cc56382190fd1364617485cf0f1e3cfc67447f7894a103a3f9c66507d90ad61dc81c51f0505ee5d28aa881e7025c04c83ee816b2ab44ac880512aa24844a7832f0716273c4ff899914ca299c8a5879919a62b6c213929e80bf017c05e80630b1a26c44f38a17152a29a45468a771c3e13d4174838b1dfa28cc3fb80b501ce0ad43ad86930d2a1a8434f820108160c0c443888f17b22d744c28b8b1152149471980cf0fe621440a291091b41039e06b85d11ce102d653483290656291c0258e3501ce146417b80f306420c8c1da83d307a2019c6c887390be202d2073c9150a2e328c24485f115e616e40ed80e7251a47140bd8d4e9c6b410c11183d105c1354e0e28665251d307630d888d838a19b210cc71f04321aca15ac38b05d229a453b84f5152a285c4d886a10d3e0804205841308360c0c446888f17b22eec4908b8b1152149463e8e33019e16ec94c8519122a077c10481f5148e1be436682b50e224812478c71f054e1aca448c71d158d1fde05e88910656291c3fb8209041a2bcc3d88d19075a05fc63f91610b65224605e8a6914ee13d454d8a950d224914443838b11be08043fbc0630d41017e05e806300be295452c8a4d14b6475c5278aad0d96253c0558bb30816354c829405f817a163444886e700be018c60e405f9362279c54a8a69151a29dc55083a109ea0ba47c885cf0f1e25a44b1896d195e305c0be8b5d12260fdc58b85230d2a1fdc3f9801101ae220c42888b9081e017c24e82690ce6064c0a248919382224471a88f114e2))) (q (q (ReplayFast.packedGroup 6 0x24443b6805f14c6299453686cd147624ac4be880512f6244c30c89cf13321d5c95a8a268eaf0cb40e686710eae0fbc1f6839d073e0efc92c492b8c32415c6d58a6692231db402f8a65111630a45368fbd0f3e32ac2c6892b14760cac16f82151dce298c30c89ff1332289c0e68c3b073a24441cf89009223139c4888eb89877419c1f788a716e63c347f58e29137924ae3b6805f14ca30a45368fbd1dce298c51381cd065a08dc3cf86191956222c42189cf0b1a3f4c8108901073e312c068906701d20c2c3f38c3b1b5d24064ff89991032018449589010e1e177c3739022a0431c0c75c902114cd3f4e382902514ce3f4c453502192163f4e5b98daa9f7b29b45318a6b0fc20e8462e897d100a3b9c5d688ea985333546144f33996e0d049294c2994d61c045338c5f250a30a464e88da9e13146465b4ee986823b9c9298cb69d770b7c366832b201213d460b888b157a32ac2a38215084a3aec4bc897b12fa24dc48988050eb23fa47748293204a259c1de82ed1aa53ba640c8c3312561fa438782ed134d3aee2138feb1c521eec4de8ac70ebe2c5c4b38e449c5f17440e4c1c90cd938964bb8935121e3894338401f9aea447457984812452408400f4e258f860f843ac4e21a4122b7216ccc3105b2398a70fc2111b5f0bcc6394dab8f860ed417983411aea44740b9832120862bcc2409021007d33563eb8f4a8c1300ec01b80390c112e5e7a88b9718b932be1e78c9c98bf317c17d81591f1132760ab91fb011619348b1859d8912167262fc73b04f242ac24486fe98530f349314b8585e60c845c2832696c71eec58cc71113912b4e04581570b6616e42568d9519ce182c1c2818b1c3627f4246801d04fd27f6244827b010927162c18bf4936f1e3c3ca8aa4920b314c29147879706418a3b0caf30b6518c63668a48833f3b9c514405f829e017c0cf86371546015c52c82e914d229dc27a8a950c1a0e2c3b086910d261a5454d87870bca47f43d589b70cf219ec0848e2f08ca305c445804b0c6228ca3c3caa307760e2c17489e7142e26c45508d651b8a129c2ec897712ea222c44a839910491d869558aa2833f053c54a819f0d222a6c52c805f0b1a387c325864d0ec2329a0cfc14f14b2017c2c68e1f0c961934653819f0f322a6c3b0c73b04ee1d820cfc14f14d229dc27a8a5900be163470f8ca70c9a192c174860d10a6215c73180e9033e2a6c61487619d9e47148618914833f18345348a77152a296454684f505d2214c42b8e6301d22d8c213817d121e241450b89b113ce3bf451982a31b222a84373819f1a261f2c0f78a470d9a317a0f7c33f21d1067e54689e7142e29dc8d88669183a139c710414f80be18340cf86370ec21d6c3b1814f14aa1a4c34a803114b6297452689fb132a272c38d87bb12ee25d44458bb3074233bc612870d094e20920a7c0310b1a183432f863703de0ebc3b186350b0627146e2810912ee1b9444587870cfa19dc33d814f0716308c7738a34829f0e5c34f86a108363ccc2098201041a0824232830900de00ac063814f031d1e1e372858306821e1a4e2ca7b07161b7c7738ee88ec3017c0cf86370c1a1d845328a7314aa4ac454c476180be067c31b860d0ec2293c52e8a4d0062296c1d090030b061c6c36f87bb12ee37d45fa8a2506523efa3b0c19f00621d824cdc7dd0f551d8602f819f0c6e1834174865f0b1a07bc3b08a0314f626744e98a790f2a35941dd838b0bae17646e2897712ea222c415889509f613e428f839906c60c2440a81e30fdd1e0e6118a368ec313d41748b19072e1e3c41488872556308c374cee7146d07be17489ff133229b4535838b0f2a35941dd8dc5094e25d444a86e8833f017c306858d0f061d6c3b08763033e277c5448a65135229cc52a899b0716271454c919b1b8a40244bb8975157a2254096854706ca0d8c1fd8e81015a07bc6d549c594aa283c4d48a651512277c712499b833e29cc532860d152e2a244fe8a548efb103c0758dae833f067c34887630eb618344e2899b1396293c4ca8a5314ba295c38d87bb1b6a1b7c773877d23ad266e0cf86570d22266c0048ad314ea1b845fdc6a101461be2569c19f00121d6c3b089c50d221d8c3068ad32382002495e8dc50dc225dc4bd8c17157a244c3be8bc91162476c5458efd1f792b4e004875b138a18343f08bfb0ec646bc89f89fd24052716526800923823c220cfc64d0c961a44569819f0fae32744e28a57143a3d9264eca75143a42ea4e2c9310fae1a444e28c9d143a2a2a64ec691143a28c44f189ad14263bf24e2c013002e48fc00a9005007a00cc0108efc833f2b4c326864b0d2218340cf8a4f14ae271452d419f8b1a3b9c0cf49fd8ec21d6c2e78c25195e33544b48029182e2af44c18546833f1d8c75d91af0546067c4fe8a70833f3f4c4ed89a5141628b40cf85d919393f4e2e78c9d134633544e1898d038a072c38689d89d7748fc802896514292b4e526914b1dce18345698fd314d51e0e02f878314e6299427a8a550c1a3aec9558a989d7729cc52a8a6509ea283c4d48a8913be364454b8e258fae3bf45bf8a2e91b7004c00b8eba8f07017c46d8ee714a629343068a4f20121e0c52d89fb132a450c4e58a25181616ec2e68e251336297438d91a914721b3440384250dbe1df48978a5705d60bb43f787051029) (ReplayFast.packedGroup 6 0x10419148798ffe007a405c48722c216da2e8d149151d0fde954920086e719348b1419f9bf60902065c6a5088e1a8200fc76d00be032c00f8cd514f2424c62f819f079e4a1485d419f98be3eb464e90ba803f032c53d801f14f2297c53888dd1ea225a460b8d03033d04b62d38382803f032c3b6805f14e60dcc53d8a7107ee007c53a812d05ae0ef47e6897d100a3b9c514832d1db904b652f812d0c3a187c4e98a03104220e42e88c1710862c5c0788c31033d18c68b08cb68ba3187c4e9899d115624d47748a3d06561b3416f87590e0a19944ec839f23dd04b66a2897b122619b40e6819e803f0bcc0b9812d003e46b457943f794f629c45398a5f13a6280c4ce876d00be16ec2e685d1025a29d4318861f0c3a198c57e83f7158e0ef47e6897d100a31b41f543f7940626741fb4631933a280c4e98a5f14e2202c65588430ba217346a28879120225f457e8631100a0ef46d5832b065a28f495a8a2892030efc6a2897d100a25ec48989d3133a3b9c514875718623c0c4d780e91c3e28f243ccd4512f6244c53884e51dce30f4514480b92ee35147e6861f0c3a0ef4318cac707ef1c14722412d85e605cc3d88ecf24aa47e2065c0cb0eda017c480812d19aa2a5c04f8c5f07ee0f3c942809c87ef317c7d68c9d013904b654484f50eda017c54c812d07ee2a5c6868789184a258c5b9810d17e60adc43c43f78e2244c437b86f9090209cc1fb412d95322a240968a971a1a2e5a096ca99025a0bcc302876b02e63b3c8fc85a309024212096c6192012283c4ef89a909ea0bcc3188a930f22415c4bb897b12fa305c55e8913100a04b47f480e91876248c57e880b077a346c63e8ef5962e36d4738ceff1c4b0bac6d84d1b85e636ac68d90ad196d36ae2dd8f5a9a370ca419583230446290a491c0ed124530ee68d81cd12473b9c517480ba01243c2318c76b0df209ec85640cb8eda017c06583730c621c6c4058a908c631db402f80cb06e624043188c3b124534460328c971a2130ee3b6805f0b9e13d46d58c171a062c5c61d8daf9dce27ca61dcdab157a22c438e871f0e2236bc61d854a9b5f0e8467f81c5183a068448b8805205d36ae388890f0e9619a461dc60d1635248e3888713153a0bcc7678173139224a2318c9010eda017c06583730c6121e630c85cf09ea3d4464a896912da305c55e8913162e22c40968c1d1b7633fa318c71b203a18c460b8d030dd118c64b48dae86e733545d48cd50dbe1a8434f841308360dcc1fbcc892399032e1fb8977126a032c3b6805f0c622a4466a880b9b562a3a318cfeb0eda017c1ba8fcf13b6282c3de83bd103a233c7748a410d9a0b7c3ac84a11ee918261cf8adc84273cbc13f40cb8eda017c0658cd518760fdc4b48935121e22ac48082130c620e842e787a70ebe25943668ef484271db402f8e250742173c3d38c1d0eb61d7c4b28ef512ca173c1d0870b0e1a3c7c27a860906560b7c0738e710eb20fbc01280cf0cca276456e8c33100e23c440584251246011c3f488790425389666a8a491dce1b7c51a82df12860e2476a82469b5f2a941d085cf05e63e7c3d38a9f0ed63fc442384870b5e2e6c8fd40cb920230ec1fb80cb12ee25a4773877d18ba29243668dae8efb2a943be8a369b5f22ac7738daf154a292c51b83a11b6536be49a8f1f12ee243c455861918ba3fac7148fe91c4a40244da8a4913d628d42728afd13b20e744a140cb98760fdc480876d0196017a413c90f115616ec33387b107121d52065c90f1156032c3668a4b1dce26444e38a230c321d5a065c8ab0eda3b9c4138619149628dc78182df12860bcc1da838907020dfc3d88083127e2bcc0658326904f24d478f890f11564024413832d039a0b6464a86711d7200dc5b080ed0b76139457e8f20904f25dc51b8c6f0f8638941798a31076a138c6ba911d15e6106c906477d8b9e25943af8c2487ef0fdc366877d187629023bec3f70d9a24043be8abd1086305c27a8daf149618642a384251dce209c06a832d039a30b45e181170b9a203a6d7cdaf07ef24046558f3307ee30ec52082151dce0cac50589db134a222c60b8a2d05c630b42518db1081e0bb445c89671cba01821fbc9010efa30ec1fb8ee7104d3cce2129010925720246198047040a09221fbc4f5157a22c460b8bc91956210c06a832d039a30b46188bc3022e173407583f71e66203a413cc17125613d455e88b1179228dc4f98a230c323aea407c049101e103a3bec76d00be33544218901104e1df43668f4314911df65478fbd14923b9c655821513d626d44218c17146a331c8e48c310b9a0fdc3be4fbd90863d0e95a8a8f146a30c407482f307960d0419048278eda017c66a8901104e36ae3808a8b18be4a14657923e904f1db402f8c171a06209c36486cd1b563bd2413cc170b9e2c5c27a8abd11623edc681882718761c2c7738cab07ee288c799c2151b610fde21283f70d6136be3b6805f0d9236ae1a08daa98771b843b6805f18760d146d5cf43196d30ee3b68f3300bd30a61d0832d1f7d24ae2e78d03172e28da488c64d079e1f4a480c76d00be299448888ab126a25dc6d5892b14761b347738a6314760b7c3ac84e70b1a23ac614839d073e0e844808a6c9257298c61d8c5d125629aa488c9110eda017c5328dab8e3630ee6148a6c92231db402f8c291f7a)) (q (ReplayFast.packedGroup 6 0x1ec414f86a0a157082c3505077a20a1ccc5bc807f87a601fa68dc647011e10fc8668d1a99671ccc3e78de119652b3633d8acca0c70cbc5cf50398c96193403f501185f214ca659c5eb0fc9076e0ed848d1a1a01ac6594ee983960fa26c9c4030d7d361e1e890909a37349c6c39039245d336e041832698ff0cb41958a22987b192c326801698770ed46a342e185c2281461d4c05888e1e125a8d0010705252e3258bec9223004c00a919e90271b7c5a8460b84560d045088d2e86e71f743bf430d8cf6100c5bf422f817a0104117808d0c9a0f3c0ab8911220a0c343eb837305f231fc1c0437382ae0f3c326808b011a0dcc28b85b318fe339c68d422f817a1b4c020860b0c9602f4117894b00260f34409422f85f200544ee873f045d252e020860b0c9602f48178c3d16fd182e4a58041017a328430586d31809182e05e80411942006428c8159163a004c2dc873d090e11e4668860a99430f3473e4c05817a3014703801498c323ac5314c05808202f421dd02f0876019c73e801688771cf421d86be9297010405e91650fb618dc1868bed15a60f344ee8a15002e252a5b6c08b010a0bec1094ad18f12336c3dd48138c622ffa2cec4db09be1afa020c59d008202f440987690b562b445b6808b03720e1c8fd81f90e8e32825b6c01504ea0e1c36c806695a3204c05e86d30e81204e82f80bd0da6167405e876b05f640bc2188413128a3e7a109c213070d18c616182c70d81167602080bd16da32dc1189160825b30146434041817a1b4c09680bd1c0e0102096c631008302f4369812d05f2167405e804110262b4404581570e8e0e140fc86c090270be40f981f50d820de41bf4041817a04b42ce8f9f0082160c56986a10d3e082c4098443190e0614343412d817a1b4c2ce80bd0e823e7c0968c608b3b02f4020859d15a62e6c7908ee88b3b02f4369804115a602f46c980bd0e82167488f80849b27019c808412d82b204b458e4c7f9b2a31fc64fc06b1b25182e673860b04fe06344834041808202f464f86d3017a381e7038d2a9e133c242da503989b213546334f0985f217bc5798c891c3709bc1c24c9f8c620102096d27b193d01060968b9b017a1b4c02044538da602f2020c041025a02f40338e1b1f3e114c3a0c5170a3240ba229c157017a114c2dc84030e81386e0ab859d010a146470d406796fe019c1bd86c09c3702f42d985b91b2a12b4244860b205e062c17d8d4d1c35010609680bd173601021bcc2cd0e8d01067848379196e1da428b803f00823d2c3bd832286f340bc28b876b06f216e41be84031f3d40be02080430d85408e699806ea043005c00a8e2ea037023c04685171b0e16c2808c34d1e423f8c00b8015008625827cfc6c30d7e0b2c3a34ee993921cdc00a4961a1b625826bdc71514cd0bfe17f8a90845f1b0411781f9225641da628c3411b312dfe3618a050d7d04b63ff80bd0da604b41a68b7f1a56381c2164b7f817a04b43f08b7f069a1b4c7cf900b01163c843a3468f8862104c4a2467b89b2135435f412d817a1b4c340812d0da619ec579869f180a104c3a0876a825b3d2c350867b0f5224fc09686fc8d0331b433dc7b123421a7a0b9c5b51af631fa05ec01f02e618dc05e83cb061914a61a08c5082e7007c0a786331dd1053e3b6814f003e3b9c34085830cba013433d83c707920ed436f81730f161a3c8bb804d1f5e25dc60b8ff109da119c20587010a52299a7f8c01713fb00544a5c01321811a3e54b8aa5153a285452484ed0d9a11942108cac82e70bcc0b98ecf0d4247e449f91668d03160c3ee85e50f5e0eac64484ef0d1d19ee00f85830dbe2b4c7738ff1009a1dfc4fe808f20361a0433d8b1d129527f6773801f15a627f4808834d0c6a004a808cad313fa160c65b8103170a434c8d585a50b5613b434349fd8c7227f27f8ccd9003d3f4e606842d885a104c044494b9f7a0be413a894b06fd2ffe17d8bfe9f7b1a7c209808692971a8449f894a9f531e2481c429d853a0dfa798cb1d04ea09ac79880869f3f0d3465b810321a53dd6643900c9eb70a046434f438e02483a792cfa907d13c862ce8157069a47ec042459d811602342ce4d35868a34d24fec15701160bcc1e48b85070e3cbc1a6838101ee321c8ea89fd1e4a01ac1d94ad38fba3d2a229c08d15a5007e00f84530c8e3ba63ff80bc9dbb03541844adf935a278c5098ade9c5f010c01f8560924703ec1a189231c2935561ea81d0834f069c54b4d4da48e0e123f6c5cf0fda3d4266ac0d5022d318661e8042895f119423184af01c52e365298a63145a0e2c611486390c6081a43cc7e11759114e43c80bd0c1a007c6aa8edd0ae23354151845322f246145c6832917e92e365c68a6514ce289c52681cd071631825c6d131227a35348c6897912f625f449b8913100a00244ca89cb1472289436682df1e0607347178759204a0efc4ec44538ae2144407d8343171a3ba4229855c9dd303ec1a1910903053b7600f8e1f8ae21972170c06505c1355600f8879017a19142b885111a763b3c8fb82f5091226fa6a6d19b145e39d452a4d1b84fe0e0a686c5b91a9a16ca66ac6450c9200548b54c5185e60f1c6284cad995a211264ec7b1096a32225f0cbe1186131b66bf8af2987b0ff434f4c3b8582096a603c0fb180d2e5e14f8d549247019c1914901807e) (ReplayFast.packedGroup 6 0x235438184e896030a8c5498a890c363b4c3408a4311133cac38289d88c97191c27a876f129a26141e6854b01d2022c04790d3196d191e32582a3005a273c4ff8a630c8e185c30d807d1142094453481d1154e222212ac25505822bca444c02d06920a8c3da876f12b2201494d82c70d0228ec12383c511111a0637186808c8f191c325c251005a29a42a081d125361cec05a464784a200b45328a6903a22a9c62f8a671e960f3453189cf13fe2664534876f12aa2534490898515b608441799019064e1ea40748b8f0a95094684a81d18c9a192c1288015187a004c02181d1005a02f41fdc6d316fd0746128864b0c9a074404e8ca7002a30f4009803d004200cc91f8647217600b446d860d1a223d9416ac2e920122ab4197838b129e25344ab8959056a1d0c5c18bd9130a244c40283051cc63bc4067842719fe03bc1db883705160fea141c20101950746128864b0c9a48fc6538c3d0c9a192c009801500ca010c16a88f71a223d943cc802d11b6191c85d803d004200cc64b860d20721f1c3e6906503a20b9c7f783290ede41e41c58efd129a1a5c34c8b9f056a26141414889871237b22d5c03719fd09461288c5f0e7619343258277238a430c76780868b3f0e444a7894d174622544c288890e121c1c61985ab119a151c17882ef0b3d16ae42587650a023154132908e834f253c4a68bb3034e16ac5458a571f222a722d5c9c10d2244fc2d585cf184916ae9228a528b3f10943f44251805a191c5a882510b56017a1fdce4515ba127c3344251805a18343238b510b5602d41288a73133a280c4e98a7114ea293c55486cb05d20cbc1c59155129e25344ab8b9f09f613e45ec89130a3e39cc0bd86690dc6139c7428d9e84a300b43238b510b5602d430684f51602094436589a9141e277c549832f14aa0e2c55682b505d21e6477e894f129a23345ec89850d2e1a641828283988e398a128c5ab16a200b432380b509ea2c04306876f129e25544a68957170624844c2891317923bc445891db0c1a261473182a304a22a4c52b832f0716109c1748efd056a2e7c0678cfe84a318344c28e6301d2108427a864d0c960fec3488adb248a084438083d1064a0c9c3e590d3227e0bdc45284130812167c95680690506094459682ce84a3094417243fb89ea0cbc52a838b056a0ba49228efd173e0fec34c8c47819e370a05aca6314be2a9c05a8a4c8b570f342d58cb6981f0b9c1934b8f8ede0cbc4ab8913129e2f643b28b8f073e39cc5cf4b8f865e1c0c38287b118660e247cd8c5496a31cfc599c2331cc116ae3b485ab16661332578cc0f24c92b8e56e83b71d1526ee08a89f29347088c1934435845610d22d0c5a10b71263e13f82468f970f4411682f5064d00b6787802c86331cec94d40b794a6311c512402d883a00b405b83191966430401680b706321f2c2f5928522111f2e01685eb1bc21cec57c4319863202de016898f016e167c94386a50e7649ca05bc98f0f9619343258de10a1614dc2bf80b7194e28547b2900524f20ba487740b7805a1cec4c7850b1eda46dc244864d0c961dac05b91ca931f193432590f100591f2e01685eb1ede2bc495685e983121ec2016cf0f0059048627684d50d0e048422f402d883a00b22e8d0f5064d00b601690371a0e43022d0c4d508063432227cf1b223d0c66285925b1d4d0b061e6924084ab3cc47c9415b8d3e1a943648201171d02ce1e781571e5d00b66f0802d0166056c2f5914c82b7378420e864b0a163db48db815b003612348cb914c82b7192c6e740b38b4237840168ca7079a10747b68b51058602cc2858c010afe10747b68de1194e40043d887ca805b263c6f082550bd6167c83a85bb0c9a192c306850b06321744016801b003217441d787e507a20bdc80987d1140a0b040ad90fa805b1074227802c8ba348fc50a8f65200a07344d1444f883a1a7c2278ddb221d0c664c782550bd617a42dd841d0c8e1834285857f0a76037418c864d0c9630f400a8bc6863334244e082a315561b2489d894f12aa255c4ac8bb31242244c40285d10632476c3348a9d136a29e454b8a5b21d2139434889ba931f09542d0c3cb0b41095620e850b04aa2b8c4c750ef866a264a874cadb21dd373e285841d1eda30042bf8eb10b6e373c8958069091a2aac352801d20231b8c107498fa4da1c044c74ae38a1610747b68c010afe3ac42db8ae304aa1f2e6f087e50f952b8e326864b187a004c895848c8f9710741e68b51058e1f4212ac50b083a3db4600857f1d6216dc323864b1bc231343e587c72022341c8cb848d0ed643a44c78c3d04aa1b2c389869104220cbc5718776931f49ac52b42558a1610747b68c010afe3ac42db80b7255a44ac4c78069091a00741418325059e0d1c128c25504a21a8a808cc4d0f9610747b6850b180215fc758864d0c96417c8b08c3d002640441095161989a1f2c20e8b5105863db48b080b385f602cc19351618a1630042bf841d1eda2ffe80087b096a32ffc28585371eda15fc7588b50893b128c24e8668a27f2a749228a5aa25f10c4204512b80d610646e7c50b0a6e373c7b64caf995e2f9a88fc1b10fa93a9e2858ea6a21332bc6884acf8bd62b3a878cc5f1a2143a69358a5495e317ac326850b18be2bc482f8c3d0a661daa86dc3cb0fa543363d283e6a183018c34f50ad80de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a444a78b8317922564402825503a20cbc769842d028e0ed41a5870304a10d2e4ab8913174630741a5843a828f13d48aa8aa912aa24843658adb04221c4c4a78b831792255c489894d130a12dc2c6861b064e03a40a3442d85ea0bdc216461b8c36307473185bb01d2406c8a040b5805a039c2d280b486a31e6417882ef0fd6004443588cb1886098c1a8868086af1b2c53189a513b6294c545898b09ea1dbc3cc8691129e25544ac88cd124a248440282f105de2b6c79987eb002221ac4658c4304c60d441ab86819bda086a333c7450faa0f4c1b890eb1eca236c009893311ed19860e8806303b62a2452a86610cce1b4452189df005a299450789a91dfa28bc19f804b1d9e38d4216466794aa018c34046618e8a4a5c04e45a581ce076c0e88b1b0e8a115626984d905e61dac22a8f090b4a1ec48d08c9c828f1b2c554895512421a4490989370e0a3ccc78f894f1706256476987031b4230cc42581468c970a5c13f434b8cc2209a0cfc745033e2f9a0a3ced3028e02c2141cafd07cd094657e8da11b560e4a0cfc3cf0fa9039e12881d1005a076c0cf8a8d14d229dc54d8a5906960ba41c58a470656039c333828311422f9a141ca4706563b3c1e987d50e22435c14186c90c95199e1c582e90f320edc1318eaf1be1192e69f89148507064416f838b05d2279c4d88283115622b444589371c2627643ac428383220b7c4f389b107de250c0de8a3301ee34b40dd89150296418414289d90eb224d44458283060510ee4ab8913129a261430d8e63032a19c21a5c91f104613743258aea833f0cbc128802d0ee6253c4aa894d12b22e0c5ec8937130a20140cf8a67135a278c5098a8b14ea295c61c84f51da63bf47198a3104fa29146f88e4304060edc34d89d91bf2410213ec91f0456208c8728aea833f00b412881d103b610ec046819107a6192c3ea87110696067c3b98959100a486c4a689850322255449b894f170609f416f8fff1be23cac38283ed02de2f2452986650cce07346318e63072620d213ec773129e225451c879907163a548e38f83026a03dc0de81ba833f1dcc4a689850fe625644028955126e253c5ec827d0da20b7c79587051e3e12840cf82e916a60e2c72f83b70e861fe41f789d92119067e4aa82df1776253c5c1914314a626548d389d90daa0acc0cf427d930a1fcc51c8a41147a09f44c889f705d20e2c77e83b70ec10d2e3b98959100a255c4898955126e253c5ec8999139e298c5268a3b11120d2c1c586d105be390c79583b720c60fbc4ec86651ce510ee21d88a18e7a422a444ca4d1be228ea411c22b21f91fce01d80371f66274a3b0d245060a1a5c34c80cf0fde1fac410883701de3f9a1a5c2df076a0edc1a587d507de1c440e588888877004c00a86d50875192e36b8c6d02e6052c323d1972159095601d80371006274a128c1d103b62c6c1e582f30e7a34440ab8b23070e084c64481f51e1212ac35241ff96560e1a0edc1db03a200b484a80bc83b7094412a8a5903a207fc53b8511005a29a4546808b011e4a6c1e8873b140a3c5469381db08062d2c07480fb14660ba41c58be11845095612881ff0ffe29da128c1d1063209420edc08f03b61f2c0434251811e022c0e882550c8e14441e8929b140a3c546938c4104a24302323c25503fe0744527909506eb018c0bd8a7284ab0dd41e681d118be07fc045808f16360bcc3888a05058e09541c3905507120ca4323877312aa256449b88050ffe0a8c045808f133a274c53a8dcb23de28f40e581c51111191e3ff8a7083ff074418c81d103fe09440478823253513363658a8886eb07441e690b68593083403741ff84a207441ba806303fe022c047873b1afa09dc8e290c3225a13343b041ff805a1504128864706ea017c32581d100c61fcc55486cb129e2f644508e170c8e023c0e886a70816310405585bb0b621da426691df0faa0b2416281fe926713d48aa48a1805a1504128864709ea017c554894d130a22c44a78b831792255449089370d96074403182a313f6295c348871315b622fc7998211165a152c07483d10f960c9c17b8fbc8fe7018c52a86810da2290c4ef8a0f1352022c0478efd145e0cfc02582e125351a065d2876e8c971504016805f03a2018c544817b14a50dd632382510116023c0e88375151a2a547e38a05058e192c3668681148d192e54a8c5f15361c4c50b89e706920a8c3da864b0c36185c03e881d11421a0452382df06562c0445489330eb20f143f94b01948e0cac16f8a1713620d2427a87b51706469c1e29055048e0d1c1c48c89020a0f9c24a88ab10ea24aa325c3cd18be2a6c3488713142e279c1a484f505461ed440384270d02291c16f832b160201f445083c505e6091c193838901d2192c1f34b0186560b7c0e282f3048e0c9c1c480e907de192e5d78e6286eb09441ba86cb0da21a04521437583a23f1c16387110c8e317c27a82510ede253c4aa894d170624dc4c28bc91162192c58084f50ede25344c288b112b220144aa8937079a317c1a485410546022c04787b51e3e0dd4545861b0c2e01f445082f3048e0f141c383891b9637921bac76f12aa24dc78f89211e6613d44a689851162253c5c18bc905461a4445f8375165b186c0018ac711721fdc0558661051a39121bac6911e660dd4466868105d60bb452080111e56) (q (ReplayFast.packedGroup 6 0x23441e58b1b069a1c4427490410dc63f4a0d8c12d0e7a01fc31b8b1a82f71c04059412d816202cc7f8807f0c6e0f3c0ab8cb7025a05ea059c0b100fe18dc05981d10a2235bc3e781b105aa0f2c0cd41d1816202cc1fd825100fe18dc4a5926f0f9d02ce058807f0fb22a740598a970e260744128431180fe18dc1e58b1b09b213747558d8484a32a7454b87130d961a444f589b5143600b4535858d14f21dbc27a86ef129e25544a68959084e10944928921100a1acc188825114b50c4654e8a970e261a44365802d0ede255449086b30422253c5c18a7914d61bbc21284f513d626d450d807f0c6e0f2c58d82f320aa0d343a28f1b064e134c081833f0b0a04745248687042a1c0c44240b380fe1f64058863701660c44069843b142a05560d881af02aa2d2c69690e2862301fc3ec8a5b13820ba40168a6b14f22a741888a49067227ac4da8a1b005a29ac3b99079129e1a5c34c8bd90b410c4613e83108b431c14381859f8716397c41240b3816201fc3ec863707962c6c179873d142a055c0598c8702f513561fd909a816301fc31b80b109070f443e944559bee35ba216c73f0f9d0fee944807e816301fc3ec80b12299034e288807f0c6e16cc2d0867f0ab102c6058851100fe1f64045808f0c6e0f4494d8e7d0e220b2c78a80d31a4e31040e8807f0c6e018c556894f17b21a9c100870106e9034e03f87d9005a02c431b83d11cfa4a6c38882c7048e0e241659055065207447d2870114ce2a4c55b894f17662f643868a3101a6284c4d683290e16205443383470e8603547d541db85d6081c18541d180fe144431b8a9d152e1a4436586ef084215ac2ac40b1805a01fc3ec81d10162017c4e0802d03b61c0453389ad13c6284c52b8a751a2e2a4c27a8bbd0d960ba41979073094e17645cf870d0d261a5456c41db94d629e454e8a5b12662a5a058c07f0c6e4a6c16582c70e220f440e887d905e6091c82a8327070e0e2419480e9026a43cc8a6802d03b6424c0168d39054613d43b98f71129e25544a68959170624844c288051792027c73180b10e02284c9008a450d96066410a89bc83b729ac50d8a79136a2a7454b8a490ee61a443658955129a25643778921130a20140588427084a07fc73190291bd9074603f8637212902ae3268d0e80ff02ac0e8802d017a0fec0ed8d8900fd0fee0e880ab005a02f411786d3159a0fec288876b0b6216e422a8b9887f700b405580bd085a1b4c566822f1382076c7738ecf20161cf41fd845507a61da43a0860b1a5a08c48be831f0b761a7c20590b3090630944b4896f182e201463e82e3074223aa241ca6b151e296c4088a3487f71b4c0498aeb07f5115601680ab017a10b43698acd03a216c42dc8ce702964514037442d83a202ac3eb87d307a610b401680ab017a07443eb8bed07f510b601680ab03a21f5c3e980bd19a20f4c575439b912a3a5205ad0c51fa102ae05581d1016a0e6c216819b15f110ee0468511087e346c23c903c885b1ffc055439b816a02ac0e887ff0336362c0e880ab016a1ffc2888cbd011a076c1cd8c1521be11e4241922e8737074405580b50ffe144404684d50bd90dd661c8a56816b02ac28881db03a20b5494981d103b602ac1ba80b50736018c28882d50d3e34ec20990f4873707440ed807f06eb074405581db0a220b541ba81b18a2206d40d885a116950dd60e881db0156144416a8d3d0e8a43848628b4b1a5a3c5487142d58026408205ac511242209cc1d4890715aa02d46a18e2e816b0f3c4ee80171c5d02ae01680b505aa02ac02f8d89016a0b540e8802d0156017c0ed807e815702d494280aa86d3031c6a740ab83a2076c05a802d01560b5485b880106e20f4c50a80131e9e2bc21abc70d22de0e6a055c0b5250a02d40e882d503b602ac527807f06e902ae05a81d105aa076c03f806306ae1a8434f820108362efc3e484230d9600b403f80630d4208041b4869f08363b3c20982a108161dbc055894f0b762f643d890ad25324a540a581850ed22f440dd831f041242fa211ca55065e2bec3b94369949a316c532435783a2076c03f806317f501fe882873300fd0d46651842312890b5605a81db03a20b541a5c3cb1f5a3c8468842d5816a076c0e883cb05e63eb46ba911d1a222bcc24081570b6907fe54e86cb229d067e0a2836882f716cc0b98769088e07fc10940b5816a0744016817b05aa039c02f417b805a02d40cf89c1069605ec46e8bbc82f705ec55641a787a643ac009890082f705ec27a819f05aa02d401681a686972ab405a802d02f60b5453c819f09ea069a16ac0b503b6074416a87e517da1f4c87583d313f90b5605a81d10fca2be45f6926e82f702d40cf89c1005a16344cc89ff139e298c52f8a6b14ce29340bd8a6522962ef42e985d5065e0e443b9859f0e122b8c807417b805a076c0e887e517da05ec3e9419f816a0744073c3cb216d02d605a802d03b6039c02f81d1163611540cf417b87a6236a05ac0e703a2169403180b514e605ec527414782de378a05ac02d01ce1694330858d03a2076c0318667096e0d5c05a814714ae284c554894f17062f244ac880517b21b2c12a8c39065e0e2c16a8ed31c660804353840b231217343318ffc84a31e6441482f105de3a4c1a841478b1a00b425b83571552255449086cb0e263ccc49b87051e3e) (ReplayFast.packedGroup 6 0x5560448085010e107444490bb247e00f401080330b7617ac68f85fd1b720a1434f8d07178e183c36486e30dbe1a9404e857f24322f9c10090050666360c3bb890f129e25544a6866d039219a45ec8921130a070c27381551fae2764619842504321fa2444cde90aca17f45e348858aee17d460044ff89fe1a5c4664841a1760aec2888e2e906b15ac5d3482794da173c55248118aae06dc5bf48018b7a1fee3098c0a8f4710dc6588eef09a63e7a3b0c765066a0c1222dc91f087a08ac36b8d2b10463c5481782f51a5a3b7c22d468d8d0a1a340ecc18703b11bc6503802d143d1a8e2bc87fa8c0f01a430346819eae1bda333c9d5154919865388a790b7e29ba32aca7109ea298a326ce6f005a18de31b817b14bd18de0bd8cf28c3728a46458a708bdb073451345d3970e045a2e8cf2f17ca0e022d2c7910f262a022d0c2f91c3513563ee86f083bb06a40ee448d84561c9a233c41d0afa14fc06386a304020c2a21dc88b182e0cb45368c2301aa1d94174830b14ba08040208a871e6e2a442c186df06e62a942e2842d9cca149a0e4c5c10391108e5448a7d1e26338454843fb98f22a1454785bd14d50f962de8c0a86eb1f7402d43518db61e021a5c42114190c4636d860a850719ec2464255836e066a128c43112a106c620d846683371954016865a83272a5456d8a9a80af00b402b417b89ee13d45374155866a0bb482c413b89a6137c346412d89ee2a1a058c0b101d229741c582e9146e02f4536878317b222a419681cd1c720fbc1da82df064a08ac52540b194ba0e2c17480b114da17ac2858eda816328dc5f08782815b0e8416f8ae907cd02ae3e387c90375029e2f585f514a2184c529407f9cf2430a02fcf5d060900b602f807f0c6e1f6c3e7802d017a252c2169165006202ac7f8926e80bf02c494280a700be01fc31b80b10f9e1f4c39d922480bf029c03f87d9015a00b4058863720ee055402f40ad814e02c462f8cae814f02c403f8637025a2884058812d014e01fc31b85111ade115416a81b50275029e1fd817b032601fc31b8bb5005a163450e80ab014e02b404e419380fe18dc8ce417b87f605ea096c0b1250a02c4096815580fe18dc18c851102aa040416a412d80fe18dc05887d902f600b42c680a7025a064c056c2e9065e1b2c0cd825507221e3c03f863706321b9c32f87b50b1a2adc4a7894d12b22ecc5ec8895130a2014674870d19de03cc2dd8ca303620644056899d06ae212c43d8b9f0606033c925814504d102b65d9870d17061e3c27a8bc9015906c65d9870d0d9609543c78013002a42ec01084f5015b02b41ab419b865e00b44ff899900fe197c2c68ab7129e2ecc5ec8ce90e1a2cf20c9c07f0c6e0c6483b865f005a299404e8a7309ea2ab41748191141e26a41c8878f129e25645d988cd100a1c343858cef15ba205442d886708460cbc68281e7040e073c11b91f2825b1634016807f0c6e1f640bd80a7063241dc54b8a7914d6285455490f712aa25344ac8921130a20140c987630259064e03f802d0fb229ac36589eb1436066c1db82d7247104b638886cb155225544908f33129e2f64197812d0325066e03f90f70e220f4c0c884f50c6e197c3da858d117e1acc3778ca504221084731835101d217420c9c9eb136a286c34a838b06060a442cf40a7863241dc32f8a4d132a272c4fd8a5b149e450c52a8f650d96064c0c890f715521c444a78955129a25645c1893712422614402870d065e3d7c05387630e1622fc56e8afd11a22862053c6cb155225544908f330e1a2564402894d130a253c5c18f65032227ec4e589951ebe029c3ad88bf0e161e8c14140a7955225344c28f6503221b2c4fd89cb132a1ed43858ac318661a5442087e9014e4a0a0c9caa9129a26144aa89210d9627ec4e589950f6a0ed43ea87110e763d940c881930eb622fc35982b311f9064e5548955126e1b2c386894f17661c2c6778c3315ba227446883c500f60b5c50c417b80fe18dc62f834a82ab01fc09dc56b16e102b6420887b1096225446686930d2a1fa413480ad1d0204ec940412d894a129c8c040b18162135454d40d3832605941f240b385d2308a058c07f0c6e02cc06980b1025a066c3e740b1816602c40bd80ab03a1034e059807f0c6e436a059c0b3016201fc31b812d0a22034c09a817b0362295c0aa844f05aa066c69e8aad076a253c44a831c836301fc06985110c6e06c20aac51100fe18dc21d815505a906c60ab831105a904b603f802d01661e7c05886370cbe04b44e0817b14ce26b45098a571a2e06c45498aa9129e25544ac8bb317b2225449b880519de1c2c1ab870d102a2b74425886711a2094425b84e906ea29148208c3b1bd90dd652b858d046e0dd41a6d24b040d09463a290f703a3005c009801511ed06c60d88f1d067209f452241b194ae26b403f8a13005a299c68b879f138218dc2c687730e1a253c4ac870b17662f6444a880519de0d5c40a884b10f6219c1ba81b124961cf4103915b0fa906c668b8a570f3e270448883750322492c17483051ca609a2096c0b3025a06c40bd8a93065e00b45338a7500fe2aa44aa8921129e2f643658a13135a18dc0e8875f0e1a1c2c7e08e5d102a22dc58d87111e66103a0e8c02d14ce01fc5548955126e253c5d98a13135a12dc3cf86370cbe33bc386870b15ba))) (q (q (ReplayFast.packedGroup 6 0x4c00a81c317ce00ac90c83390d9e00848688777129a2dcc3548c971f9a074407187890f261e5449482bb114a0bcc2cf90bb0a223e8c16a89bf0c1a1f0c388923b0dee12042d6834719120e14093812504e6451a2cfc02b2432070c5f386cf0042434419c8777129a2dcc2cf923f0c3214ca2edc49d0a41167e00a80170026008486880e30f1224a43c982bb0f2a229417981c317ce00ac90c83390d9e1ddc4a68b731f9a07443548c9700ca1d2444e83268a671c6c3e140e383862f9c0159219067200845bb90d080433444010403d8f2e2502019c7d900b5008600a80170026070c5f3802b24321b3c071892f0ede253c5ec8b83005a36e427b803d004200cc452879b06724a54299884d1c26080c20588cd0a421a4c2e1859e8a67070c5f3802b24321b3c3b7894f17b22ac494a40e381c6285468881c317ce2ab44a7802d1b72325c299823b217613f432c85c9002e004c00a88a50722070c5f3802b24320ce444a8bd9176600b46dc878d007a00840199295109a176c70982031f32233443d86931b8e09a232cc017002600540e18be7155a253c5d9922c8a67070c5f38aad129e2ecc0168017002a004c4b9922c81c7005c00a801301c50c965e28dec8057005400b801300860194634809d064a14cc05090d1002e0054009884d03862f9c3b98959100a253c5ec828b112a00b46dc8237006600ac27e8d11114a4a543cd838b1d2a233418280a90fcd00ae00a8017002600ac4978043192e2d1485d453383860cbc5f3402b8142434400a8017002600b46dc802b0b8a24a42de923f025316ec5c8402b814243440168db909ee070c5f38325002e0054009802b192e3444452832f109a0e2c3a18b550ee640140638959067e201484c8128864b0284868802d1b72070c5f38017002a004c1928a15155a253c5d98533125e1714688922c8a67070c5f38325142a02848688659217600b400a80170026010c64b823b069e2e4c91f897305aa40143068be2864b02848688d1103860ed405090d117ce325c00b801500ca004c4528325064e0cfc426838b0a65196605090d1002a005c00986591a22229232cc0a121a2005c00a8013109a070c5f3865912520ed464b806507160c94193833f0a6714cc88a4659814243440168db909fa0ed411b81c317ce005c00a80130066325c032878d155a253c5ec88ad114a0e441928329067e4a5442690050522233473b86590fce0272456c0a11a2243422edc78d007a0084612884d0742172c2e48e370605028600b80150026325c032884101410cf647d84a71866407c2ed40a1802e00540098033004200f40e18be7067a2e8c0508a1511430cbc75240a1992e005c00a806500260284420c3b507762bbc45240a1802a004c00b833d129a2dcc420923f0086325c03288a11f020744363809d0e3602843de88c30c1a1e4c45282bb05e622746ba8ecb1ee922762f287b507aa005400b801300860194363809d0e360284306889c914300540098017067a25345b98841247e1ed464b80650e221d1c46180a10f7a2294306879305e60aec19385e5113b41743d848418026005400b88410e22010c03286c70e360272420c841014225dc5d1833c81431ed464b80651b1e02843e14841802e0054009860d0c32184c42048898b7a13dc5c44659802a005c009804300ca31a219ec1c3155a2f9a0e1c89d1112434432c923f03861f7450a80150026005c64b80652432042416f832b114a1e2417983271fda0ed43de8dff1f0d070e0e190bb1112434432c923f002a004c00b8c9700ca227490c833d1fda0d0c80288a1118622941798327076a3eec3de82bb0f122b4c49448a186560b7c4bb897d182e20146f988a505e60c9c1da8f8707ce24a41c487af22f616ec616892e913b22241a0833c9113196491f839b8fb62fc20d2c79b027e07041dc862501da0e6c0d2481b85d213f40a080eb019239dc40d888e8f833f143118e048cb3197c00a80170026010c01586df095e19640168db9002a005c009857d125e16f42c49005038642ec30784fd1815196600a8013002e43443e0809d0e36004c00a80170f82196404e47c18db240ba32cc1c321a2197c0cd86a90cb2005c00a80130f121e4c3c8879512520aec0e888a5017a142c2f58acf201919660e190bb0d5218643dd8977182e197c00a80170026010c01586df1dce12bc802857d125e02f479b8db8838715c400a80170026070c4978043192e26fc2af87690cb218f491f89f91a22248c1da88a51cea401232cc017002600544df85111b7243443c98fed0086325c2af860d0ed213cc0e1892f00ca3b2c1918923076a0ca41a090050f82486406a897712fa196416f8c17100a1dec1f38f870a460e2460889288cb3005c0098015137e14446dc8043192e157c32c84f3038624bc1b98a150b8a34020e1c56703850cf600b8015002624041798d54838714244df41558bea14e2071c41d0086021404480870056038c78785770bea3c446dc846308be42ec36486d50dc6138c5c8809d2432434416f87930c461c6c89b40e3883a038c035806d2046404435240e382aa02240428087083a222485d923f008600f4015802101c62f1c230857d0afe1b2436a86e317ce401404e805724320cf46dc848b0eee25544a68921130a3f5c7dc8b4d084a03ac076899f15b607443528c9d2565) (ReplayFast.packedGroup 6 0x1aae18385251dfe3a0a32dc41f0bfa12d232bcefb12ed191e2c0878488a713cc65b42fb8372019a141c43718ca12740a5c81117d50106229814b0bde17942f88af305f602f401680410da61a7c8558c6d0e8201343b5828315de191a141c741005a0a0c1fe928d1f3d0a0e3a08283010a03042dc46478cae16740098f9f07fa43d228cca8b146239d4533414b8296114e17d8eeb017905ce1a08f7e8297052c28c82fb017a1dac06085b70b661aac725414b85f602f401680410da6191c17d80bd0da6114c32d8e0705f602f4229865b0da6052c95b8d3a82970bec22980bd0cb61b4c8ea88c902e6052c0338d2c9193114c17d80bd0cb6236c369802d0cae232246dc0bd0e8f1f747f2465b8da602143a085b71db216c40bf88db0b3a1eb421e87dd0335114e01682fb017a114c32d87b100823462229c2fb08a5196e32d8d930505196e26c8747255e022c18642fb8bd61ec432d90070b020bec7b785eb0a1646dc7588bff1a323cf4938490383124a9a32dc2fb189a17ac858910d1b7e1de420f890302fe42b217dcbe70fba17ac58e85670b02196c7b78bff0bd6006417d465b8bd6196a58ec5eb0a1614dc6df910d1d620d0c602402197c200b489e822f0afa2f84016878b227a0084117850b0a6e196e20f908485f7142c016815905f62c7479e86570cb6396c1094be7989a08ba5f0cbc717262f843eb8be58da607425c9c9b317262a725f0cbc715f61f5c05d4bd1a1061eaa05dc2f30796436c3e884df1e361d1483282c7048e0e1c1d580bb02b92f1e2d28a9f0f2e2a1a5e2c70115012e9613d8600893331e424c8c248efb28dc5d2877c977f0e1c835837e83b3144428a849d04ee433c8fd906b1a8504ee09d84d303b12e9e4548df2974b25a460b8c2a973b3b146f88a22973326046124b938f2e2a125a9cb53151509de13b849c971f1ce439d801296a72d4c533435186a229b25c4c613039a32325c3c6e118192dc63098d4496a728c479b8a8096a328bc53f8e03151124a63eb8928969729445268f37144911be2379086916b3f845da81b9116a066a5a2c21106b1069e1b881a6967b29fc27b8a64965b28fc27b8a3a965729ec27e8a86965316f464a4b0987762942062c0c501092c063e881b90f9d07f60c08ff5070207f413f40fd85d2297201fc0fd007d2bee8518a570f362a02096c12d14d9070e0e187aa902315c436c84371dc6137c4084af9821228e2578ca39206a29124e0c3b707720e3485c436b86d627042cc4a159652287465f80128497092c35049f993f22852577c5710dbe32c421b8ea909a612ba576c1b903352ba61258c6895c7127465b4ae195821a92321c6410c852b6676a837e95a7161c4a34acf8fae2b363e987d11e36288626f819a94331f6c3bf4a158f5a1eac0c68f5500dd2836506822f1912122c3d884d9002a391a506c6fd256624fc64480150f6127f636d929c93f31eac59284b31dad190e32180129383218444c49bf85f602124b9c4db12c306dc00949338d3e1a84959893f125f3f2426c86f88543007400c82a1191d232600c8c65201613743a346e5893a1daa300caed0df1127628a8513010911061d08f9488470f1c7c643518b7a2a1a058c423068214743728fdb15220d4405e80411dda02c21a8c51d1a6e19343728fdb13d20d42211d0a714d90d4628e8351017a1b947ed92b50845060e2c4804b0dca060c6a5801b1826023422084ae88472a1c54885bd0a3a24ba1a8c51d06a23bb43ee8a91232616f45438041016100ae7c28380802b387c1178601175a1ea43eb85bb13d218dc95a91930056298c5308015144d00ae4f48933005629c451682f3185a23645b98311084500ae4a58793069225844bb897512f6305c55e88b312262f2458b8c7d0fe6151c77f849d0056232471289a692c33d147dd83b518160d046cc871b145d00560e6866d05e600524a8c71b1e8923263c9900912ee25d44bd8c17157a22cc4898c7d162e3bfc20685931fd230743348143097223224a5cc0b1451250617c851b0ed524ce53e8c0b145524be54384f7232524a65f7891512470f3c1e68012922b2fbc3e990911223194400940df81be0212483cca3163a0212480c78b231923f66a885d091f7145c5ce47af84f64922345c6931c4d115631e802d145616ec2e28a350fb23d8422a87af0026134c85e868a91ef143c2868085083a4642475c43d0ab218ec408c55d102215620d4c1a90d0d237651b87151461236e2ce8b7e91971cd439b8012915b171453748a58d8234ac3a3489d8a32145c042459f886e1582044c9f10f75021e27e859e810b02140448087002521360a585b6908329b42e28a868fe329a42e28a82805f00bc2b0468595422b4455146598aee30020ecc1d90d0905562bd81548b5b3eec4408fc48b3f188c5708fba886b0f441e984350025134644d8962835b012c50480fb161206b4609437b9046116c115891f06f606d4191843d21e90d7e3dd82b70f7d0b563718aaa8577004c3208a2083a31eac34f81c389662efa093c3411489038e3a683ee813b15b41b9406587a6004a021c7f10a4500ae71185bd18f630742cb85930976050c1fc884f06be10aa010c5eb0081005e26884ae802b243448588b316e63daa009c013002a005c0218021013a1b544b04021802e00540098c9700ca00848688841002e)) (q (ReplayFast.packedGroup 6 0x116a45ad15d11692ebe5f7807f0d412bb626b8aec97331b4c5554b4b836a040a094c129149a2866684809c8d1f07cc10741298b761474094865f0b7a475c528809d1dd600b452e809d0082052c52786190cbe1b64512831114720b64074868f113a31946968421076a3bc45d78f028d1f2fbc2188ca309121afc75f8a2082971b64288814a86230bdc18840b7813a01043d880cb0d1e0e2414f80b7029a0c4205bc09d0db228e410782df065607dc69d8a4f1dce289405b8fbf115504a604e86d314a602742c1837314b61714528802d14ba04a452785d7189a26544fd89cb1bea28941968c2912d225dc752870d20f601663158058847338342204129886e08e204ecde1149a02f452886df013a17142de8a5b1fb6294a04ecde1017a3b9c04e8a531892378405e8a51013a294c7738a25039a04a452e86df17e21dfc3eb8a5b1432305c4b48b989433378405e809d14a63b9c5a541298c2633dc094409d8b061b7c50c8a5d14aa1c6c6268ee7144a378405e8a51149a26544fd80d5065a329c5278ccf013a296c1a083a1184a28e45688fa91a8225a44b786cd05be0ef43b18cab100a3ca4386870b1dee1ac2653cc2d16262542624c90f182e2d2a5eacc4917aa0532624c69f0a561daa5f8c5890ae2289467e8a4e96931b8435043258dbe3f6a0b7c14d0ed504a64f886131875019e0338a5717e204a45278a590c861f64626816f194e29520b7c32f005a294427e899513f6272c34887130d962aa4838894f12aa256417682eb124a2484402870519a62b6c79987d3084e1fac3f783b510d621fc192821b1e5a01dc16b8e5702de257a033c7d909062fc452c8a570252293c3068067054600b452884fd0fb231344ca89cb065e0f448488a550e262aa4365907112aa0bac176892115b63ccc62440678116023c5f88a5914ae04a4527802d14a213f43ec8c4d0672256c4a68985169241c452a86d500ce42425a4c08b011e1f6417383d1169241947798a4c82531f645a487d9208e28945f88a59065e00b45288a4d09ee03540948b54994f361c3218bed1ee61f4a5f8c7d917e131366578ca715f7313457d4caf94b626dc0168980994f266c15d8a5c80bf1d7c06b805e9337400c4f885e50f2a266c52c832f0bca032c3d8820107122d0264bc22b05ee0c9a646c20d1a3932062eb8c63894a236a62ac73118a9317e1df8d2898b71c8c62ac3bd0f793136016913c980f0cfc2b981ac98070bb4067830685771f6415d8c0297eb15ec29c850f01b92efe2b78a08971b1f5c3e84b6d84622d6e0ae876a8ba7174c291495fa4263682480ce5f1c9902ee01680ba91df1ed4480402f893a00ba056c32b0159113e0d9844e91d748d45c64441865a1102449c2f5180d1a260a98b6c8a27144c475414f805a053a2a9c49d11dd1456016906e86fb0df4464442385e6108a287c50d1cfd115683f889c85ef224c0a6415d8a1a0bda0a6c2f502b902160a6808482a7054c04240ff81fe021206dc0db0109037606e808482b3056404240c181820212061c0c3010902e605c808485ef143c042415d85ee021205fc0bf0109029605280848037006c0ae401980320572081c01902050dc619b8f4882c328fc2e28a3a81931da4064832107a6145401683cb02c20c8c24e87cb19020dc41da81f9044608c41088509199e1d04219855f0ae631fc300865108aa1dcc365894f12aa2e0c4908adb16a511565348a590e8210cc546855f1cea15cc519413b94aa28e46f68b5b1551032624e85150ed200b408080c9079641540fc906d03f5032634485530a1203ec5fa84f3019249745128a4d01aa2d542848a4d005a294407d85550202154c24e85c50b7a296c529813b06e242a2064c1010a2a00b40b080fb0aaa154c074849d03be1424289876909e603243ea904323723ddc39c802d15f61154328833505d22adc3659071129e255c4f18a8114ce26b43458f19184e47742e18db088ab28bc5118a3105d20ccc83840c9893a077c28484f3005a0ed41e883711b1a03245138a2f14561e6c1c5832f12be04ec22a8a350d962ee24afc32f005a28ac3cd82e91386289c51687730b7a253c4ac839317b223344028c39254a393a064d175019104ee3ec813b1ec10326279802d14c21e6c1c582e9065e273c4cc8a65154e2adc8398b9f129e256434980c917b220143f488df1bda0a2c43146898aa6142407d8bf50aaa040407485130a2a1da42798a3314d2257c3448a5892bf00b41e5895f177d1a2619680d5005a2a0c1c582e9130e0c14550888f17162f4c79b852302222a342dd81bd0fb21a22623ca231be22892328ca9514ca28bc84e91a514a909de2af855d0ca2193c13b488d8b7a22325e6c08f0116066c18c45f781c217dc5e64abf80962afa620ca85151e183c53c496592ca28aa61ec8c90ed530ee3dd8dc5230d307665b8a50982b10ec4b44c1394e61b3451e4c11951e073451a4c0592d221d464d42bb943a0f4c15d4c038fa61f4439d864297ff29043098a3e97f744445324827904e2a425f7cecf197a02125f5c7e106012f9e3f08dea936f26dc4cb8a5a844308241104be18ad6156a586c4f5161a1dca58ed1fb219e2b924dfc4f502190cf62eb83a112b220144a78bd91746488c40e902510b20cf40e748db89ea342c3b948c985f226fa408c0130e6a024a3a0c56b1805) (ReplayFast.packedGroup 6 0x25ec4be8913100a19c46d98dab073a49622f6c6a1127e1a7c49786fc88c325ec4898977157a305c63e8bc91fd23bd221dc9e90c6e013421d8a7d14c628b45388f45162630b221dc7bb16261eec4bb897b157a244c30d866d0cd2151c271842108c2102c29085ec86a302741928008806300c4679414b94961b7c362843b0d421a7c209841b06e637845068933017a3bac0a5835088772a941b983a11bc2209c3a78c2512d210ec374499788460f240094351952228dc1a8822f013a0e2c21d88ab1b650d463268a9113d20d448c9474f8e9e265a594c1cd066e04524c5c15d196d223e65b82f319da057413d89d50c02262a1b9c6df1fb20dcc3ee8aa51bc202f45368fdf150e17147738a370742305461243738b061b641b98aa507423b9c51b8d071bc21a8421d840b14da08044b484411f2e223c5438b8b02962f0c53d49d58df21bf426c848a9317327c46e49878b8a188c568494399621d6246ec37f07920f1c009474f845e3f7a362c6c51bc229b2076c0ed01d62b22362ca9f0d8a262c86c851d15220d44096874f13d23b9c8c9474f8162292c548851d05be3b9c51b91931856183447085531092201417a8c3112863c0c074838907160ed404e81fb064d1b168bb832515490106093804107362a7c3808435824e01041cd874f0e8e2a92020c8dd0e9e049c36f8711008229ec21a831314f110d602088dd2125010636280410e9e1b7c1e9c43506820bdc697404180820f4c86346c58082049c8bb43d380821e7c3a7812707a6152601687e11b7a0c04117858925150f4e020879f11ba1d3c09383d3165627a44ea87e11b7a0c042c4919287a71d3c388854907a20f4c84545498e9e1c4436f80410faa1834775871100421afc3608dd1012610842188231032205340528b430ed602741d084f302ba31e4612898712d225b44b787190e2e222c55e8913100a23ac2a48dbb1b6616aa020c8dd0e9e049c36f871100821b141898de1151e3bac51a8c4114d60fec64a46c5824e010446e874f05fe27a47758a371bc229b41a88c94808300b40208aa489b72f14542431399a22e343eb83d103721e04009831309b61b124c5c041231d251e3eb877e91bb1d3c3888ea88e9f049c3888ba90e9e34443eb8cd111ba3d0448848dd91ba1c4c53a88dd0e26251c5188127175200b454087110e9e3444668860d0dbe1f5c3bf839b131615f45948d1a928f049c5d4874f0dbe34443eb8da891bb049c5d4874f1a221b7c3eb8da9024e2ea43a78d110fae02ec0938ba907361c4436f898b0e9e34443eb8a2f0efe2e341da809d1cea15f4532474f813e1c4c0938ba90736262c01688dd0dbe00843a78a310c8e00840938ba90736262c01688dd0e261d3c51892b519cd23764c589ab0b7e1c4c53f4881984a1c044d5474f984a0cb44b6896f1226201438883a1039a2eac1f783b50e9e1f54306866e824f44c444089470686049a440c589024d070662f88811ef5049e5cc8d7b0e2a1ed446e8127153a1c843918cb90b8a2a04117809d1a2e0ba41968c2317b222a40e04cb9973235ec3da88dd0e2a049c54e80d500420e8465c41c18e9a1c2c38680e31e52070456f4b999a1244c2093c127173244c2323c3430c8d049e8988eeb024d20062108d5a824f01046938d7b09ee1ed446e81270fba200417f41278f6a23740208d271af61c5436f87811a7a352c5458d4d046e049a6a6c05b23d5352e53a8623165134f673491309a5303fc2ae4d278e2a2a0268dcd4914c92ea65d48a989a232a5c3898a9c9a1f407454b4d0d8ada159c6868cf318f1343663c848d003d2c865908d4d0b6616dc26b80129643055c5904d0b8e22208a642c7690a6d306e36e8c1a8f6704a440e8c850f65340681b822e99ff3ac42e8491981b2002c48c4cfd8c4218944104cf78f261c84313836c820f183c0838fb8810301b40404cf3801208bc04e4ce78e020e843cf8b9314ce2a045228a1313c6339c7cb832b015a0b7c366896b12c625bc49b8b73100a48040cb8cf3175245dc3ac8c5b15a219d43858613103a3c8a679c79f1726299c6738a4506560e845408f970d9a2ee454d8969182e0e6c7738b5299cf17145e24ce1978a171469c48918e3e22421e6c7d10f9e0f343214cdd8f9e3d043214b01a1ce2c047a08012930f2a045338a31148a0cc44c34cbf9f2e2a02659ca2b01aa2982658ccdd1e89329e1df8d66994718fc5004c93877e3c92488c64f122131262e58d68988b06547c14c2987921a225f8c77316ea3d125f2c6490c8a004a2e9c0d50ba52f5e19f8bd695772aec24e4bd781f62ad41f1843d02992ae63168da2943328640d780189433479c0d7801a887f158c21f85588ff719a433684a118891d2e38e874b1c4239ea397cbd70e5e3e2a3edca11063d115636b805686a715bc55c41298c520efc3df40b787423e5a04eca19149a04a47738a2506a61f6c3eb87dd14ba294c04e8a5109ee1fea04ec3530fb61f7404e86d91432293405b804108aa2eba3edc35317ca02721a9c09d06a629745f887db1fc92fc61a98a5d005a29446578a5b1dce289450c8a4d0f0f035424c435394b63b9c512809d0db2286452681290f6a0d4c5298beb0ae2293c3c3861919250d4e6578a5b1dce289404e86d91432293409489c506520e841a980d512d2350460b888b0eca08e42934bef876a)))) (q (q (ReplayFast.packedGroup 6 0x1a8e03b814487332ecc7a8889507760c740b584a722d20ba41cc845517b21e3c1cb86a3004a02a440c8815186621a4441883110961d2c46f832d01b238ac28f814500ee05a4466474b83c6081c7a8816b07761c046f88287114e01dc3918b73028a163c60f46a3860a0c24195802703c633aa22acbd917661e3c1cb82e9012e026422a89ff0e96285c3a783bb1ea20fac2dd88a716e61a8c063830506120cac1008b4913ed1d3e50f86f107363be450546a399c6280c5f98fbb14161a8c503474b865e11544ff861f883a460a22acbb319d22f642e785c51416281c3788455142e187c06a89f30b0e34d4084461f8a3a02f41cb82e9060a0ca430f8ad313e5187e1cb80b288ab171450385cf14160e5c174874313e6115427a8fa51405115630f89f705d20e5c2e2876d140e2f645c1874b019e0c2410084551bb21a9a3a5c78f05d223340398071009e22543a5884f10fe05140b4909e8e971e3c17488cd00a22f644338e3f1871187e2e286f100e601c4027889517b21e3c1cb82e906660eec1829169063a033c28f8145119a214459d816886bb0cc41cb82e9060a031c7478e77187e08dc3c78e85139e0d744ed841d0aee187c612435d8692197c004835d005a275a362c5cb17711aae20788bb085514c624e8e6c888f104481d853a819716ec0168447154a1aac065814b175a197433f869f0a621b12065c02d088e1d3c065874b0f161e8a11cc33f0105032e016844715462a9406585bb005a1dcc4a78bb304711e8e0168aa3088e2a940658b7b0ee51d3e016812c8e970bcc643828104e6169c2438719932e0e1a355c02d088e2a9406585bb0d561b4c36b8aa3025a292c4ad8c87129e2ecc3808239153e0bcc14082731b123f8c2d3924d0025111e01685e515e6111c8a8889d0e321aac36b8cb722f11aae01680570d56052a38cc4470d3d1ba67f180128d571b8402b40cb805a1aac2dd80cb041a2bcc6439075154a1b141978aa28d8b00b453680cb041a082410080bd162208bc205809d01fa0e5c11c8969182e222c8908edd13fa28da355c14b14960ccc5514447888e00b42f58a6d0bca102c2dd8c6d0296292c551833311b645e43ff8a7a83931394308866881d70724075895e8ccf10644c9461f8b7614fa096c12d154a2a8c30f8a6d104e199c355876f129e2e0c5d98ce914ba1b1434f840b0ffe4482362c6d500ad1aae364832f07422ef43b9875d1682253c1008b83163e1a9a333c827154a3f7c5de461f954a1c343858aa31522287c4dc89ef083a342416a8aab0d4a2a6452586c900ae0804554833905be2a1c3338fdf12aa255c5dc89371776244c1d282410e96085c79584e513b218543fd46098c2a2232096c12d0fc645e42d1c6e303a10ae64ac880517460b5c15383b70e32098c15c412d825a2a7c3f187ab0f5a07446448b2509661b8c76b412d8fc6344c5518bd114da3d2c096832f0ee6253c5c185210816168c3658d071531168e5e88a6d1e9604b41978773129e2e0c29088b316aa035c1c986e7178e2a1c1a48a1f137227bc3d68c89092a1c141fa869905d62732275c2e715650fd63fc881510a21fbc1fa8e1c895f3f7c33387a71549118e44e818d0312213424480c488773f845a190da86a328fc0038a508697037429d423999d229720e9c01d13a901fe28580cb00fe05ba0e0cfdf045e26da072c6df01ca070414180bd07c9070600b80e51c761f8432f8ee70ae2013436f814b0042049c0e080bd03a626d44f58a1b14922a145358a35153a2a5c16f84f701aa1b34382834b195608e490387290b8e170c2108c3308ca1ecc2718cf88697292436682df143627ac2314239982e32ac293834b240d074e3808ce7152503967738c7f009a005c36f814b01ca049c0e9822f04722a1453c8a9d1fba25dc60b8abd198e47246ad83fb081610847da4239847234e41d0835112d2258c5b98fbf1e8a28aa1a8c3a10e0232fa11cc63714be29bc51483a11f2e25a4445823906a1074e0a581090139039677380170dbe0f9405e822f175e0ebc0658d0701ca227449f820b2566106c63286f900de16bc2d184450e6e063c5f581d310210f9636f85ec86a3305c06a8fbf115a149a0e0c6df0f4506c654085c514cd00c627781b0802f052c018835103823b9c66785710dbe17b40938021064a0134577843b07ca299c51d8a650c1232ac00b43e58dbe0c942f68021024e15c40268aef087612bc5ff8a3f165a0f9451144af8dbe0c942f68021024e15c4667804d15de10ec30f8c1719562d4c00b8b3d16a1005e17986910d9a1ac421080170abe1194257831509d6322456c461f921e25dc30f87bb0c261824540461f945e2e2453f460992ee24d445586cd20922dc46a28f1f0e0a275c4d08a2b0c3e0b7c62d8db3158e1d6425086088877013450589db151629f45208a6315ee2a2427b82df0d9a10ec231c93512ee1d6433a8c5b0f661284791443b8d22305c65586b10842119423184af09d6102c6448c530a4d07060a586df006217b40938021064a18dc4f48ee718fe10ec0e08a0b134a276c53e8a4114c628b45388af71e8a1f042e185c712ee03ac60b888b157a1aac7388bc283831e7c0e085bd140e275c51f8a6f13422a04515905712ee305c75d8bc31e2e29fa0e0cc7f0c6e299c4cc89cf1476297c5138a6118ee0b7c0e681c10b82) (q (ReplayFast.packedGroup 6 0x26ea0b5ca1f00e201cc0288075009e014c10e89710612285c367809901360d9c50d8333055e05ac3808ab7042227ec509895507960bcc49b8759064e1c4437c86f7163609e426b896086cf1e7c1848a17067201c4039805100ea013c029821d12e21b3c04c809701362aa44aa8959126e20143ac80f307da1c4c1c5870f078a228c4964325812a025c4ff84f70b7a174a184c30914360d9c50f87d7005a0c941b98711008238241848a1b06ce287c1d7c7d710250dce1848a1b06ce287c3eb86f1064a282c038807300a201d40278053043a25c43668f1f1276244c04d88131c7627fc63d8a0286cf08dc3da835d9bc20392198c61323190c96184832514350c263cf821d066215c42be85890b060c2450189ff017a27cc1fd8367121d0cc636f8dfb06610d5e1d080f286631b7c038807300a201d40278053043a25c436682370132026c1988875126a1d64020871b143e00b42f643319cce0ca43c2430994161e7c04b809b056215f4339802d07f5090e3808ade847f32dc4fd421d843a09c436a8201046e026404a809b0486285c36182111a1227fc07282831dce1ed41cd8a0313e61bc4505833718f6332411f42438daa1b4404c80950d861afc1088711048624f478f421d84e2080411b84371a120c2410e8a16861327fc5018097013603943da802d07361bc450585bd0c1e19ac4878c171e2e442a158ca0b143e476c91986191a1a280a157c099012a0ccc6fe42718daa1a8210ec3330da2256c10e8e66833f275c7a289d2833b4494062416b815e0ccc40f414b89123d6c8fe40b186e602c2087c7dd0f0102c608780b1214a052a087c6e1029502c62be8a91029629b42b885890162043a0b4c79f10f1043e413864d0ef902be0c78455112a2f645d9878f072e0ba43d387010e1a129c057851d021e172c0b488df061200943fc88191066220c48c833506620b5452341698402374c057410f815e14745d9878f072e043c3d384a70e1a11545ec8169033e009c0b58237066600246b1865f168d05ae0b4819f17661e3c1cb87a70e1a1c0444a816a82d30d240c7810f015e0b548b640af976611540c782af1362043c534835710f6212c3c78cef154609c41cb87a7112a2f641748007015e0c2428f80cf033a23340b48364855f09c45d9810f0f1e1c341cb87010f4e22540cf835d14da001c0b5c0af02d6427c15781e31bce21fa057c02717661e3c1cb87a7094e1c343808455112a0ba43fc8819034e21444348883119a081c15780af05610d760cf802717661e3c1cb87a7094e1c343808455112a2f641748cef06ae2064425887b10d20abc0ce83050666081c00582b183c639420cecbb30f1e33bc1cb87a7112a0ba428f80cf119a05140ce82b0833f0e5c5ec832f11bd05a61e083c302d2067a158d169063a1a8c0b4427197661e3c1cb818f021e1e9c253870d0e02115444a8bd905d216347cb85cb0fe229b44cc89cf0ff2206440a88331106001c13888df06120cd448c427197661e3c1cb87a70b96129c22a889505d209c42c0410f831e115444a8bd917661e3c1cb82e906921e9c253852b065e2cfc59c83051ac60a443fc881910a220cc4348883021e1c04157813501520d740a28f970b220ac44e788cd020a152471f8a5f046e3a1434984390ca10d7603b83b9050e45a2087cbb30f1e0e5c3d38bd90a560cbc6b1845505d22cfc2538b390522206444188950e02043c157c78f072e0ba41b2909f055e0a1a087c78f17662f641d7852b065e2ce414883970f4e358c44a82e9167e129c22a87f91066206444183050a3a1c0448c865f168e21a42c888cd1c7e0d741cb8bd9176614ac197878f16720a443d38d63112a0ba459f84a708aa1fe4419881911060c1428e8701123221a471f86d10ee62564402895517762b74435869305be37c41f783b7021e087a2a4c39717b22ecc295832f1cee1e3c3d38d63094e11541748b3f16720a4440c888310d2225427e8773119a253471f81e7130a09a4458858f1d6a3a12295c5490b0e0ed4295458797661e3c1cb818f0f4e00b430f87f08a57063c5d9878f072e1e9c0168a830b96129c22a89b10e1a206444187f910661c047cb87f10b7622545ec82e906520cac1968a3312322574184852b0b03069c46645498f3e063c016914d075e22548b4831d04be04d437c86fd0e721cec7e4801323060cb48448a328a570ebc32f802d031e14ac5d9878f072e1e9c2538455112a2f64174832f18722cfc6b18291168e205427e89d304e114ae54184fd14ed12be4f389b115910ebe016818f17661e3c1cb87a713ca1e7c1fd832f0c3d09c62c88e2d03c6427a0d3c291219238fa0c7c399031e069c138802d017a052c3708bd484e3069c0168399031e39045ec83970f3e0ba413885790a9109c653688270b0e1e0a0eec59d05f5069e0c7839917660e5c3cf81a7150e12bc7cb857914d9069e0c78bb30f1e0e5c3cf839b0f4e0fec2c0816f23061a7c3708c7e82df105c295816e831f2ecc3c78397073219740a587a70b760e6c3cf802d07f6143c0a684a706920ebc22a889517b20ba4380870d135605bc82d815d179a077c0d3832906862cfc1828d632306031c40c841f11062754134825f03f209c409a836300de0ed40c781dd064d069e0ae814d005a1d2c30089d5034e107c8af831e8e97097c0fc8cb506c5) (ReplayFast.packedGroup 6 0xcec087403b8076277c01a856916de27840284113806e27bc01d89df006a18f411d843f21c2040494d8012806f044c01b89c6822700ec4ef88230e221b5c08989c317ae00d407c89e7065e1dcc0cf894c8227044c07c89e7129a2b5a089c1130a8200ec4ef88230e2200d40cfcb731186067c81b89ca822703e44f3833b0076277c11586d71a5600d44e9834f06f6116c18a82fb0ab6158c08789da806b03e44f389cf0226270c19d877312ae2f4c01a4113822600dc4e389cf0076277c4a689850fe6060e36b8bd6822703e40c1403781f2279c3688036807310dc754853105421b0a01bc0f913ce0ce407c89e700721dc201ac035006e044a01cc035007225545dd8c9a82e710dc75486d50e7a1b0c8628b7e822b10dc36e8abb159503e601d89df1a1203e408a89850fe6273a08ac03b13be04540d6839b0b0605cc07241ad93b604544e7883f0076277c01b8c311dd6270a08ac83f0076277c36c8035006e429c32389c71386045459489da822b00ec4ef89490652221c4b186d907361d1c4f789eb07423d442dd846681f300ec4ef80578da60a0a01dc05713a600ec07c8e3a821f00d401b81cd022900ee4f3810f13de1b2c554805713a603e401d89551242334c50a89e2821f015c4e98243035a3e9419789d7021e1e4c4e38333093a2efc365860d056106b602b89d3048606b424e8333064a271a199c33f112506b6121805713a615cc19289c7067e06b2192c339021d0ac638d836c821f1b3c08787748487270c56b810f92aa248408741498aca3a3207cc0f913ce1b2c02b89d301f2279c01c803500760cbc3b8894f12aa2eec49092130d6e1a4438889e302921dac24e86f903ea326c35086e3138d05265ec82f3029a272c1c58ac109d5043e01c803b0d96455a07cc039006a03e44e3810f13de00b43eb839b13ae27ac4ed878d0b7e1b341958c051849043e07c89c7007200d401d871b0d9a0cac35b8b27193503e602b8e1f13a5015e01b803b021e275c27e805701f227bc1218149073615444ed8abd121e0ac43eb89eb0b7e1b344e392b51916270a158c24300ae2eb436689c68487279c3658056847f2e041068d1e83072ab44f340f98076043c4eb84fd006e188c2a88abd12ee150438d819e80af043c4eb84fd007200dc01d80f913ce015c4f581490aa2239447488b312421ad435b86910e22278c0c1871b13dd060e3c6839b13b61bdc2df90d48293188c30780b10736276a02bc0f913ce015c08789d709fa150401b803b0fba1f5c4f789e90cae254202bc05703a103e608789d709fa03e2087c10f13ce05244ed802d13de00ec01b86190a9e05ae42b89571559052608789e7006e00ec78789cf09ea0cbc7b8410f8d5202f4285810f0af21784600410f8d5202f401689ef13b618640878abd12ee371481b809c821f00b44f789db0c3200dc01d854e80af015c36f89e680af1aa43b6805713ae13f436480f991ce22c204dc54714dd026652f85bd14e1025e4c0879b150902563ad878d0d6229fa03ac3cf07020dfc6a18153029235e43d687d90fae09cc0d791050f6201bc68f84b109661dac24e840500a60c9c190858b2142093c22e407384f609cc0a9814908fe01ba038c08d11b9014e1938321067e34c2028c91101f1013e04c8a17021e014450380bd1e1e026450b810f00a2281c05e804f14361bc43c4850b06ae280c5058333077608fa028c051009e286c1ab8a030132285c0b589f7012e026c0298a0b06e616fc337890f182e429c79b89fe80a7026450b85830132285c0b5865d13ed014604c8daf142d013e0278099142e05ac85389f6809f026450b810f017a281c4ff8357140605ac4fb809b009e03544f98051068a282c1b98c7b121e2af47798182809f026450b810f017a281c1ab863713fe280c04d804f00a2282c2de804318f501464f9809909aa285a027c099142e043c05e8a0706ae280c038807300a201d4027805312e2025404b832d064a045c505883f07362dcc4a88a1e821f05ac4fb8099142e05cc2c18099142e05ac4fb81730782280c121810f14361e243da8a0b05620ccc48683b5073231444fd43c182d627dc04c8a170782282c2b681728783043c0b589f70132285c0b98a1b0486026450b85750ace27cc3f689fe8667025c04d837317d22fca087c3330782043c4ff43c18132252450b410f82d627dc04c8a1706661b6c0878a0b012e026c1ab8a0306e613d4338890f157a151c2108ab486af05ac4fb80991c3e285a199c16b13ee02641a08a16848705ac4fb8099142e1b6c50f824314361f5c80b4243943e090c0b5882313ed090e03a807300e2014c02780510e66090a184c7d90386341a157c8f7180103ce057886e810b02140374099865e026404b877312ae25645e9880501e60fb41c583b513f60bcc184816b13ee025404b831f064e0cfc157430980e201cc0288075009e014c0b589f7045625c4108832f0ee6256440283571436255449083c10d960ccc56d830884730c7c11c83268783282c197877312ae25644898805246603cc1ab85bb07121ec450d43738c1e1864378411597b604521b3c7910f7d0cce49b8f1f0e2205ac4fb871b1046283a184ca1f0576284a10ec14d082232120b5c309142e0ce40b5807100e6014403a804f00a608744b88309142e1b3c38d8f1f126a2e8c55b42af81d2))) (q (q (ReplayFast.packedGroup 6 0x1fc010878d0c1a1f541da80ac82df007c01087cf0c1e269431086250f1a05bc44b8969016e1c34612810f0b1e17242e5880f054202741ab83b7063905be60b801f0f9e1b840b7865c902705fc50c416f8d3e102c0b78c7918fa043a3e7c01f0dc200843c6879f0cc21a7c2058c2512d2305c32e816f2216297a031c70100c51e061da83628eff162c1f746bd819e035c257401f805a3a6c00f4483815e25d21bec4230025053e54483d514e501fe52083d51479018e54583d514e9007e031860d06fa1c0454587810efe1a8434f814f090600b403f801f01ca111457444838c1a1af21bec0630c1a1c041ea8a7506fa1e04350869f0652120c35ec9e90f9e4acc39c8fc8890702743cf802d00fe02c400f91d917ce1af451443d58c32183c058802d00410df63068a75029f053c4f487d30f9e0f3c39c8482829f0df411740638c1a204c1ea89e9016218643808a750da6053c031837d8a160df21eac813005a0084307860d0e0229d440b83d52125204e409860d102a27a4117850b0e022a2c1bec37d0ed5205630687d30f9e0f3c24187392291204e306881313d21b4c03148138da6183438083d5151520465158a51066a30fa3e6cda713e22972323c53b018e14bc35287b104020e242d0cb650ee10a6e2fe8d1f0bd632240af85a084b73224591425984b20a6c12d45338c2618344f68ead14c10cf63b9894d16e6317c4a78bb319de13d40868ba3177a191c1de833c868b195c79541dd8e420dea044c7ab150900860ee808901620e6c53e87d7150a14cc3af80970f9a29844b280210dc20d145c388110d3e32dc1798401017e0c82010c53307ca0082407c6e10d421a7c104841711922d6a3e6c5330042077404480b10fae223c04b459d911e0272299c5331bc22982299c1dd011202c43eb8a85073629f42e78c2512d2305c6818ee714550d46158853085b31dec35040898f6a022416c8a850e022a041a8888f01c910ee3868568860324fc6d242d9a56a28ac0448a850682429c4e28a610fda29f2044c7b50112045e70f835c8113022453f8311011229fc3da8d0901c902263da835d0eda1c6c53787b503ba1f744f48a7d046e0d0432e8ee71456045c4bb8c2f0a66022453083b505e6372416c411794560cb40e68c1710862af46178a61196632545e181170b9a3bfc40741dd975a20543e681dd0fa62fb403241dd8f9a33ec19486d30b3a0774180839b1b5228ac3e88915144229bc12a8d2d08761a7c04e840b02de0ba41c58f3514c11f363e68a811026027405d8818902738ec5d68a3f14fe0e6c3e68a810d22008456683b5102618dc7f947cd8736205c5d68a15143a0f5440f8a210f9a06dc0d98b850dbe24ca1ead0db07a9205e36988171769207e3e88aed0ded207626b819a90331c04542481783ba3f8240ac81301c90f5650e87cf07aa1f4a408cfdf0796025a3ffcba509391fee047808b03351fe68ff83728fe722cc47247f180c222e21eac3d50e7201920cfc2f5033d1fbe1c382c304251fae0a680ff1f451fa6149814687ab3f2c1ea44cf862a3b22091c41d17f23b6c36f84cf0a7e23dc091423f8dc608fa327c64f1c61181e03686068fcf0f2c66d8b228fc3105c46444838336120c00947b3813a0eec7638c468a7714fc29d8d1f22a20572091c12300990f461068b80862f053418b80c480cb0f44032446f827211ba3d1d2b30d491e161ab8f228e9f107416a8ed6808301043a7477d8e22208c898477591ee3a223abc2f300260f24109446382ae022c79783810426118c1d9474f8e2a2a6a2dbc89d02b216da3a5c2830f7d1d1e5468a77224e183c0168a828de3072c0e28fa105411b6e1cf8ee88d87382c37089f8895f0e6415043f586ae0a82027c04f095d069e02781a681d7013c0754035806a013c1fa46a3806a013c67e4461806a1182076c035009e03b234dc035009e3df2337c035009e1fea335c035009e1eca32bc035009e224219ec04f006a0cf2237c04f006a11ba328c0351381191e02780351141034e01a804f01a518be01a804f1949051e01a81468b57013c2d5461f806a013c41245dd806a36c22e9c04f1255164601a87568b1700d40278afc8b1300d40278b948b0f00d40278e7a8b03013c2ee4575806a013c93b4573806a013c911456d809e00d43174569806a013c83d4567806a013c6e34551809e00d47524137809e00d409b454f806a013c5974549806a38b2298c03510750c6e027831a8a57013c4de44d5809e3bda258c04f1c8911fe02780351d09119e02780351201117601a804f0d3511560278b46847b00d4027823c887f00d44ec4411806a013c7454011806a0042202c0350fd50f0e02780351c210f0601a87ee873300d43f4437b806a013c5634373806a013c4104357809e00d440e4003806a013c001433b806a013c40b407d806a013c03e4325809e1fe218ac04f10310186027806085f7013c40a42b1809e2b72150c04f18650a0e01a8db484c3013c4cf4243806a1f9a0d6c035009e09820cfc32316960c7a04bc097195d044e50c855c821f29843078a6281f326043d34051918210aa01dc6d1147900de31d863f002500d607c89e7065e00d401b80f913ce0d3c2798050806f03e44f3832f0076274c01b89ef005a275c27e80f913ce01465a788b0807700dc4f780f913ce044c4ed803b1386) (ReplayFast.packedGroup 6 0x3640a2845d03c60d82410c6950781207e010877315051f862eb832f18c51e960168021150602bc604474d87221e3c0108a8313421b4416f833917721dc426389590a3a2014386870b0992115229bc773129a1e240868c8107e9106617c924e857b29dc52f82bd149d102624e8560861b1b5421b849d020203fc209830d081106a60db81a881bf057429b85390832037c037472180fa43fa275c7e109d519c621f867087871e5c41583c28e2f29a427b803c867b008454184c714c217642eb89a10f3e1e943868717067a0ac45fd886b156e25644028335156e256440289551242253c5ec86cb06063c9c17588f104361aca19eca610e0206c43d080211506131c51f8d590dae008454189a1091a2fdc5378733067a2a1a38bca610bb226842eb870d05f6219c3d080211506131c10081a7040e0bac74e911b0a3e2b0a19ac74d0cae065e1f3819707dd07960108a8314c203545c1833517b2148c0f287a5061507960108a8314c203545c185230bb226842eb870d05f6219c0f2800f098e081a0f2c0d51706148c2ec85d7066a2f6438682a107420c1473b81e50731163e4568a5e898f0ce44ad82df12b22014866833905be256c4ac880509921b444aa89370e162eec011894d130a35643cf83fb0b76131c3868f2b0562138c3d087a511a20fbc0de872106da1c5c42085c509d212ec778858f14dd1c8646884bd09d11c5e19c82df12b625644028955126e1b4426484c70f4a0fbc0cb870b1776008c38682b110b635640e781bd0f420a84795894d130a1e7c1b688410e2e18dc52f85470a9612ec08583570566326a38bc4e307f616ec2c7c63d0ad61a1a264c3a523e1131e368833912b6255438582df1776008c4ac8805098e065c3d283ee8047008c0138248898f0adc1da8339103e163c530879f07f6132438e8721098e1c5c5fd8841161a06c4882863d14dd207e19c895b129a2614368879f07f61714386870105420ac40d883570cae33dc26484c717f62104882863d0c6e151c52f4817856235ca40ac1cf07dd144e6328513093a34a21d7c73b1221053e01683af14ca2cf40b48a97029e24c4517414f82d22a5c3eb8e3b07362a240168a7f0b7a053c60543af875e2a5c0b48de114c91bee64485838f623234350457988da170c2c943ff980e074e199849c831f159488c412787fe1bea04fc27b1a86327c0e940558b0615e432e858307420e6c05887890cbe1e7c04f8109013a40dc010888f024e015438089ad148a0cac16f86cd0e1a1c2c0c7897512f225f45d988b3126e20147a1875924023e1c2e583bf077a0c9417d8adf10a2217c31384b9039e25dc4458cab042a15242cd90670285063e09486751e8a316c3dd8adf14ea18340b18af480ab0e6c05881270212027481b802107421e242dd85f31ea23ea4568828512d2258c4b783bd0c1a188c43a8b73100a203c86383a10656015416f870107de29d43858b6f0542071c518409f8b060e6c058879f1486063c04e9037111e027a0c7c18f174d203e094867506ad1f7606a8a308f9f0f044634787802618ec346413183aa03dc09841698a3a05a42c1c39b0b061974072457d8cd2186c2718c751de1130e4f0891083833bc45e4898318f505a60b481c1005a00843c684f70b9e1b7c91544998682032465b41c182d2173c05884c30042184c6b284f70f3e14740e08498898705a405885cf0a3a02f4117809d0012342c8fa44999ea20e844b18ad116e6226c1af81290b26165c261837b048a12640548167028505a628e857d02d203922becf070a3a00b40108681256a15f2340d1490b3b00b41f2457d8f0e28b21bac375021e0e6c058809d0fba2eb4084437586ea043a2a9c12906be0dea0b7c16f039d0ffe2438012863b000c46a416f8676217a091c4e900c22352087c6df1556043c09186df16ce0d0407241238dbe2aac0918341021e0392091c10f02463b9c51a8a79154a25244e28a6b151e44d464a83fb045e3c2c04e4123821e048c4e2834106b9048e0879135151e3b9c51a8a790dbe2aac05e8a6b192a16ec1fd81118afa048a087c6df07362a3c01680211dce28d4608810f16ce0ca41a08a491bc20fec53584f718163cdc06a860d11c2154c424880505ea04447818db301d20ed41c4838b064e07ec52d410f8dbe2aac1cd8a8f1dce28d453c802d004213f41fd8a6b1882302a056c1f3046901fe04583cf0425018e1ff869e803f007c01080ad0b7e26943cf86610c42189463c85cb0b92018c4b488ab02de01fc16f878d07420cac440870d07ce0a841ab83b70b3902b600f80210f1a32ec031c01f13d205bc03f80210f1a183408787110faa0ed403180ac82cb1c2c1584063803e27a40318165021e008418e8625029e195c30789a50b92172c38682b0821f007c0878de118f1163e1ab870d0541059636987331bbe35f4340410f803e008418e860f134a188431280630dce32ac60b816f00fe27a416f878d0f6a1e7c30683a1065602b461283b512d6258c4b79105126e2d74402814f07de1b34799870d0e161d6410a8165042e23c41db86b7013a223c4c1810e82cb0dcc1ab833b00fa0f04150889f11060bb40b2826907890c76031816f00fe007c4f482df00421e343cf8a710cc20c74388873318260e841958c2512d625bc49b88050eb219941f7431d8f3e007c33089e902de)) (q (ReplayFast.packedGroup 6 0x3e43d390db1fbd0abe0ec82618a3a0cf20e9c1d3177d037e0ae8e7f01bd07660ec8a61083a29fc0108a830d9615dc1e885f3055e196429f8a3f018e0ce435282011552191c4a7826115090f4620e8a7f00422a0c1148a3f06721a942bb802115060804105815d110a3a345548a85018e253c130c3a10fe908a637183d083b33424530414581ba0d1a08cc28700422a0c53789a102f633bc29b40b984c23e6c3fc40a181722a1c32180211506028408c8a7f0d9605143ec8a850f4a29447a984da828b2a1c5808a1d09b5046605c8a870c86028459940b9828a008454180b914fe0764537860d0e361b2c114865f0232298431b876f129e25544a68cc31e1a238c5c18bd9126e24845b989850eb61d7c21386b31c523fac001828711aa10ec0058e990ff22d542928f2b094613a221dc427134216ac29581e112fd046608c8658828b02e453f81d914de18340a2876900422a0c365871b0ede255466188e312421d6c0748b04817308a4542802115060764537814501421834143843b0ed202e42d284eb14c116960ae822521f913ae5868ccb084203a481586be81731da40a2828700422a0c0ec8a6f0142183451f86d105be256c4aa894d17762dcc6e28c7714a22a044e4805b02ba19e433e8a61161a332c21080e90d8e084464d824106420114100834702562b8405c443b850e183440f894d16e6371460e422980422a0c14387730f120a1c0108a8303b229bc050860d1342253c4a68bb316e6371463b87bf00b2294454082f313921dac0ae8a61190210ea0ecc60d006e18fc31e863b150e08a44a68b731b8a31dc5288a8105e607643b54229850e0084541877112b62adc11484ea8a030bcc46e834d90260e1a0a2c575078e06e43218db909ae008454180a10c1a0a1c0a286d10d960d3451f414580422a0c5438771129a2dcc63b86f71501028626f8145059a06e40508ff8828b05142808a870c861cec540881900b615d2280c5010aeb01f4528450180422a0c388860d0a023f0c14390268a03016c0a2c02115060cbc3e385011fbe2a1c2d287cd09be15d44a68b7305e6078c0a28749014206cc0db91fb0d3a323c193457580422a0c3b8895b0d9228fc28fcd330df514063e38a870e2218343dd89771746058a275c02115061b443658a3f0e4e29fa23dc5011199104690a89d487eb0b340dc84df00250f86397856c879b0acc2b6408589d61daa039c27904e601cc009847b1e720212114ca7f045228fa1b0c70b07e90d364118a7e864b108435a8a7e856b05c422a428780420cbc54142458c861f920aacf3304861acc0f084051f39034606380d101ae28ac530815d02a9080e1bf8387075628620f1c2f3058e0b2c211837f10260c9a0a2c71105e6183426f87bb178e05143a482c7084643b4409837e828b137c115873712c20c9a054c7d905760f3405d87d30e7e190a03ec02115060d24174838b02c6253c4aa8bd9015e248461c8a8504060ed41dc8b09076e2a1c054807d05761f648548a8119ba1f4c5378643028a1cfc16f8a7f19a62b6c21381e10ff101f6174838b0692080c0f183b707720084541832f02c6253c5ec83051872255c48980af134229f412283e105be0b741438a3f00fa29bc15a843f07fe204215ac9a10ce63fec0ba81a7064a233447f851f0bbd0916174838b0692080c5848a87048a02a60108a830da202a451f428787c20b74143424582c6253c53e81e304060d245848a87076e0ee40108a8317b230e4100832f05d20e2c1828959100a255449b889513420fbc0b681cd048a28fc4b3843f0eb20ad41388a7e856b0ba44b3832f07160c1438983350e3a20bc43e8575123109161f781cd145605b44d0823704fa29fc148843f0eb20cd4122886506990a1e53e89a10569078e0b1894f00422a0c5ec8c3904020cbc1c58959100a3a7414383ef05be078a15ace730ce10a1e10183e100422a0c19782e90716058c4a78bd9060a05b40578a8506922c245438afb057629f41db83b9187208044ac880512aa24dc4d08287147e259c35086a5087e1b5420e875914fe298438e8574850f058c4a780af150a0d241018b09150e2bec15d8a7d039a28ac0de875d00422a0c19782e907162f6418280c7129a261419f83ff1a9e29bc074807d0a95080e0108a8302c6253c5ec8c39040225644028df103c728fc37186a082c700845568a82828b0d245848a870cbe0e2c174802115060cbc4d0814512b61d343689063129e25645428bd9100a30e44b383ef0576080c0b68a8115f613fc3818bb10c3e29820a2c34916122a1c1c582e900422a0c19789a1147e02a43b88b9f0f4a253c4ac8a8517b2201461c83ef057605b45408afb0e06069c5d8907914c103663ac829109420ac2054c02115061b2c53f8d0904fa29843a18a2a80fb15043068a5107160084541832f14fa27a455682b50c2e253c4aa895917b2225449b880500fa0ed41db84110faa1c4405483ef039a198c3328a2b1eb23cac3658a3f04fa29fa054ca51076e0084541832f05d20e2c53e8aad129e2f6418280c712ae244c5c182b505be0b741f08a3f0152058c769881114c20cfc025857f1e8d02a64d0843f0562129c339407d80422a0c19782e907160c1461c86db05160f9c76282d700fa220c06c80a91d2a0d843cc828681b30cec4288357105a0ba40108a831342) (ReplayFast.packedGroup 6 0x3d4c48841d9811229f44d08a6f0a8e1d540e2852a80e701cc03e825114a102865408a8500fa29441c480a103b209465c782f300e907661c480738df21bdc03e8a511a8601cc59140858e02076454080a907420084541807d14a20cbc0b1894f17b202120f2c2ed078107663cf8021150602241fd8bbc838f011453f41bf8d661adc349842883431c0c150417b8e3a161a054c0a902b9057e03986f6823302a4540881900422a0c044834f09e602a45408119150e3c0462b808914fa2dcc4c28c6f06ce152c53f83b501d234b208cc07d14a21da429681f503e60f2c0bd41158bfe0a6a054c115015201f4528827b13ba1ce437c411581520ed45438575022a2a140b1894d16e62c646cd41158aea2f4404480210fc502a62ba81150152007417c89c904f6350c8fd873b171e05fc8898411083e1a9410480ad064d0456054807d14a227246a191fb02fe3f2c00c40f982fe0062054c0450a3a00740448a7d00422a0c54380a9076a03e45428fdf050e1dcc4a6895916e620143df8f01187a29446db853281f302a41da80211506022454380f90ee625345b98985003a2f2c279834f1e02151c3e184210e22319a07cc0211506022400e832905ea08c45e58323142213cc1a78f0101d21b241aa40a9803a0bd4696823101d20c7c19480f9150a02a452889c904f6057a07cc021150602245e584f3069e3c045af40a9865200840798a8280ff06cc03f4045808a022426187fb014202a403e8a5105e60c9c0db89731eee1b1a054c0a9061e08ac11880a100fa29441808270815302840108a83050e01142618a6f0c1a01f452882f3064203a46658b6d14c102861e58574808b15d40448a7d00422a0c4d08ca105e60f2c86d8b1b0e7a004c0c880b514de011482a8327065203a40d780f7164628ac1c487e5039a322465b84950ee613cc4a6895712b226145e988051fce312c3bf404580422a0c58d822b147e1b441798ca10e7a004c1e591050462084c0d7832106521ddc4aa8bbb126e1a2435d82110e22008454186d11e56326c271804504a102260108a830142022403e8a51022a02a41798b1b079610e48708c348153045407c8021150607641978771129e2f6403e8a510112147405082f3079602a454283a10232074c5158cb30ec2079208ac0f900422a0c0ec832f0ee2255c5e98955124201f452880890a3a028454381a114fe1c6c08a81bf038e06f45158cb3242d068604480a1159610dc24e86d518c9045608a80890ad62a1c13080f900422a0c0ec832f0ee22554490893700fa2944050865f13421c6c0df8a2b03421ac4210855909e6309c8ee85bb09461a1c2c084e3051906860108a830142022407c807d14a20cbc3b8895512422a1c38d81c70eb61d8c0d08b76838f15ac17987410abe156c210849d0d6e2e6c58141bf8ad60bcc5df80fb093a1d042af8b9b084221dc1934115811215ac0108a8300fa29441798a8701f207641978771129a2dcc4aa8921129e2f642a080a10cbe39743af876318b604540df81c70d3628ac1da80fb064e20d42af82110649045607c8021150607641978771129a2dcc543894f17b239743af8c5b0ec60e7c4ac880512aa248404485410142197c1f483ef077e0b7c51f811514fe0f84661426181f2008454181d9065e1dc44a78bb30a3a0cf47a841a181f2008454181d9065e1dc44ab8bd30112147407480fb145632cc1ed874282f7080c193415fa226432a08cc0211506076451f833912b6147426387011502197c3a68a5112aa248407c80890142268453f8119150e2c6c3888b8f1fa2057c10883890d661d6c5dc415f8796350c69841198672256c4a68b7312aa24dc4a78bb30f121c3438d870b19de1ef43dd8c5b06a23caa07cc0890142008454186d10d9628fc08a8a7e811303e4542808900422a0c0ec8a6f02f62684197807d0ee629444a7894d12b22e0c5b98985100a3d7c0af811900b617e43ec87b1150e0e247b18f8307ce162c31681950a95057e24a811980422a0c03e8a5101f22a1464482f3065e1dcc4a68b7301121eb43ec8a871f022a043d885fb1a3a10441398281090a237207cc11903b2008454182870ee6253c0bd851d01f21b443658a3f14fe09f40f28a2a82330224143802115060764537877312b220141d1894d16e6253c5d9879f150e3f7c62f8c5b023103e65e28089050e008454181d914de1dcc4ac88050746253c5c18f5f02f61474050865f13421e945288b1b171e06443f081e5102e2eaa068c1a10346398a044c0d101122a140ec828704c103460448a8500422a0c0ec8a6f050e1dcc4a78bb311b6102c5589052811307640108a8314de0224143877312aa24844a78b83129a0ed428e89a10fb22a1c1de83bf16120bcc07c85bb0bf634742fc87a90d0619fc46d8c6b07260a147978d7502be0dfc20580d1196628645e38d27052e1a9c55f89bf0d92341c51f823d042a29fa07cc0890fb22a1c58482870f620e241d48c89075629bc07c82af0daa408a157c49500422a0c3b98959100a25544908937129e028453f871b1e660abc16f82151e560fbc27181bd0d0e2f645c181d9134216145158bc320ce1772157ca3f0836412a07cc6c9204502260108a83065e03e454282af011234741d48574811303e404442af81f21eb454240f987421e7c0108a830ee6253c5d980a1055e))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc08a876b0a123424088405596c6463200bc79f002a223c02a80170f3e02c401091490c2623bc2df879319bd01fe4bb897b157a244c7dc861a80ab015400bcd09002b005c00a80e4802f005c00a859c802f005c08781691a71005e05481170f3e0dd411782f3128201fc00a801680ff1f5c1e587d1024a01fc51041258fae436a08cc7330625045e054879f06ea005411782f312821b0c2f6876b0ef61b4c6988323017e101c2008ed68153005411783e5022e24a405440159c3e051c3cf8375002a08bc3d5865d0ef20bcc08c876b128234fc05f4119828e1e7c1ba80150232313c11781250f5619743bc834105e60c8448d869e82330d04117802105e612341158c5107c641541da80e9016216b408c8a5e828f043c0b4822f00421e341a082f30eda0e8466c83fb14c61e9c4b48abd028e02241e584990642411452f414799b21ed443c412585e6008405887930f3e0dd421a86050cba387c370894113d2194c31b918d12f625f44898805024a051c4cc8a6714ca297c95a87c1144e03a42c88b4518e5051e4bd891312ea22cc4bb8abd182e14a401087930b7a165c2c985210cd204d4234840b09c64ad43ab857d08a21382092c793231a25d44598977157a305c3cf837515122a2c53189a514e200f42bc92b51de20bb417582e3084a177208cc169021e147417986d30c16005a078c2e9027e20ac4fa40df838a0efc1f440bb804a009c18540a98fae02ea04ac09d14b102260588aa280fb11c423684ae80e7347c06f402180e6002c04a8a8502c6253c5ec80211506022403e8a51065e1d7c3f191230f5a0e24644830309662ac2022c6fd0df2136446e400b8f6a01f404a807300161b9c42a879d038e01cc3ae802115061b2c0228a3f01520b543718a6118e21a7a054c095150a058c4a78bd900422a0c03e8a51065e01cc3af89a10b761ec41c48c8906060c1424a817505220a82022c095150a058c4ac880512ae244c4aa8921126e253c5ec80211506022453e807d14a20cbc039875f0eb626844b382df008a1ec42dd80a1073e0a84273817b1e55028616f86cb11e20fbc0cb81cb087e0d12022c38919120fbc24a81cb0541002e540804514fe02a40058a3f00422a0c0b1895512421b3c394894f17b201cc3af89670f6a25644028937011229f403e8a51065e26843898adb05be3cac108814705e60f2c2728721064e065c50c903e8017011453f802115061b2c11b8a81008a29fc04a8a8502c62554490894f17b22e0c0108a8300e61d7c3ae808914fa26846698adb0e0a028453080f10e06469c197800b05420bec4338399040e0fcc1818ea10a4103c61088163129e2f640108a8300fa294419780730ebe07841838cb3067e4152050c095150a0084541807d14a20cbc039875f014203c43d883890cce3222078c095047e2a12054c095150a01f452883ab0f620604591409580e61e8405483a100e60a1c0108a83011229f45a0877305222564402895712262554490879f1fbe26cc3c787890eb626843888733171e29fc0c886cb0e1623c404a8c9906ae0cec150889f078a1b6a054c0730f3e3f7c4c083cb00e60084044879f1fbe1f943e8409b8a560bb423d407380422a0c0448a7d00e6058c4a68b73194e026c53f8c5520920dcc5ac837b118a2554490894f124a01f452887b5015227a407887bd076a0bcc08c8a810d2204940ec81e30d9626ba0f1c21b03d2003c62141d9846e1b3c1a3921f135d04960108a8301f641a41938a3f04221b3c4d7411985e61dac24e87ff1392078c3a440f1811201cc05487b513d2026c53f807d14a21c443928a810df209ec57140a9813629fc0108a83198601ca04dc163129a26145b9807d14a201cc3da8089015227a43dd8711196e13cc04d8421206502a608c807d14a20bcc1da80a9145603ec69686e4815315040398119077a0084541808914fa058c4a68b73194e255c4898bd3129e2f6419789a1039a2f741bd8373107202a46188125072603c2054c07d14a202a45304125986212c4078839d20cd04660448a7d00e6058c4a68b73194e2564402895717a601f45288bf30f7e1ef45ab8a6f0c1a1c440928a2b0152022453e80211506268408c8a60824b03ec092849d1a5a4374633412581f60bcc5048561087a437470a83271a5a049418b81531cd5046619786db039a30c46cb83ed01d20e74155859f08ba077c24e40a9996e028608c815c810b073485a8db3071219446af4073950e01cc0e3400b801a002c1978e5d07263a8430f4073810a2a140108a8300fa29441978a8700e61a443658ab70e261c0c4a78955124a24846698adb042202842299070814301f452889a105ce0bac17683cb064e080c12f86f309820fe43e7847280e70214543807d14a20f2c050802115060cbc55b8959100a255449086cb15022a144d0807303b21c445c7819101520b9c3b182eb05da23c435986b1042214ac7e88a6e81530084541807d14a22a1464484950752253c5ec8a81065e2684181825114c202a468f866684a30a444a78bd91cba133a0ecca851502028403981d90faa02840108a83011229f41978ab7129e2f6418182910d962e7c03e8a51150a322424a8957122626843068e73099d07660108a8300fa29441978ab712b220144ab8913129a26144aa89210d961d8c3b282eb05da23c458d860d03b2) (q (ReplayFast.packedGroup 6 0xb41e580e520aa049e07d80c481bb005455082f3005a0f2c072905506521a4407481df136a002c04b833f146a040c3f28ab70a2a253c4ab8a6b124a2f4c27b86f30e0a312c83882ed00f902761e582f3005a0234045809d036e06bc28080f716361d5c1c0811101ca415478d8ff7018a440c36b825708921a9a062c015068d02761e582f3064e027458d8b43036613c204ec01505e60f2c1908329064e08445508a9d0e22027434482231a5a292454b86cf220e453a04ec2f307960c9c78d86bb1a7d025e04b8b93005a1e2a04bc0150eb602740108fdf012e1e3455080c50e222e3c39983cf152e1b2c1798b07013a3f7c04b80c5171e0f3c06e82f3035e0e042098126828f03dc02941278d4a02747ef809701ba007414f820f0d3e043e126825281bb02747ef80c50e66025c5c783cf0e7603748fd810f11920c9c19082350233093c125410f813a025c7ef80c5171e0f3c06e91fb007d037604e809711923f7c0628b8f035e054c04e8fdf018a1ce404b8b8f079e211c7e48cc08197057c37c40c5813a025c7ef8b1b013a025c37c82790dee3f7c32184d71222066c1e780bd802a1f4412287d4813b00b44db809d021e056413d86f9013a00b44db810f02b223240ab8151017a211c2d792291f6201bc0098b9713a10276087802d136e232406e811907020e143d78273113a2c8406280cb0139031644e81b9036a16e491380c4819700b44db88c902321ebc44e80cb1641046601689b701ba272401689b711920464483880b0846004c0dc81b708c5046608c80cb8f12032a08cc0dd005a26dc4648423023222740a380c50ba20dbc1e48126828f00b44db80dd0232108c01f8013013a202a08ccae523f6121c5cd40dd805a26dc46480dd090e1bd438c40dd805a26dc06e85b9108e227206ec02d136e23241408b1d0b6e321c83a83f51b2a0e0205ec5a70dee00b44db80dd02b2169c0ab91c3005a26dc06e81590b4e054426e80bc81bb169c0168847136d0276087802d136e02740ac85a715c9027601689b71392005401689b7021e23242dd8aa1113a046424385b90c1a18d45478be3146a067406e809c823300b41be89b6821f00b44db810f0232007401689b711f6051c0dc81b705e6118a0a3c8fb005a26dc5e0814b14410466244811911f6473c5f24119805a26dc087c15702a2145c2448281239e01bc23b8012817b251425980b1850201ba04ec01514d62a84063875d16aa026600a832f154101fe3c9859a80af031c3d8853502b5007e69d8020802b051c00a809d003e15c432e800900fe147402b80bd02d2058c087405780ae007a03fcde1003e00542b8865d057e01fc36f894680ff16746ab401f9dce37840a38015013a007c05e80210f360ba40bd876d023202c44f480991b8a16f44bd807f12262d84141861a8233378400f80bd02320d045d687d7032d046608c8169021e1f5c00a809d017a18dc0a3802102f6053c3618acf076a0ba45ce8519007a22a208cc17b017a008400a8637013a0ba40a38a65144e28ec1c58db3115622a460b803d0b3a2d4a00fc01f004200b4188835c8133297c513838b03c1007e2c68015013a37840bd81470eda3bac00f85bb0b7a0fec04c8a27071607846278088803f37840a38eeb0b1a1b640bd8015013a1db400f8a5f18b2289c1c581cd03c219b4044891707a646f200fceeb1bc2007c08781470b1a18dc00a809d0f360ba40bd81190fae02c44f4894b18160eec4c6874a82333bac6f0858d0c6e005404e86d9175a31fc08c82e91bae28a208cc01f021e163431b817b07aa005404e82e90eda31fc4768c0b2012078c455890f0f662e747198c7b01120edc08c843f0e0a28c20f1c38b05d2305c44585211c1a0c0a0f0c795077638020e3c02d0015065e0a38015013a043c1fd8169072233a44b78805003e34dc630401f828e05a400a809d19d225b4489817b144e073400f866c815702ac5c7417b828e065c00a809d0012005404e81470716065c0bd8105038e290419b81e11bc21b4c00a923514c6386461041e1828e065c0bd81c714e2005404e802d001613f40828a891bc216744758a8b1d9a221a0e3c015013a1db40a381971482071c544812501120784340810e83c3071c0cb814714821db400a809d1512049404487d71c75071e0cb817b020a051c5208015013a05cc0588df31156222c6f088ea832f387c0a38197038e043c3eb8bac838f05a48538a62832f0c4400a809d01621e540a383bb226625dc445817b020a429c4754125824a37ca0bdc147145a0d0c0a38ee5145903ae34881cd0c1e0e2c6d981a5115622bc55e8cab12263ccc3828fb91d7203aa0b1c7d71c1e051e66c839b06b9049638d90f8822708b401b411183ea192a054c4df09a61a1a04fc27306fe0e0c464828115aa100c08940159a02005200bc213143201a40bf898e802b00544c5809f002e0f2c1cd801505e6045430381110152045c591844f0302006208bc18d076504466a1827b1669027e00b83cb189e044404f898b0029044600a82f316b6005c1e582f30152044419387cb03f62e140bf844f0031044600b8c4f0796005417980e520aa0d0c67f811119c6040a088cf1b036e2c6a072c1f9069a07ea054c01707360f2c00a82f31a5a08c482d905520fa095428090db03ea0b6200bc01505e62d6c00b810f002a) (ReplayFast.packedGroup 6 0x20f40778e810b2e16543cb849708e909b621488bd1182101410c800280e7193c2b2806500e61f541368910867b12743ff89231a850cee34f86a50dc624fa19bc21103710cce27b8f3f1f2d0c961749256862f08c43ed431389421d6201bc03703a500d6307803483f707ec1fb40a98baa02a2090c4d702410c4657d91ba8197272406542338f2e08ca187c58d0c0500662c680188037163400d42f98b1a146a17ac58d09210b8e2c6848a85b3163424940218b6600820acc15900410b2e2f8802082a30544010415782ae0082162c5a900410b0e2f58020857b11f401042af8bde0082155c64900410a6e31c8020852f18d4010428d8c660082143c5e700410a0e2f2802084ff178c010427b8bc20082138c487004109be322802084d711e401042618912008212cc4810041095e44e802084ab144401042538a160082127c79f012e35aa0e0c79f012e309201ac5bd0381009601280348047008c2e9424d817611fa06cc7930aa5009e01380d884971e44335413b82760252090c585024106c691b81b0848f1e4c407424585e61f9a11fc50d088d07fe0ff811e846713dc2bc422f804a1af2076c15d0695000600080ec82531e4c09442298f261f02014c0290bb9063e2a0818e834f009c0d342278afe17da0a4c5090291045617c8114807700ec08b42238fb22c02109c4cd02b5080e19780e683fb0cbc04441fb9e3a052a0fccaa7020507be197815e83d30ccc24e835283b3012c36e81d883c716c401041e18b6a00820ecc22b05ee306c12c8fa71a5d071607d8333093a2efc1a98037044e07bc0e282c5059a053420186fe838b03ec19f832283731b2c359419381ce057c3668192836f03ec0f741b5812e047c6618a96802b00540ec41b3802a3a5a0a2c015028906c600a82bc8353005438b419d802a1d1a096c0150259013e00a804e833700543424193802a064a0cbc015243905f600a817c831300548ac417b802a45c20b5c01522d905a600a912282c700542834161802a1f7a0afc015148d056e00a8a8c82a700544d8414f802a1f8a0a5c0151535047e00a8aa0823b00543f24117802a29da081c01514d103e600a8a3281cf005454a40e5994e0d7c1ab40dd89ea173c3d38cd712d2258c0e681c5182e2af45b9810d0a46152c74c835f0b5502a61d2802d8396335a005c015005a2a8452c89e500161344674400b802a00b40058a7709fa1d1c04b8aa113ca164a015c01519562e8c3b88192802f0f2c179802b064e005c0fd824716460b0c088876b0d4a1004061401785e60f2c0158327002e07e416183770425005e01580a9002e0bcc1e583270d7608cc05e4017802a00ac17983cb015240ac1c3817f07120c841948327002e00b422780f9003608d4061808f0596419458d87e50cee196406e40a985e60f2c1c3817f071200ac1908329002e025c05483b3045200b404e8773129e2ecc67087a681530bcc1e58387005a039422780f90151037606e809c81cb0bcc1e5802b1a5a02a618086a080570f2c179802d00560d341bf402b802a0bcc01683cb005602a41638ce5058603941c0838920aa0ca458d860d04d603a400b87b5012e1f9433b86790c7a039c19f85d1229a15542a2864d0ee6253c4a68bb3130a1e9c2a5858e81cf0054194802d018a4494287914d01bb025c3b9894f176603743d340e5805a0bcc1e5802b01520b1c58d80e520621fea072c02b005a28640c091e7026a0bcc1e580a90586415419482c719ca2c6c306801700161ed404b86790c7a143c879864d013a1dcc4a788b30b2e037626381608153084c13f8069143100ae1e582f3005a02a413a802a8153444c07c402b8056190c58d826f05e600b41e580e520aa037407b811d023e02a400940dd8056190c0488b1b03ea09bc00b80e71e36037428a810281cf0054179802d0796039482a83471eee02d463486d70fce095c08b844d08a206a206ec015012e4534016870103622ef2015c015002e00ac073409d802a254a015c01505e600b41e580e520aa0ca4074800b012e1834488802b14ee27946128969157a2c52015c02d0016025c3b9894d130a2c543308bbc802f00541e582f3005a002c550809d01ba2c6c00b80f904ea07e43218911064e2a3c53c80e902d63ee200bc3cb05e6005c19387ef05e60f2c00b8327013a00b401582c306fe05fc00d80c3196d00ae1e580dd0179005e1e582f3005a005c00a80e901ba2c6c306809d15420f2c179802d011e1404161826b20aa0ca40a5802b23ce28640358181091e053c53c8e871996047c2878a6a829f0054550802d001618f42ab80fb151e376c51a8a6b01aa42ba0a5c02d0796023c280826b0766005406e8ce5005a0f2c047850105864154194826b01d22c6c3068aa100d606240c6848f029e449407d811f0a1e052a0a7c01501d21834550802d146a15540a78a8f0ff62f8c07f85571bb60fea0a7c0150c1a2a8433c863d0a8a052e53c8ccb14d5037604e83cb05e603740a5814f1ef2084a0a7c02d143201a40bf8d21048d052e00a871115420f2c17983270642084450283290e7a2a5c7b481fe81bb02741e582f3005a03e40fc80dd064d03e61bf80f9070d037600a82f3005a0f2c0729055013a3ddc54b8711153a097c13782c70026137c86d80dd0296040c08f811d0fca02a6054811703fa0064591414b85e6))) (q (q (ReplayFast.packedGroup 6 0x6a6366815f0ed6303424e4113813a00142b581b302be00bc08f8169011207a40898101002606a40e141138aba0c9c2af8113093907a63b482e705e60d4c04a8bdf01f106a60418cb681670e2c059402f800a027408f81690112052c1da819706f202540d4802f01ce3f344bb888b02d607a41c580b301f100be3638def18ce3adc01741c3800a15ac0b581b38dc6303424e855d1a7e03fa0d4c169032e02541da8089084210dc21780e7029a32b47e686c90d9a1d4c4bb897d02be32ac4028c0d07162f3c07f83e70422445a0b4c065215104de0ac802081071da424e827523ca3acc07d808281d702bc3b340e189ee1e441dd87c512ea22cc119832281070884062406d84fe0a1c037402b89ee2df441586990dda1bac2b3836a800b0014044806d013a047c015814b05aa10740738691038e057c076811709fa020c2bf853b018e038419580eb029a07d43b5852f255903ae00e815d0ed60bcc04a838b0649020e0e3811709fa0674073815f0d9a1c4c348879702b603e40e688070842109c041801d155e376c107829f08d21ec42dd8136810703e408b80e702be1b3438981c702a6053404180a901d60252041c14d01f2045c073815f0d9a1c4c0e38153197a051429e80c50bfa03ac7d180950106096a0a2c14d028a4742076c41d0a12159465e898901da031411f87ea81db1594662842f01d9059e3d889030a7900ae00280890056071c0a5806d01ce1c14381815b020606a448e87970d2213dc415892710a6218441488d90b7a1c4c0a988710a4605a430a861103660034007847107e6166437986b902ce0ab411e41b382a6103c45c80d700c105a627b87970b261034238840f02ce1fc209bc5931dc219b2036c0050112027408f80699a0e1b5407281c70d42070c036814d03ee105c20a8069041d01b60e3876b00da07cc63283170d822bac06287c9202901b6107815d00da01a6034830f2159039636b8c0d104608ac48f869f0e7a0ff45758065029a00fc1934005836604dc072810302961e443da8005012a027408f816904ca02d41a842658daa1a8434f893f038612cc3d4830f00d2060410781f70709001600281b3826e1ed436b809d023e1a7c0a781c2833f08ac452413781ca00ac1558137033e027408f419f8f6a053c0d64137812a00ac072819f055608dc0a580e70d2206cc081879102b6054c46183bb12ee25d44be8b7d1056225440284fb07160d8c1b2826305120994381840507821bc409b886b07d6187410d875306b10aae0a580e7068a040a0cfc0e701ca040c0a5802b02b6001404a819f055602d20d6c7ab0f5a0abc644419f822e06748df419386ae0682086c6d71afd039604e811f0f6a052c072815b02a602541c5810d0b76347c16182850c261c0c0d6410d8f6a05a2021c49506aa395a016c34b004100ae04e802d023e0d7408f802d00561d9417480430129022e2dd8c0b0c260b2c0454043820603e4044815b0086302c0ce8613016b095465b40438b7605a2016c0430c1a00b40e3815b005603e40e6876305ce0d3408185bd05d23cdc04a88d911c22e0c1e58b1b166e212448680b50e2230c433980e701d21d445824043805a010c2848d148087071c0ad802b008603e2016c1c7005603e40ad819d005a010e08180d5008500b60ad875f01f2067401682e7021a1dac054c15d0a5a00740f98209018a067a016c1c7039a047c2df8cd70722064a015c75f02b6052c0a9802b020602a40e3834d033a0d7c08f80170e1216fc04a800b05e20bbc1c8802d00f90d7e173810d03eb071c1e5876b02ba14b408a81f303ea1ec41938387075603dc00c434d8a120ba41a640a98056040c173905b0056040c054835d81ca0436174809481cb053c5e840a9822e04140ad802b020602240b187650ebe052c0a9811f0e121c1c05482a101ca258c1748f51012a16fc1a140398daa00e2015c2e702b6043401585bd003d0d3665b8094805702740158089021a052c1ae870506990d763b282e702b612842528521170624343348613003d0d5612f8c8906fd0d361aa811f0eca1d7c17482eb05da0254044815b029e05a47c087ad12ee25d46448c1711660d341574355823e022417383b5077641a404a80fb064e053c0b487ad075232243478d708327005c04a402b82b6071c2de810d0eca0b9c3af814b05d20bac1768095079603ec83480b51c2a0c9c0af80e70652084438287030d9a064c015891d11e62e0c1a6d1a70a460094290410d869a067408b815b0296054c804810d03431c140d0410d833a045c0ad900905da0bac0a5815307321c141aa40e596e60434072435585da0bac08f819d022e1d7c0ad815306aa071c1a843558eca1d7c2de807d0b2623cc60b8abd1dfe14821a8c19d022e056c044816918ee0d3e2dd8460869b067408b875f02b61e7c17480950742037400b80888697094c758853d082e417c0ac4347955e0562045c2af00dd01c6045811100e10d160ad82ab8c2613dc4d3426f855609bc009404389ee16f40218c8a8687094c65b41ad87761e440d6890d12ea1f0c395872d0cdd06b6174889511660d8c74a81ad04ca140c2b343238f2e22cc19184710b250c8e45988cd081a0bbc2b3419f833e02fc19140b589863a7c3ea8e7d016a004a1a0ca79023e2c3453543098daa0c22077c4bb09fa10ac45e88c1118a) (ReplayFast.packedGroup 6 0x67a08dc6e508b608c40538d2c822b0a34141825503c503b64ad82df19ee44e4066c955129a18a449b8b7306263cac62d87848153440457140a7824e0c7a042cb691fb901ce1bd80cf0809015e12b8136805f00bc02b841d1a12001460c86a506760b5437c8b8f0e761f2405680730ed20c7c19380f7018901ce02b81c7005e046c002841d06761be45c78c1905aa3424352873b015a1f24100871102be0cac0c880a9012a1e6c1c58073022e13f40ce82df0e9e11a458780e70ed632f40b3814d041e16ec1f882850b2623cc47a88f9111632ac49b88051e4e0c2c358821511e20c4c21380cc80af046c02b814f1831015e002802f814e1ed408d832f00ae1074684802f0d4a0b5419d8b0f04021be43b88711171e253c4aa895903222f6449b8bbb100a45cc61c8a5514a628e416f8f2b0482139410b87210fd100be68482d501da046c19780a7038e015c08a82d515f6342420e8773129e25544ab895917b224dc4908913100a45cc01782e9071630e418280c70a7615fc0fd8939010a1b2c56d869120e21c147cd8505014100be57d8a5514ae293c01787130d9607cc17582ed1e6603c208acafb1a120cbc91a8a5315162a241c5821320c641c406384fd029229c202bc0a7065e2f4420e8d0900ae064c0d486a505aa0cec5c787c9015a02a6179908080af107419780570ed2142458786470afe02a202bc0a705aa34245e8832f047a347c3d4805705e607d408a4057829206ac1738056847b342420e87b1180214f41d5857f028b414481d81448353272472c815d1a3e06a20f2c2eb03c906a63d883891912107c29e80c70351029e684811b065e04b40a78c1917a20b54898810923d629543659139014e1eaa039c509197a159403983af14022e3a11ac79b027e2422119c3b71ca9089e12f8780843b079c1218011080a0b7c496865706261c3a050c4050732028443141f3839617045fe412185ee1daa006c00d07f2153a08dc5f50aee0874442815d083a14fc8a88233044e4ab4037852d09de07cc32d811b02422e6a119c5770bea107429f888502ba17a482841d9867e0762116c4ab191108961dd8a4e84470f240dd42099f761e4c5bb8a7283ef1e6c62641c396d2070a0f8ca910776294a042ca8914aa290c0428a2e822b347c08a8245058208d20f4ca5305fe230a0e1c1c314ea077681a8a4e83873eec7ee91988357193c160892312220d6c0d541b38f26184c1b641a98d3e1a9436482010b41065e13881e2832709e457341598a9207c41e041518412089420c414ba39e211c00982570536078a043c2710502211c04341258e460772031c73500c503360a98357009e0334150411189fa16f4731852301d20da2070c04b0dc64132047c06f02a20082043c06d04ae01de138829703c5019612c81e280c709c437b404d8d9a1b2c0af403384f6094c32c402f812a293c27e90708057005c52d401d812e047c54b809917410016002809d023e00ac081801d11ee221200ec005013a047c01581031a12039c2fa87b117620224020815f0d9a0b7c0178117110a1da40ae8253003a250c09284e3012a3224054841f0cb615ec29f812105b100be2fa85090ac60a5465e850f028900ae002809d023e052c382802f022e13d4015804d00660224031819700ca0252031c005013a047c0a58705005e045c27a802b009a00cc044860500c60a0c3d88065012a32241d48071883613bc25a82bd06760bcc1c3815702b2004c8c8822d05ca0b3a032c0e70e261a440c94063800a027408f814b0e0a00bc08b84f500560134019808901ce1c4c34886231e8a269c4ba82e7116601943d880631b5a0252031cc89083613bc25a82d9003a018c371808080cb1e440a985bb0bf203842068095026a32241c040338296039c3488153038e00cc5c8822300ce1f6403287970b761d143e982a307160ba4306882b078623cc1dc840d08de164a026c005013a047c017802b06121b546838f9f0d42106c2098421029a0134038807704ae1daa03bc309012a022408b83bb010d01c6606816a809b053465b819719121ec41c08071050617ec00c80c28057027408f808f005601dc6ce86d51a0e013411886a10836104c088814d0352025465b8c8901860e120d4c34902d501de01580890082052c017809d023e0014073860503521e44276811709ea025402d80770b760a0c33b86231e8a25dc4ba8abd1166164c234880109c101de04a86910f2213d438281530f62322420d8c9d08d209ac3118f45134e25d417582ed116624942c9859b0de6171c0d0884b10f6050c03b82668353052c073869100560224020802f0327045c27a92a1118503c61cc81a0805712dc017811709ea052c3818705013a047c0028153038e00cc5c8864100ce1f643e983090f2e16ec1da80e705d20e2c0158691112e03c474a83630272098c0c9404d81ca1b5c0cf402f800a00bc219804d011b15ac0d9404d800a027408f802f086618ec047808d09da15ac3a0855901f6127412a804d003a117c232878708361b543ec82f52251044e6968408805f052c381809d023e00140178113084205a40448041029610dc21780e7035210dc07384210cbe1b24371815f011221146558935124225e43c882df18b632b46a28759077e12f43c241a9829a0224350869f083606a465683bb012a32dc6448d610939)) (q (ReplayFast.packedGroup 6 0xef400140858f262a4c52186d101d901fe00380b505e6017c017803700e30cbc0388a6d153e2a645d48a3709ee1a443cb86cb23ba309c83886ef0b860bac17683f3005101c611b854122621e4c0388ab70d962ddc4aa8cf7077e0ef44908003118206fc3fc800f03da10a435840718f26299454989a9145e13dc56b80d5129a2d545b985c718b6092c0d0403785e641a41e3803680bf1b5421b8c650dc9001e01780070652017c035808500e20224081809501ce266c1dd871b0f7a25dc445816b0dc602cc60686a10d3e03e410684130b0a012c811912501b604ba038c32f000d01ae197800480bf001c049832b03dd001e017805f0112040c08b84f500d602541dd8005010a039c38d88c312ee25d44be888b100a01c41c582e9000e237c6d68e49051605041214071812a059c1c481c302d501ae017805f0206045c27a808902a6197c3cf806b0dce065402280930c46039c0af804d047e1c6c4a882df12ee25d44a1888b195622cc2508f33024613a425b84b90e9201fc09a842280d7001402fc65f005e01ac4dc8a6d14f61dcc4a78955129a25645ec8937130a201402f8a5d00e2021454c86cb019a2d340908a4b05be042c07a821b1e560c4c0d5829309d20edc18e41218dc61a841008c3682171c7c3b9894d130a2d343658959100a25545dd894f17060b7c07a821b06ae2164090838d07de0a440e7824906e2042c35788028243083c15040cd94ba1dcc4a78bd9170626e432f879f02ce0e2407e8e5d0606080435086a50dc6102c5258c7d1c86083c2c0408582420332038c06b00be29740178a6d14f61dcc4a6898512aa248432689b90cbe2a7c57d807117522a6434886cb15b641c445f8f330e0a0bbc1788085080a0b5c16f8f9c80e301ac02f802f14da29ec3548afb153e29743b98959100a25545dd894f17b226e407e907909fe0e2c34c8c23060a1e0c11980cf03b20e642028a4b101221ac36882df008e087a02fc02f00d629b453d8773129a26144aa8921126e253c5ec864d1372197c3cf805f00e21b9c0228a99047e1b2c5a687111e66024c52582df1e560c4c274812391a2234c46b81e512ce1c3a049c6e30a3d01c6536864d14f6017c3b9894d130a2554490894f1372197c54f809317522a64365803d1e662b6c5a6870500e20212049ca9f14da29ec3b98955126e253c5c1864d1372197c36a8cb705f2024c388819914961a7c3688f2b0e0a102c0b68f670245066648f8d23042d024e6e886bf012610c4614405f8ee625344c289551242253c5ec8b831372197c0ca823d153e2ea454c86910d963ccc56d88bf0e0a021416b807120e2017c38181670b160e240688199188a332a091c49f024506663b98959100a197c317819907d20e240b340858ee62564402894d130a255449b894f17060c4c3ac81ab09d23d7c46780d105660d5a038c1eb13720b5c16f805110d60bb4202406b80e201ac4cd808502421dcc4a68b73041230ec311822482431b5468386a10836104c959867b05c50216035899b00e21b9c3cf8167071202140668773129e25345ec889516e630ec09081a88387237c3718dfa83531dcc4a68b73118626545278a55030b1b2c0fd41218e361ee42338a54819b0a0c0fa81670daa341c35090ad08264acc0c2814d0ed6095c1628c65088a110c3434085805e293415f83bb0dc630345bb825702422992035c0710cbe0bcc0ca8793047e1c443b9894d16e63d143de83b5019a35d4371902300d61bea038c071038601c40428a75149e1c540f9408580e2266c01780850cbe13d43b9894f12aa2534492893712422dcc4df81a918b60d5c1bd88cf10fa231411091311f5e230c8cc919b0d221b2c8388f3303721c1462181eb04cd088611091eb14ae1df446142218e2a3e041da822115e21b4416f8f2b048b0c4c27442218daa0bdc411891f033e325c3b582c70862088405f40859af62da48d940718692197c017808500e2003453a8715019a2da411b871509ee0d2400687930252316c3de87bb076a189c1b98b59042e1dcc539894f12aa1a44365803d124201443594217996e247c64b82f9086202fa066c793007628f43b9836d19ee0b7c0664071810a1e7c11e86050ee6253c4a68b8317b22dcc038875f0f2226b453a8e5d041e059c2678389042d01c611e82831f5e0ed40b383a9191213bc20d807104d612d2042c02f14ce297c12280850479091653387911af626648a58a6503f22adc5bb836d12aa0efc1de862b12420dcc3588f3303ca150c83841f589de106c0fa423f9cb21be468e91a30675011636a8d070d42106c2098c890df6232449f8044801b13dc3c987730c46330c4a7894d161a22cc5b989bf18be1efc62d800c847b059c8d08d06822b0cb4195811484630bcc07d83530e820c9c5cd849c82db12ec25e8b0c81eb0e3c1f7816d02e203d210dc0d1026e0fb20d5c3130355085e1488b40841f12942538c7c83f71dcc4aa89211e6625345b98feb129e2f645c184f5137e316c1bd837303ca273434a840518062c5c253825083eb096425a405183d6086a006c003001a01420f9cb691185046e179811a822b057c0e280f881830a341418255022a008465e876b04c203020d5c1230eb106a63168c5f1b8a31320cac0870506059c0a582591911059e14187b0826f18940ca8cca824f1b5c411845b059a) (ReplayFast.packedGroup 6 0x11600182e90ec60b9c0e3802f14ca07e452683cb008a299c3b5819300ce297c17c8fb901d2014c193832102320312022c003005e0ba452683cb05ce071c56d821120aa0c9c0748fb914be03ec3b580c5093a1b8c606404380d2000c19781c7005e01144d28a631e262a24109877309ee253c4aa895917062f6444a88b3124a24dc4908805002a010c54580cd00b62734345809f00fa064411a8b8f14a62c6c37b81931222207203ec85d0d2a0e642028003038e13dc197879f0cae01f43a180e5060501f61ce80df05420dec16b831280b701a4544802f00060cbc3b9894f124a25544908a63038e2e0c00a804315162564402894d130a3c4c4d287b505ce1d8c91a876b0326016c478806714e20144068813707d1019e24e87ff1392004c38883371fa1014617582e90ec62d3404d83730e421ad45ac8ded00a1016e00181c709ee0e2417e89048087000c0e3802f14c613dc78989a5065e1a4483891550e261c1456d82e7246a0bb417583cb008601f4150923d0de5011600182bb0172000c0e384f70fb2016c03382e90f5a0e240fb8069065e1dcc3a1894f129a2e0c5ec8895119a261400a8b0b06060c1411a81e7019e01141da83b721521f4c30680ed152629d42958ef081db1a4434b8a73080a370473140b980061f6402d82bb00ce0ba43d68389038e07dc034832f0f6a00bc4cc8a6503f2299c3b990710572253c4aa864d0a0a140c5ec8895124205a411a8adb096e02e2066c003038e13dc06640e5839e0a3c10e40df909e000c0e3838907160e743d8814305f616ec235859881b7000c39980e51d79033660180cf0402324429240c19272233434c80f081671174390902c814f083c05984ce80d3000c053806881670e746b640a78612000a022c89506ca04fc1b18bd90ee6256440283e907ce073c152885910f60e6449c8044805309dc1d7855e801316f40e484f70a42183c7dc8eff001216ac10c802880231a4c34a801111721fda04fc68b10422332049c5bd039214843078fd71dfe0024355408d85760012045c56f01f1020660b817880d7305c55e8110803f255c489894d130a253c4598b8314e618242de85210a46183c7eb8fb918f6041c77f80ee801317342ed4003800600bc096814f001201ac0ad8103011a1eb43d58093035a0ea4644879309ee184c0458b2509661eec00f80f9108e02041ff81168127000c0a7806b0b4605aa046c0090006053c388809280d7000c0a7800901261c440e886c9005e0cbc3b88959100a25345b9894f17b22e0c3d585bb0f5a06341c4806b025a023406f81b3118606b48d98995075a01fc14282990c02168c3a4813b054610fc7ac40938f561eb40c686f90dee0a64592806e811b1b9c3cf89a514c63c145448e3d118606145298a7119122c9465b8847093901fe93091a680e317342738f5880d7000c0a786d503a1017e5e4899c80130024002401f869e1eaa004caad12ae2f4c4a68b7312aa2484001812d001244c40a7802f1186007c02f81ad15f630ec0388a5714aa183412a86cb19a610842b080e901f64a8a02fc7930661007e001812d001244c44a68b7311862554490894f124a2f6401789a51516298c7828a89042647840f487050ffa31dc62d8cd30d220ed41df84c506360cbc179837310fa010c79684d50de639741fc81e480132ab4035805f15f6000c096802f129e25345ec8b7303d2329c62d904f06ae01fc004871518ee230c3098995024e007c57882e7067239740d0400980be000c0a7812d2332002452b407f9af646ca004c86d0f560abc165806f021a0022035c05f000601c44bb8ba300d61dca038c12d03d20c4482b81dc80bf000c0a787ab0f5a32242598d06808b0ba41c58cf11871005627b85c72329001e0ab829b0041000e0038003008a001400a805f02d5005606086e3012601fa001c007005e000c0388045002a030415f832f09ee02344dc8a991496297407e8aa90d960b7c1c5879b173e41cc4a7895501ae033c34a869317b2225449b824d080a08d432b8312811b0cbc32f899b011a1b2c38d8ab716ee33dc4aa894d126e2dcc0848a39077a091c16f8f2b119e0912046c10914a90056003804500e2000c2b5802f057e0cbc00a8a9f1532292c52e8ba901fa2aa48aa86cb05be0e2c5cf894f12aa13e427d80d717b224dc189824c802b0cbc57d913123d602343658ab716ee0db44aa83b50c1a248466984210212157c2ac8a3901f61da400a408d95f6466c5218faf06722dd44ad40718006001c01786e300e2030403fc6a1011a160c959842f086634641714071865e2bec093807114da2a7c54c8a5d01fa0e2c838874309ee28dc14681d280e30cbc03f86cb22622bec2a0865f16ee2adc1b69199034625544a6860d0d2224845b981d303721cbc03883cc80ff2bec8cd820300fd02165328743145d01fe8988b6a808b15ac36a84370a25000e0038003008a017e11f8fcb00be2de465b87ff0e91017e04981950ad600643d88d431a3a17ec24e809e803332241d5841b010200648fd4003865e01fc00380b505e6017c32f802f000626e45368a9f1532292c5d484f7156e1b2c16f8955126e24843828f2b19a62b6c25d8421042206ac11885c7184e28da001c2f30a82197c8988793010a2adc3658b7712aa0db467b83b5034624840018211014e0c9a001c1bf1182)))) (q (q (ReplayFast.packedGroup 6 0xc1a0f7c70d0e1603bc158419992b62adc521411d81e6295203bc00700ee004a032c1791a8e064c488405f84aa0192029c11d033100be3b9894f1706017c5d980ef129a2dcc4aa89371c7a29c410986550e1a014c0174115822a00120f6c86f03d72ecc7cb809e8013002408b808d14521edc52f41e997ee247c19f8d231b3105ee0bd8773129a2dcc5fb871117de03020f3c2f3194604041e489a3093906de0db8a6c83bb02840e8c1b714c907363b98b750185072e721808082f705ec04b41c982d215ca0e1d1fb04ad06fe21180130536075407b822282df025c04480f314b9037e05680af12ea22a41cb82e902a6010c2c483bb1186016c1f480df0e6205ba022c045020506de2e28134836b2ecc0e085cf013f028c0578a4c80a302b40578975015a02bc1dd8dc511523b140b1401f803e014200ec01f013d000e001801c82b3007c0ac4185803e06120d6c01f189106a600f83328343000c1a0419b800642ca04cc0030131066600181b48017000c00540178006005a05ec0030179015600f805480b3007c02c4197800633fa012c01f0049065600f872e831b007c8244187803e329a0c0c01f18a905f60018d0e82f3000c6884177803e2eda0bac01f18bd05b600f8c5a82d3007c4df4167803e30ea0b0c0031821053e00f868a829b000c47e41438006066a0a0c01f177104fe00f8cc28277000c79d41398006481a09bc00303fd04d600f8bbc825f007c6a0412b8006327a093c0032315048e00f817c8243000c93e411f8006454a08ec0032269046600191d68223007c1b6410f803e09a2086c01f2265042e00191c88213000c8da4107803e41c207ec01f209d03d600f907281e3007c83c40ef803e33ba076c01f1f9d039600f840c81c3007c69240df803e2d5a06ec01f1055036e00f88cc81b3007c25f40d1803e2dda066c0031369030e00f87ba8183007c3de40bf8006058205cc01f0b3502ce0018a9c815b000c08f40ab80060472052c0031469028e0018a6a8143000c54b409b80062a3a04bc003154902360018a788103000c524407d8006296a03dc3cb21e63e2203ac01f0ee225345b9824705420e94362402b80062a744a69245005501ae00f8623129e25345d98b7318921c3402c816501b101a6003806380c61ba2033c17502ee0c2a02dc01f1925014e00f807b055206aa022c003003e02240ad811f033a037408b4043803e0e9c2ec80d71a8100f600f83a7177205d45cf402f803e1dcc4a6898516e62ae429b4021851a09545df401f8006025a00dc11709fa056c6e68102803309546ea401184aa09bc0cb802102ae004a004c4f71aed000e01780090206000c0e3879f0036056c2de801101b6006404a879b05d20e2c01e887311522394486804305220a2400f832906560cb40f780f907fe045c0ce866d037a0f7c0359096803f0b740ad81c70b7a072404a801f07160ba43cd80e709ee3a8c11983e707de222446f80cf076a03e444380450d2a20a2022c2dd02a6013c1f8814d008a045c07d9069064e057c0268211040a0902022c4f71aa631ea021c1c70206056c04a804307160ba43cd86e70b7a13dc0a984cf09ce129424d8ffb18f619a429081bd039a045c30688d901f2285407d8b5d1136166409a80ab0df2089c3ea4043871616f40e5801501ae04e4040403d8006002400d815b0022006404a838b038e1e6c01781030b7a13dc5c18bd91166148479b840b01f21e8c3528469095208042c988df033a0cac07081ee8033000c17983cb1aea00f41d59023000600f41e582f31aea1dac06d8067038e00bc087830100321a3c7e882f8807b0bcc5918075171e032a00fc609046a2d74485401b800600240464011800a00260178003065e010c32f877312ae244c4a6898512aa24844a78bd91706071c022801b09ee42bc79b85bd0c12033c290840b00221a94587869f040230e418183890f5a1ec400f8009007a293c3d18a2501f612b41878181030e02ac93a86f9127e06dc051403d85e60f2c0878d430601007e0228003065e010c3b9894f17b22e0c0e3801b09ee16f4290840b00221a941008303071230e4034801f14aa0cf465b401180060cbc0218773129e2e0c0e3801b09ee16f429090af019e255c48986091e6e2f640228b3f129a26144aa89210392014c365803d002200243ee88cd14ea2bec07d82f307960c9c10886b507e609b2029c003065e010c3b981c7003601a44a7804509ee42bc0678b8317b201fc59f8a930f2e030200dc02f00060cbc021865f0ee6253c5ec8045167e25644028955124224dc03481c70f3e29940fc805b0dce006c5cf8303018e080435286a100ce29343cd8e330d16104c0a68cf50ed6116422b86e320e628ec63082df12ce0fbc10e81bd014a014c09540678d421a9400182f307961dac57f80671a8608b44234067817e0c9c8158d308037000c0e3802f07120e2c3d88a4d05e60f2c591876b00ea350c06181810035016e0178a6517b2000c1978b3f038e3524533914b03721c1401e893909e6141465b8a4d071630e47cd80a0808b000c19780430ee625644028957122625344c289551242253c5ec8b8300d2071c3da82e70ec61d9417482eb008a01fc8578f370b7a2c2c30482fd0a42102c0e480b305460b5c15383e7076a0adc0dc8a2f003e1a9407d9069015a303a029c0fb05f1) (q (ReplayFast.packedGroup 6 0xde16a804c80673d1401940078a3a02b432f8bb317b2070404e85bb006e06b40338253010e01dc100800722fe0d1c2114037815a2ecc38581c117b21c3438d83a102a6115417d862309fa25444bb8abd19563ccc0f283051d320072017c0030112039c38d803512ea230c0174035815a02bc017cf4d0129000e00c8003012e07f454c89b90d962aa41d0894f12aa25640a08bd9015e248440285bb0e1a29748bb870b05e6008c0178a6d0b8a176404382fb029609840088a7b1e6603c40f282150c3d0046146805f0022015c72c820b13a100be0fe89b9012e0e84365814115522564402894f0e1a1c2c01180af14ba25544908bd91e9a29ec017803d0992019c17682df05ae0552017caa912aa248436581fd1372025c1d0814112b220144a7870d0e16008c7998bd905f600b60f28ddd0605008e071833502e20ac2001c019004600b40668099014205f405186cb15520344001895503460ef4490802f0276023407081851e660dcc0f28106805f0264068810905e62aa44aa89210c1a0ed4365865f0a8200bc05280fb0ade0c9c761855e805f2aa44a68b7312aa248449b894f17b22e0c04c80d1077a068c36580d5006a00dc017839d05220c2a01bc31307b2129422540359cba00543b181950ad900be066806109aa24b4669870e805b0cbc01180350ee6006432f894d17461c3401689a914ca29cc38581c8805b253c5d9870d12b220144a68b7312aa248449b8bd917461c6c36580d101860e840e081810176129c01680ef03de15cc298802e806b008c00c80350332253c4aa894d12b22e8c5d9893716e6201438680371352299452185510742016c38581ef05be1b442b4812501b21d6201bc94f17661c344ac8805129a2dcc4aa8921126e2f6432f871b0d9603441d081c10176129c016856901de0364017c1951e5600ba01ac773046e008c00c894f17662f64057870d006a26a45328a5507421c2c0778037010a0bec51782eb10ce081c2204035929e2ecc3868959100a25345b9895512422f6411b865f0d9603441d081c10176129c016856901de0654017c1a71e4d008e00c8023013202840be80d1000604247a6808d0c4600ca011c51d0032197c197802305aa0e840cc894f12aa25344ac8bb317b224845b988050e1a070405d84a7005a29cc8f9806b056900b61d0805b02da1c6c3658075005a115416f84c8805b01d422a803d0ec60bac0dc81950ff1008e19782d5036a023a00cc12d0046039c38d815b015a0e840168103008a1fb42e780f9028618343098018805b039c38d815b015a0e84016832d01f2058c0fd8ad0805b056c0738051012a3d3438d815b015a0e8408b819d18ba2b444bd897d03f6244c40291d301f1008e096803500a600bc096803500a60cbc3b9894d16e603f408683b50046255c5e98e9112b220144aa8937005a012454482131c7a290451680ed0e1a0b7c79481aa809318640b38055026a0bcc0ae8301032e16ec350853d08ae14e2016c035025a0cbc3b9894d16e60434029802301fa012454481f112a204fc09a82530c1a16ec016404981fa0cbc3b9894d16e604341da861902ce04d417981970b761dd201ac023065e04b40888773129e25544a6895712b22e0c5ec893716e62f4c4028e91009200d404d816102fa028c0c3816d1e5601fc812843e806b08dc1978773129e25345b9803505e62e0c64186cf018a0cbc3b9895717a63a444a68b7312aa2484386871b01a204fc38583b5063e08440dc86b70ec600f40b684d480930cbc3b9895717a625345b9812d00e2026c0508161014602940c3816d031a33541ab8809009101c61978773129e2e0c641832f0ee6255c5e98e91129a2dcc4aa892117461c34365870b00e2298c5168d050ae61d8c0ca407181a204fc0d180710ee5044601182d5011f063c0a4818b028901c64a68b73129e2ecc0b681f4804704b408f802300a601c4017405380a604b2038c12d01fa0cbc3b98959100a25345b98955126e253c5d98071134a2a241098e3d148203b438682df026a13240d5407183f60702011c11f020a0cbc09681b5011e033404d80a102fa028c04087730d960344001894f12aa01c41de83bf0c3a2e0c5ec8bbb06f60d5c03f8022811f05dc368832f0ee225545d189370e1a1c2c04789a51c7a298c7958111097a15ca047c771129e2ecc04781b30222183400c41779486290451d86cb0742173c0bb41b596de18340da817d000506d60c785bb15561b241d08140823f04b41ff82d500a600be1978773129a2dcc07e811f065e00bc531411f98ba0f5c16940fd865e1dcc4a78bb30e1a25345b98a71133a093c0b6818701f9023e7c782d2806b00d408f80a0806b02bc0da8a52801f040c08b84fd02b602b400780af1b2223944868034804b02b404a8ddd1589006e43d810e801f067408b810309ee02b40ad85bf02a63edc00d91a7162e1c2c38680611172103c0078eff0fe60092036c15d17e9017e12a828d00da017c04741e384c2078a0ffc2d502d507ee2dd85bf04a633320fcc2e9072e04ba011c02305b60ac20fbc60d00ad044e75481130e2218340884113886e1b54632830d022507d6386824f01fb03f41b041f399ee0d8209ec4a5099d02e64e48f5304ae1be403b827300d901e627e80790c4a04f423a80b881e30c5417d886903ca03c434a822f040e) (ReplayFast.packedGroup 6 0x6a4097833f0d2a08bc0af82df06250076799876305d60bb447886b1084e013a00dcf530179002e00181c7003202b42e28013022e02dc4b48c17185a25bc402896316ba2af427e80e70742054c17481f9046a08cc0d480cf0d261a540ac852b080a1a8c41b8ec0800b006400240078006001c00181c70032004c08b84fd01ce02b41d0809505d202bc45488e5123a08cc00580f91036069400d896901ba1a4c34a8b4d009d006e00c8013022e039c05683a102a6000c0e3870d038206b4385802305620a84799837b0732109c34a86b08017006405680e70026000c0e3811709fa025417483a10dce054c005896912c603745ae86930d2a1c3401285c90b960a842b3801a8017041400c80ad01ce004c00181c7022e13f417480af123a22a4005865f0742054c38681c1035a1c2c01185bb05620a84799806d10b621ec1d881df0ace0e6408788971132222c06e8861167200f40d3400b800600640098007000a002c234841d0f45004e00c80e7015a000c0e38013020602dc4b48c171116007431e8029003e0ca419680c9177e03e2014c63d038e02b42e284f70d9201340e980f908820354100842c803f0064056809d0006007431e8019015a071c0098103016e25a4655888b01ce0e8400f809505e62c6c3888b8f1fa2040410886b30d6e1d8c2108c23011600a200fc01d0cbe00640568003038e004c08180b712de20144b18b5d12d2222c2e280e70742054c1748e5f03f208d40d48c23019e1a5407c8159038a2174018815e802700640568003003a027431e8563166208ec0808319171e3574009401d803202b400180ab142a027200cc003038e006400e80cd0142028c3658aa909ee253c5c1802d0dce012400a801f07120e2c1ce807d07960bcc0c980bd1a862e3c0a3813d0215007e00e800301422aa44a78b83038e00640518049002a02344a68985169a1b2c27b802d065e1b9c4ac880512aa24845ec80cd0f6a012c03e83cb032602f45c78191014e1d8c478801e8097000c5548959100a253c44a8bd9038e13dc19782e901ea08d4119814f060a1a5403940498006007405086cb1552071c00c80a309ee00b450a80ab0c7a01241c4838b00fa0f2c1798b1b07020cf45c781af17c10126001801d01421b2c55481c70032028c27b802d142a02ac31e89551242012403e83cb05e62c6c0328b8f1fa2040410881b90d6e1d8c2108743005215bc05240498006007405086cb1552071c00c80a309ee00b450a80ab0dce255449b894f112a2f64066832f05d203d461c8235029e1d0c18280a5019e07140e5821c805b255449080a1000605e409c81370d5a00aa00ec0190006071c01681d10006071c3da864d07420cbc3658aa90e1605044a7895512b216fc2e285cb17b222cc490880514be2664386870105620a8417d802310b60ec479981e501b60c0c00e81a720ce00f603c803185be2052016c0030032071c0ee80030742006419781c70d962aa43858141129e25544ac85bf0b8a07ac490880514c6266438683cb002e0bcc31e80230faa2e3c7e8810104221adc210856b00510066001832f038e001c00c802d014201f40468aa907160ba427e894f01b62f646ee8f26805b0064001832f000e047400183a1065e071c3658aa90e1605044a7895512b2172c5ec80af1242201438680bb149e008c17d8f3300590066001832f000e0064050807d0d960e2c1748b9f018e052200cc003065e001c00c8a55015e253c16a819880330e8419786cb028216ec0c7400785e6005c1e581c719da32dc0ae89c91a8647ec39c812b02fe0b8c058400380060224073871b0032001c194832b065a057c07c804900a2045c01e86c900961614018813100a6258c5b988c3018202541da82f3029a04cc0eb806f041a0974048829c80a702b408183a1130e054c0f7809d006625d40578095010e06fc17080ca807b000c02881170092040c003808901ce1c6c0a980ad0e1a00f44b4896b12c6305c49b8b7302da3fac060805907ba0d5c18982a10bb23b42028c003000e045400c40498006001c017c32b05aa057a003c0030112039c38d80ad0742054c00c865f017e001c08180df012a0bcc017811700921b24366804d00a225a44b1896f182e222c5b9880502da3fac060805900660ed41ab814d10b2014c24a805d0bae30b407c81cf00960cfc2c283ef02660b440eb82c904b9014e38688650562397406b81da80a3000c04480190cbe039c08180df012a1c6c05683a1130e054c386870b03de02743a987510066021c8fb897b12fa11a44028f870ad2109c31584ca8093000c08b808901ce1c6c05683a102a600f44b48963111632ac5b98f3302da3fac02c837303ca048c1828695019e0f0201ec003015a039c044870d022e1c6c1d0815301de1c2c0f782fb006625dc4458cab1e66079409186950c3d00ce0b68feb00b20dea017c2f302061c6c05683a1002225a44b1896f182e222c6558b73100a030c060805b0c1a0ed4017804d20d215ac07c81e708821a3410084ed0026020c8768559085e45fc07f402f8e36030c0b680ad0742054c386802f0b8a13dc33a837b06e61c2c1588e5d01ae1d8c0f2927f0a4d00be2a0865f004215b407c81950ec6308a008c103015a070405b809d0b760a3412a81e30021001e001808901ce1c6c00c802f022e07fc0198975000e))) (q (q (ReplayFast.packedGroup 5 0x3142dd84a3062e103c1f881f71dfd004e17988230456247c69184211fa9003e00380030026003c0b9809680271b442468080801f001c00280a3019a0cbc00186a90ee2253c4aa894d17062eec5b9816d001202a404082df001e33dc09484f706ae0dec1b9880916b2087c00a8013073a0ac42e18c27008d004e1978771000e25345b98003001202a40408959100a37b41da8112801f001c1978771129a2dcc05a8009800601f40938d0b1185001e0018007000a002400c81b700170f2c00b873300350026003800b000a0cbc00786c90da2006400487730076264403540098006208c0f4871117e20022005c00707420cbc00180050016004c3688019015205cc5254019865e0e84003800503d9004e00181410b8a05cc536400b800a001c19780030f6a003c36486d1001602a451d80391952288a007c3a1065e1dc40a0894f129a25642e58bd916e6201438680bb00b605b40f94007838e003c00c80070da2292a003c32f000e00643b98ba3129a003c3688013147a26443f081690e1a15ca00cc01905e6003c3648007038e000c411822b123e348c1938239026a0e1c2dd8631033e25cc37a81e08027003c00380050da20064197800314be28ec411891f0e22348c6c081350b761c040094019801e001400381c7065e000c0b786d115f2208c38881d900320cbc0d887730e1a03cc3f081cd1746265431585728033027c4ba91b2801f001400381c707420cbc00181410b76003c00c812d22ee018c03481570792070a00cc1c7001e0cbc3b8894f17661c0438683a10282129c5ec80bb12b220144a68b7312aa24dc2dd8ba30006154402d816d076a07d400981ef0ae604940b480d901fa066c7958069147a054412b401394ce298c031806902ae070a007c32f0ee2253c38683a10282129c5ec80bb015e2e8c4a6816f013e07245274007838e095400280070d921b4465b800b865e002c57c8a4a8017000c0c1817a800f001412a83a1065e1dc40a0894f015e32dc12a811900421dac1738188800b3424001c0030032004c002800706520cac0af832d01f2003c04a82e901ce02b41d081c70016040c0d480b70b8a25a460b888b162e02b438686950d26054c1cc8243072a1c2c150400f87960bcc03d8321017a03dc5c7400b803200bc003c003000a0064009811701ce02b40e38007009a007408180b70b8a002c4b48095182e0f2c1798c2d001e053400d80f9171e0cfc07b81d51a9d007600c80e7006e001e00280190026045c07380ad0742000c0e38007020602dc2e2896912d625bc60b8cab126e201461680f9001602541e582f300361c445c78f330e1a064407b801d0642) (ReplayFast.packedGroup 4 0x6ec8fd8387007e095c37a8413225d0036000871101720102004c0030002045c0a980ad0dae2fdc3888009012a003408184f50026239455e8bb312ee07bc019400d8002000c36b8bf70e22002404a82f30456247c691832701d2045c11483428013000407580ac800f1ed400080ad000e057c0b582df001222a47c383b50236000a004c2f3000202b45d980350382040c00885cf02b5001e00080ad0006208c22d80a90e220ed404a8483018100061978007000a003c3b9800d0da202040048001012d0026003800d0da20204002832f001e02343b9894d130a2dcc09d800300260022006c007000a028c197800f011a1dcc4ac880512ae244c4a68985129e2e0c09d80030d52003404b81c7002a024c000808105be086c00b800b00f9005e3b98959100a25344c28955126e253c5ec838b05d208cc61c83ef0e86073c42c885b06ae37e40134001838e2564402894d130a023409d80031046247c13e80130e661084052807d016600ac0d0854d071608cc34b86990c420002006c007000a0cbc007808d0ee625344c28b7312aa2eec09d80030d5205d402c816d00120dcc5ac801301020b7c10f8003065e001c002800f027602340518773129a26145b98009002605b40ba805906e622dc40682f30692253c5c1800d008e1b5408281211786)) (q (ReplayFast.packedGroup 3 0x224002800b0005001600080070112071c05683a102a6000c04a82e9015e22a400281031f2e1714021896912c607e44458b5d01aa08d407c827d02be0b7c70983ef0012197c0e7816510b500260018001000e022405680ab116a0272003c001015a0e8400187b5000e00240af816b05be34240818045001a25d44be8bb3100a02dc7c383ef013a0ed40de80630536003a006c001015a0e8400387b50006002468480450cbe040c0af82df02d6045c0a9817500b205b41bd81ef12d2258c4b78c17113620147c383ef076a06f400686230b8a30b406980e4801b00040568003001a030c306809d001f0bcc05c88cb02ae) (ReplayFast.packedGroup 0 0x80050656057c001832d03b203e2002c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314744 : (runProg 6 (evenMask 217) (s2314744,get4 s2314744 0) p2314744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h44 h54 h56 h58 h59 h64 h90 h91 h100 h113 h114 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314744 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3994,Z845,Z845⟩,(R u65 Z1675 65),Z2376⟩,⟨⟨(R u71 Z302 71),Z3522,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),Z4135,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1886,Z2475⟩,⟨⟨(R u91 Z519 91),Z3749,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u26 Z1290 26),(R u57 Z2080 57),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u70 Z668 70),Z3896,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),Z2265,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨Z925,Z4014,Z925,Z925⟩,Z1746,Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3611,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1105 u118 118),Z4165,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u54 (R u6 Z1921 6) 54),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z564,Z3789,Z564,Z564⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2138 u44 44) u58 58),(R u56 Z2814 56)⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 (R u26 Z1494 26) 32),Z2306,(R u54 Z3166 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3433,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z4040,Z973,Z973⟩,Z1798,Z2416⟩,⟨⟨(R u65 Z411 65),Z3651,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),(R u7 Z1971 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z599,Z3835,Z599,Z599⟩,(R u91 Z1410 91),Z2170,(R Z2853 u120 120)⟩,⟨⟨(R u32 Z745 32),Z3942,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1549,Z2333,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3483,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z4114,Z1013,Z1013⟩,(R u100 Z1848 100),Z2437⟩,⟨⟨Z460,Z3715,Z460,Z460⟩,(R (R Z1213 u96 96) u120 120),Z2005,(R u114 Z2688 114)⟩,⟨⟨(R Z632 u69 69),Z3868,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1449,(R Z2222 u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z795 1),Z3968,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1595 32),Z2356,(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 Z875 114),Z3998,(R u114 Z875 114),(R u114 Z875 114)⟩,(R Z1687 u113 113),Z2380⟩,⟨⟨(R u71 Z310 71),Z3564,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4141,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1895,Z2484⟩,⟨⟨Z530,Z3757,Z530,Z530⟩,(R (R u26 Z1294 26) u58 58),(R u121 Z2093 121),(R u54 Z2762 54)⟩,⟨⟨(R u70 Z676 70),Z3901,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R u100 Z2269 100),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3408,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4022,Z931,Z931⟩,(R Z1768 u36 36),Z2398⟩,⟨⟨(R u1 Z373 1),Z3615,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2594⟩,⟨⟨Z574,Z3811,Z574,Z574⟩,Z1375,(R (R Z2143 u44 44) u58 58),Z2819⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,Z2313,Z3200⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3439,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z977,Z4046,Z977,Z977⟩,(R u100 Z1829 100),Z2421⟩,⟨⟨(R u26 Z424 26),Z3666,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1153 71),(R u7 Z1978 7),Z2647⟩,⟨⟨Z609,Z3841,Z609,Z609⟩,Z1428,(R Z2192 u44 44),(R Z2857 u120 120)⟩,⟨⟨Z752,Z3946,Z752,Z752⟩,(R u91 Z1572 91),Z2337,Z3246⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4120,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1852,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,(R u57 (R u26 Z1223 26) 57),(R Z2033 u36 36),(R u54 Z2704 54)⟩,⟨⟨(R u6 Z641 6),Z3876,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1453,Z2253,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z804 1),Z3974,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 Z1610 32) u64 64),Z2360,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3372,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4004,Z898,Z898⟩,(R u100 Z1721 100),Z2384⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3570,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4146,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1903 u69 69),(R u57 Z2499 57)⟩,⟨⟨(R Z550 u44 44),Z3761,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1351 91),(R u121 Z2102 121),Z2806⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,(R u32 Z1485 32),Z2283,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3415,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z939 91),Z4027,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u100 Z1775 100),Z2406⟩,⟨⟨Z391,Z3619,Z391,Z391⟩,(R u7 Z1126 7),(R u70 Z1946 70),(R Z2615 u59 59)⟩,⟨⟨Z578,Z3826,Z578,Z578⟩,(R u26 Z1389 26),Z2154,Z2824⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1530 u90 90) u96 96),(R Z2323 u125 125),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z4081,Z988,Z988⟩,(R u100 Z1834 100),Z2427⟩,⟨⟨(R u26 Z433 26),Z3690,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1163,(R u71 Z1993 71),(R u56 Z2665 56)⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,Z1433,(R Z2196 u59 59),(R u56 (R u54 Z2871 54) 56)⟩,⟨⟨Z766,Z3958,Z766,Z766⟩,(R u91 Z1578 91),Z2342,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3508,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4124,Z1037,Z1037⟩,Z1869,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z500 u27 27),Z3735,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 Z1235 57),(R Z2061 u120 120),Z2713⟩,⟨⟨(R u6 Z648 6),Z3880,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R u100 Z2257 100),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z814,Z3978,Z814,Z814⟩,Z1640,Z2365,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z4010,Z911,Z911⟩,(R u100 Z1730 100),Z2388⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3595,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4157,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1912 6),(R u57 Z2506 57)⟩,⟨⟨Z554,Z3773,Z554,Z554⟩,(R u91 Z1360 91),(R u121 Z2109 121),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,Z2301,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3425,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4034,Z952,Z952⟩,Z1783,Z2412⟩,⟨⟨(R u65 Z403 65),Z3641,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1132,(R u7 Z1962 7),(R Z2620 u59 59)⟩,⟨⟨Z590,Z3830,Z590,Z590⟩,(R u32 Z1393 32),(R Z2166 u122 122),Z2846⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1537 32),(R Z2328 u125 125),Z3231⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3469,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1001,Z4087,Z1001,Z1001⟩,(R u100 Z1841 100),Z2432⟩,⟨⟨Z443,Z3707,Z443,Z443⟩,(R u32 Z1174 32),(R u71 Z2000 71),(R u100 Z2681 100)⟩,⟨⟨Z625,Z3864,Z625,Z625⟩,Z1440,(R Z2217 u123 123),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z786 u96 96),Z3962,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1589 32),Z2348,Z3293⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3515,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4130,Z1045,Z1045⟩,Z1880,Z2467⟩,⟨⟨Z507,Z3741,Z507,Z507⟩,(R u121 Z1260 121),(R u57 Z2072 57),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z656,Z3884,Z656,Z656⟩,Z1466,Z2261,Z3095⟩,⟨⟨(R u65 Z830 65),Z3982,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),Z2369,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z847 26),Z3995,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1055 u69 69),Z4137,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1889,Z2477⟩,⟨⟨Z522,Z3750,Z522,Z522⟩,(R (R u26 Z1291 26) u58 58),(R u57 Z2081 57),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u70 Z670 70),Z3897,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),(R u100 Z2266 100),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z926 91),Z4015,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1757,Z2394⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3612,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4166,Z1110,Z1110⟩,(R u6 Z1923 6),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z567,Z3792,Z567,Z567⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2140 u44 44) u58 58),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z706 7),Z3922,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1496 32),Z2307,(R u54 Z3167 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3434,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z974,Z4042,Z974,Z974⟩,(R u100 Z1826 100),Z2418⟩,⟨⟨(R u65 Z412 65),Z3661,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1148 71),(R u7 Z1974 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3837,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1411 91),Z2181,(R Z2854 u120 120)⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,Z1550,Z2334,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3488,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z4115,Z1019,Z1019⟩,(R u100 Z1849 100),Z2439⟩,⟨⟨(R Z468 u90 90),Z3716,(R Z468 u90 90),(R Z468 u90 90)⟩,(R (R Z1214 u96 96) u120 120),Z2011,(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z633,Z3873,Z633,Z633⟩,Z1450,Z2250,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z798 1),Z3969,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1599 32),Z2357,(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z878 114),Z3999,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1693,Z2381⟩,⟨⟨(R u71 Z311 71),Z3566,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4142,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1900 u69 69),Z2485⟩,⟨⟨Z532,Z3758,Z532,Z532⟩,(R (R u26 Z1295 26) u58 58),(R u121 Z2096 121),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u70 Z677 70),Z3902,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 (R u26 Z1482 26) 32),Z2272,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3410,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z933 91),Z4023,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1769 u36 36),Z2399⟩,⟨⟨(R u1 Z376 1),Z3616,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),(R u70 Z1938 70),Z2600⟩,⟨⟨Z575,Z3816,Z575,Z575⟩,(R u32 (R u26 Z1386 26) 32),Z2145,Z2820⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,Z2315,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3441,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z979,Z4047,Z979,Z979⟩,(R u100 Z1831 100),Z2422⟩,⟨⟨Z425,Z3670,Z425,Z425⟩,(R u71 Z1155 71),Z1979,(R u56 Z2652 56)⟩,⟨⟨Z610,Z3854,Z610,Z610⟩,Z1429,(R (R Z2193 u44 44) u59 59),(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u32 Z755 32),Z3951,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u91 Z1573 91),Z2339,Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4121,Z1032,Z1032⟩,Z1854,(R Z2457 u44 44)⟩,⟨⟨Z478,Z3722,Z478,Z478⟩,(R u57 (R u26 Z1225 26) 57),(R u100 Z2038 100),(R u54 Z2706 54)⟩,⟨⟨(R u6 Z642 6),Z3877,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1454,(R u100 Z2254 100),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3975,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1611 32) u64 64),Z2361,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4005,Z899,Z899⟩,(R u114 (R u100 Z1722 100) 114),Z2385⟩,⟨⟨Z315,Z3589,Z315,Z315⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4153,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1904 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R Z551 u44 44),Z3762,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1353 91),(R u121 Z2104 121),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z688 7),Z3906,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1486 26),Z2297,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨(R u91 Z942 91),Z4029,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u100 Z1777 100),Z2409⟩,⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),(R u70 Z1949 70),(R Z2616 u59 59)⟩,⟨⟨Z579,Z3827,Z579,Z579⟩,(R u26 Z1390 26),Z2156,Z2843⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1533 u90 90) u96 96),(R Z2325 u125 125),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3454,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z4082,Z992,Z992⟩,(R u100 Z1835 100),Z2429⟩,⟨⟨Z434,Z3691,Z434,Z434⟩,(R u32 Z1168 32),(R u71 Z1994 71),(R u114 Z2675 114)⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,Z1434,Z2200,(R u56 (R u54 Z2872 54) 56)⟩,⟨⟨Z769,Z3959,Z769,Z769⟩,(R u91 Z1579 91),Z2343,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3509,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4126,Z1039,Z1039⟩,(R Z1874 u5 5),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u91 Z503 91),Z3737,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1255 91) 121),Z2064,Z2726⟩,⟨⟨(R u6 Z650 6),Z3881,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,(R u100 Z2258 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),Z2366,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z919 u27 27),Z4011,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u114 (R u100 Z1731 100) 114),Z2389⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3596,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4159,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u54 (R u6 Z1915 6) 54),(R Z2511 u50 50)⟩,⟨⟨Z556,Z3784,Z556,Z556⟩,(R u91 Z1362 91),Z2112,(R u56 Z2811 56)⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,Z2302,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3427,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4037,Z958,Z958⟩,Z1784,Z2413⟩,⟨⟨(R u65 Z405 65),Z3642,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2627⟩,⟨⟨Z592,Z3831,Z592,Z592⟩,(R u32 Z1394 32),(R Z2167 u122 122),Z2847⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,(R u32 Z1538 32),Z2329,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3470,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4088,Z1002,Z1002⟩,(R u100 Z1842 100),Z2433⟩,⟨⟨Z448,Z3708,Z448,Z448⟩,(R u56 Z1176 56),(R u71 Z2002 71),Z2682⟩,⟨⟨(R Z627 u69 69),Z3865,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1442,(R Z2219 u123 123),(R u57 Z2923 57)⟩,⟨⟨(R Z789 u96 96),Z3963,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1590 32),Z2351,Z3296⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3517,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z4131,Z1048,Z1048⟩,Z1881,Z2469⟩,⟨⟨(R u91 Z510 91),Z3742,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1261 121),(R u57 Z2074 57),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3885,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,Z2262,Z3096⟩,⟨⟨(R u65 Z832 65),Z3987,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1656 1),Z2371,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z856 26),Z3996,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u65 Z1681 65),Z2378⟩,⟨⟨(R u71 Z308 71),Z3539,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,Z1890,Z2482⟩,⟨⟨Z527,Z3752,Z527,Z527⟩,(R (R u26 Z1292 26) u58 58),(R u57 Z2083 57),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u70 Z673 70),Z3899,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),(R u100 Z2267 100),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4018,Z928,Z928⟩,Z1760,Z2395⟩,⟨⟨Z368,Z3613,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4167,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u54 (R u6 Z1924 6) 54),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z569,Z3803,Z569,Z569⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2141 u44 44) u58 58),Z2817⟩,⟨⟨Z709,Z3923,Z709,Z709⟩,(R u32 Z1497 32),Z2309,(R u54 Z3178 54)⟩⟩,⟨⟨⟨Z141,Z3436,Z141,Z141⟩,⟨Z975,Z4043,Z975,Z975⟩,(R u100 Z1827 100),Z2419⟩,⟨⟨Z417,Z3663,Z417,Z417⟩,(R u71 Z1150 71),(R u7 Z1976 7),(R Z2645 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3839,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,Z2183,(R Z2855 u120 120)⟩,⟨⟨(R u32 Z749 32),Z3944,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1560 u27 27),Z2335,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3489,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4117,Z1022,Z1022⟩,(R u100 Z1850 100),Z2444⟩,⟨⟨(R Z471 u90 90),Z3718,(R Z471 u90 90),(R Z471 u90 90)⟩,(R (R Z1215 u96 96) u120 120),(R u56 Z2019 56),(R u100 Z2693 100)⟩,⟨⟨(R u6 Z635 6),Z3874,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1451,(R u100 Z2251 100),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z800 1),Z3970,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1601 32),Z2358,(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z884 114),Z4000,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1698,Z2382⟩,⟨⟨(R u71 Z312 71),Z3568,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4144,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1901 u69 69),Z2486⟩,⟨⟨Z533,Z3759,Z533,Z533⟩,(R u91 Z1349 91),(R u121 Z2098 121),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u70 Z679 70),Z3903,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),Z2276,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3412,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z935 91),Z4024,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u100 Z1773 100),Z2401⟩,⟨⟨(R u1 Z379 1),Z3617,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),(R u70 Z1940 70),Z2610⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,(R u32 (R u26 Z1387 26) 32),Z2148,Z2821⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1528 u90 90) u96 96),Z2317,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z3443,Z188,Z188⟩,⟨Z981,Z4079,Z981,Z981⟩,(R u100 Z1832 100),Z2424⟩,⟨⟨(R u26 Z427 26),Z3686,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R u56 Z2654 56)⟩,⟨⟨Z612,Z3858,Z612,Z612⟩,Z1430,(R (R Z2194 u44 44) u59 59),(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R u32 Z758 32),Z3952,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1575,Z2340,Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4122,Z1034,Z1034⟩,Z1860,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,(R u57 (R u26 Z1226 26) 57),(R u100 Z2042 100),(R u54 Z2707 54)⟩,⟨⟨(R u6 Z644 6),Z3878,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1455,Z2255,Z3052⟩,⟨⟨(R u1 Z808 1),Z3976,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 Z1612 32) u64 64),Z2362,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z4006,Z902,Z902⟩,(R u114 Z1725 114),Z2386⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3591,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4155,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1905,(R u57 Z2503 57)⟩,⟨⟨(R Z552 u44 44),Z3763,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1354 91),(R u121 Z2106 121),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z691 7),Z3911,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1487 26),Z2298,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z4030,Z947,Z947⟩,(R u100 Z1778 100),Z2410⟩,⟨⟨(R u65 Z399 65),Z3632,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),(R Z1952 u118 118),(R Z2618 u59 59)⟩,⟨⟨Z580,Z3828,Z580,Z580⟩,(R u26 Z1391 26),Z2161,Z2844⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,(R Z2326 u125 125),Z3211⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3462,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z995,Z4084,Z995,Z995⟩,(R u100 Z1837 100),Z2430⟩,⟨⟨(R u26 Z437 26),Z3696,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u56 Z1170 56),(R u71 Z1997 71),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z619,Z3862,Z619,Z619⟩,Z1436,Z2209,(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨Z772,Z3960,Z772,Z772⟩,(R Z1584 u96 96),Z2345,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3510,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4127,Z1041,Z1041⟩,(R Z1875 u5 5),Z2462⟩,⟨⟨Z504,Z3738,Z504,Z504⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2067 57),Z2742⟩,⟨⟨(R u6 Z651 6),Z3882,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1460,Z2259,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2367,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z922 u27 27),Z4012,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u114 (R u100 Z1733 100) 114),Z2390⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3606,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4160,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1918 6),(R u114 Z2583 114)⟩,⟨⟨Z559,Z3786,Z559,Z559⟩,(R u91 Z1365 91),Z2117,(R u56 Z2812 56)⟩,⟨⟨(R u7 Z700 7),Z3919,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 (R u26 Z1492 26) 32),Z2303,Z3129⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3430,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z4038,Z964,Z964⟩,Z1786,Z2414⟩,⟨⟨(R u65 Z408 65),Z3644,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2639⟩,⟨⟨Z593,Z3832,Z593,Z593⟩,Z1395,(R Z2168 u122 122),Z2849⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,(R u32 Z1543 32),Z2330,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3471,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4089,Z1003,Z1003⟩,(R u100 Z1846 100),Z2434⟩,⟨⟨Z451,Z3710,Z451,Z451⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z2003 71),(R u100 Z2683 100)⟩,⟨⟨(R Z628 u69 69),Z3866,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1445,(R Z2220 u123 123),(R u57 Z2924 57)⟩,⟨⟨(R Z790 u96 96),Z3964,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1592 32),Z2353,Z3302⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4132,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1883,Z2471⟩,⟨⟨(R u91 Z512 91),Z3743,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u26 Z1275 26),(R u57 Z2076 57),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3886,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R u100 Z2263 100),Z3097⟩,⟨⟨(R u65 Z835 65),Z3988,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1670 65),Z2372,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z868 u50 50),Z3997,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u65 Z1684 65),Z2379⟩,⟨⟨(R u71 Z309 71),Z3563,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z4139,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1892,Z2483⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,(R (R u26 Z1293 26) u58 58),Z2086,(R u54 Z2761 54)⟩,⟨⟨(R u70 Z674 70),Z3900,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2268,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z929 91),Z4021,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1763,Z2396⟩,⟨⟨(R u1 Z370 1),Z3614,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),(R u54 (R u6 Z1925 6) 54),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z572,Z3805,Z572,Z572⟩,(R (R u91 Z1374 91) u123 123),(R Z2142 u58 58),Z2818⟩,⟨⟨(R u71 Z714 71),Z3924,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1500 26),Z2311,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3437,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z976,Z4045,Z976,Z976⟩,(R u100 Z1828 100),Z2420⟩,⟨⟨Z421,Z3665,Z421,Z421⟩,(R u71 Z1152 71),(R u7 Z1977 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z604 u5 5),Z3840,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1427 u90 90) u96 96),(R (R Z2191 u44 44) u59 59),(R Z2856 u120 120)⟩,⟨⟨(R u32 Z751 32),Z3945,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u91 Z1571 91),Z2336,Z3245⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3491,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4118,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1851 100),Z2450⟩,⟨⟨(R Z472 u90 90),Z3719,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1216,(R u56 Z2025 56),Z2700⟩,⟨⟨(R u6 Z638 6),Z3875,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1452,Z2252,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z802 1),Z3973,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R u32 Z1609 32) u64 64),Z2359,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z892 u90 90),Z4003,(R Z892 u90 90),(R Z892 u90 90)⟩,(R (R Z1716 u36 36) u50 50),Z2383⟩,⟨⟨(R u71 Z313 71),Z3569,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4145,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1902 u69 69),Z2487⟩,⟨⟨Z538,Z3760,Z538,Z538⟩,(R u91 Z1350 91),(R u121 Z2100 121),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z682,Z3904,Z682,Z682⟩,(R u32 Z1484 32),Z2280,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3413,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4026,Z937,Z937⟩,(R u100 Z1774 100),Z2404⟩,⟨⟨(R u1 Z386 1),Z3618,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),(R u70 Z1944 70),Z2613⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,(R u32 (R u26 Z1388 26) 32),Z2150,Z2823⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1529 u90 90) u96 96),Z2320,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4080,Z986,Z986⟩,(R u100 Z1833 100),Z2425⟩,⟨⟨(R u26 Z431 26),Z3689,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1158,(R u71 Z1991 71),Z2656⟩,⟨⟨Z613,Z3859,Z613,Z613⟩,Z1431,(R (R Z2195 u44 44) u59 59),(R u56 Z2869 56)⟩,⟨⟨Z761,Z3957,Z761,Z761⟩,Z1576,Z2341,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3503,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4123,Z1035,Z1035⟩,Z1866,(R Z2459 u64 64)⟩,⟨⟨(R Z495 u27 27),Z3733,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u57 Z1234 57),(R u100 Z2048 100),Z2712⟩,⟨⟨(R u6 Z647 6),Z3879,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,Z2256,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3977,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1613 32) u64 64),Z2363,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z4009,Z905,Z905⟩,(R u114 Z1727 114),Z2387⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3593,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4156,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1909 6),(R u57 Z2505 57)⟩,⟨⟨(R Z553 u44 44),Z3764,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1356 91),(R u121 Z2107 121),(R u56 Z2809 56)⟩,⟨⟨(R u7 Z694 7),Z3912,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1488 26),Z2299,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3424,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4031,Z951,Z951⟩,(R u100 Z1780 100),Z2411⟩,⟨⟨(R u65 Z402 65),Z3635,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1130 7),Z1958,(R Z2619 u59 59)⟩,⟨⟨Z583,Z3829,Z583,Z583⟩,(R u32 Z1392 32),(R Z2164 u122 122),Z2845⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1536 32),(R Z2327 u125 125),Z3225⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3463,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1000,Z4085,Z1000,Z1000⟩,(R u100 Z1839 100),Z2431⟩,⟨⟨(R u26 Z440 26),Z3701,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z1999 71),(R u114 Z2677 114)⟩,⟨⟨Z622,Z3863,Z622,Z622⟩,Z1439,Z2214,(R u56 Z2878 56)⟩,⟨⟨Z778,Z3961,Z778,Z778⟩,(R u32 Z1588 32),Z2346,Z3291⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3512,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4129,Z1043,Z1043⟩,Z1879,Z2464⟩,⟨⟨(R u91 Z506 91),Z3739,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2070 57),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3883,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,(R u100 Z2260 100),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z826 65),Z3981,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1650 1),Z2368,Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z924 u27 27),Z4013,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u114 Z1736 114),Z2392⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3610,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4161,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1920 6),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z563,Z3787,Z563,Z563⟩,(R (R u91 Z1370 91) u123 123),Z2124,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 (R u26 Z1493 26) 32),Z2304,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3432,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,Z4039,Z972,Z972⟩,Z1789,Z2415⟩,⟨⟨(R u65 Z409 65),Z3645,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1144 71),(R u7 Z1968 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z596,Z3833,Z596,Z596⟩,(R u91 Z1409 91),(R Z2169 u122 122),Z2850⟩,⟨⟨(R u32 Z742 32),Z3941,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1544 32),Z2332,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4113,Z1004,Z1004⟩,(R u100 Z1847 100),Z2435⟩,⟨⟨Z454,Z3713,Z454,Z454⟩,(R u56 (R u32 Z1181 32) 56),(R u71 Z2004 71),(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨(R Z631 u69 69),Z3867,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1448,(R Z2221 u123 123),(R u57 Z2925 57)⟩,⟨⟨Z792,Z3967,Z792,Z792⟩,(R u32 Z1593 32),Z2354,(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z4134,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1884,Z2473⟩,⟨⟨(R u91 Z516 91),Z3746,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u26 Z1286 26),(R u57 Z2078 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3895,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R u100 Z2264 100),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z840 u113 113),Z3993,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u65 Z1673 65),Z2374,Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314744 ok2314744)
