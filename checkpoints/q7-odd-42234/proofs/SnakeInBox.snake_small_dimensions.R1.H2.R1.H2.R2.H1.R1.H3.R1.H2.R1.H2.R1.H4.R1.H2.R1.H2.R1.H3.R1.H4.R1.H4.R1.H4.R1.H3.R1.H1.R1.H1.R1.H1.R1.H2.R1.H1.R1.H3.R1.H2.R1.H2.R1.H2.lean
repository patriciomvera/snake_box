import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2457713 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 138550545711156) (lf 12148056227) (lf 12148056227)) (lf 1597507) (lf 53332690051105)) (node (node (lf 1302673) (lf 3473749) (lf 1302673) (lf 1302673)) (lf 499757) (lf 129207314768067) (lf 1071984270166999206)) (node (node (lf 10256524826167014998022) (lf 3539325) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363446580124630417428) (lf 14698569923) (lf 17248936169)) (node (node (lf 14832345237) (lf 15704580202) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 68725718605909) (lf 17249050849))) (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 16643981384) (lf 127005338427555) (lf 127005338427555)) (lf 8338874188302428700867) (lf 123709890961569)) (node (node (lf 1319057) (lf 3318163) (lf 1319057) (lf 1319057)) (lf 4228243495) (lf 14832738507) (lf 136904835915945)) (node (node (lf 119309428007063) (lf 10201636888) (lf 119309428007063) (lf 119309428007063)) (lf 104465954128022) (lf 990910679573217428) (lf 1859763)) (node (node (lf 14966595743) (lf 1187912) (lf 14966595743) (lf 14966595743)) (lf 12685058221) (lf 121510733455565) (lf 3350935))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 126458870415456) (lf 128104984289447) (lf 128104984289447)) (lf 56630151028807) (lf 1925347)) (node (node (lf 12013707411) (lf 3228009) (lf 12013707411) (lf 12013707411)) (lf 11879702701) (lf 14027448523) (lf 130857655943338)) (node (node (lf 87421711769747) (lf 15436128358) (lf 87421711769747) (lf 87421711769747)) (lf 2039993) (lf 136354476007636) (lf 17181941948)) (node (node (lf 10805813401) (lf 17046839422) (lf 10805813401) (lf 10805813401)) (lf 17114325179) (lf 9298154428528259072156) (lf 3211535))) (node (node (node (lf 1286289) (lf 3408201) (lf 1286289) (lf 1286289)) (lf 102816082649251) (lf 12101532530700077023240) (lf 15570862244)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170899) (lf 15101206735) (lf 17114718443)) (node (node (lf 4093878299) (lf 11275395112) (lf 4093878299) (lf 4093878299)) (lf 34638576115739) (lf 122610379350219) (lf 140754603065534)) (node (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (lf 17248542909) (lf 8523603999) (lf 3408153)))) (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 119859250413626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644342851) (lf 12986944728738600452128)) (node (node (lf 1433735) (lf 3408215) (lf 1433735) (lf 1433735)) (lf 11879686309) (lf 5436448843) (lf 1908841)) (node (node (lf 711652314142883974) (lf 3441023) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447573) (lf 51132995624981) (lf 15638077617)) (node (node (lf 2214846491) (lf 16912539772) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 68725987057749) (lf 2105593))) (node (node (node (lf 172037) (lf 3391797) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 9445746397716005191840)) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 990906280989769924) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 12080685108) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 6376022087) (lf 25233924200)) (node (node (lf 12819095703) (lf 14630920282) (lf 12819095703) (lf 12819095703)) (lf 16980091037) (lf 139103053766813) (lf 3514795))) (node (node (node (lf 1122313) (lf 3309887) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 139653010145376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217785703672605851654) (lf 15504007363)) (node (node (lf 12013756563) (lf 3244397) (lf 12013756563) (lf 12013756563)) (lf 11879686313) (lf 13893198023) (lf 200119438622764)) (node (node (lf 120407060603027) (lf 16644087928) (lf 120407060603027) (lf 120407060603027)) (lf 12416622761) (lf 136354476007576) (lf 2089087)) (node (node (lf 8264866511433774596240) (lf 10201137176) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 17114325167) (lf 69825498701915) (lf 3326223))) (node (node (node (lf 1679517) (lf 3162443) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 58829979607107) (lf 61029808365639)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 696403) (lf 16040911055)) (node (node (lf 6241394717) (lf 12483354682) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 122610245001371) (lf 141304359002361)) (node (node (lf 12013854883) (lf 128654135607336) (lf 12013854883) (lf 12013854883)) (lf 12685090993) (lf 123710025195679) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 136351925076026) (lf 56628003266595) (lf 56628003266595)) (lf 6644392003) (lf 123710025212113)) (node (node (lf 1695919) (lf 3359067) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 5436448837) (lf 66527500509225)) (node (node (lf 31338296188951) (lf 57349) (lf 31338296188951) (lf 31338296188951)) (lf 828761849185206420) (lf 1531270608053633044) (lf 140753461969072)) (node (node (lf 2080595991) (lf 10201735192) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 1220741) (lf 3522869) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 138552693194836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14295802051) (lf 1859683)) (node (node (lf 1812127763) (lf 3228003) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 6376005711) (lf 7181459531)) (node (node (lf 7969822190145161560200) (lf 1089608) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279021593) (lf 188022797254678) (lf 206716307046456)) (node (node (lf 1318945) (lf 15436226662) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 139103322218701) (lf 3227913))) (node (node (node (lf 756683911430455428) (lf 3490115) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831861283) (lf 139653412798566) (lf 58827831861283) (lf 58827831861283)) (lf 44535120453701) (lf 15638225093)) (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 16040714439) (lf 61030076833871)) (node (node (lf 120409073901723) (lf 17046741118) (lf 120409073901723) (lf 120409073901723)) (lf 12416524441) (lf 51133398278171) (lf 210015244501054)) (node (node (lf 3422855203) (lf 126454038577176) (lf 3422855203) (lf 3422855203)) (lf 17114325179) (lf 69825498701903) (lf 3227925))) (node (node (node (lf 385041) (lf 3359055) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 120410416455883) (lf 13208364209916567371846)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 31339638579221) (lf 745555) (lf 140203773485287)) (node (node (lf 10805813403) (lf 14228185172) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 999920078253801626) (lf 17249067257)) (node (node (lf 8338730055520019054755) (lf 102266661453876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17248526513) (lf 140202699612319) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 11342766243) (lf 14630469704) (lf 11342766243) (lf 11342766243)) (lf 14161584323) (lf 141302345490649)) (node (node (lf 270353) (lf 3178845) (lf 270353) (lf 270353)) (lf 7449485359) (lf 630853) (lf 16712016103)) (node (node (lf 10330428900450345598984) (lf 1187845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416508055) (lf 121510599237781) (lf 811059)) (node (node (lf 6375596055) (lf 12080783412) (lf 6375596055) (lf 6375596055)) (lf 12685107357) (lf 123709890978005) (lf 3252619))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582280) (lf 128657491050586) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 43435608825923) (lf 7181459523)) (node (node (lf 5570256915) (lf 3408231) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 6375989319) (lf 13355938164155175485482)) (node (node (lf 50031738707987) (lf 14630821978) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 136904298930389) (lf 140754200232120)) (node (node (lf 10805829789) (lf 16644186232) (lf 10805829789) (lf 10805829789)) (lf 1432213954964602910) (lf 9298167940976811344076) (lf 3260685))) (node (node (node (lf 237573) (lf 3293509) (lf 237573) (lf 237573)) (node (lf 129204361732267) (lf 138555109113976) (lf 129204361732267) (lf 129204361732267)) (lf 12101532530700077023300) (lf 15571108036)) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 53331750395977) (lf 69826438291535)) (node (node (lf 981886983952629915) (lf 1187975) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638710399019) (lf 12765570287955624935450) (lf 141304358887615)) (node (node (lf 6644097059) (lf 139648178307096) (lf 6644097059) (lf 6644097059)) (lf 17114325151) (lf 6376087583) (lf 3227927))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (lf 3288703013) (lf 129207314784459) (lf 13208364209366475784230)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661720085) (lf 6107586579) (lf 140203773485231)) (node (node (lf 10805813397) (lf 15033491552) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 53332555817045) (lf 2105599)) (node (node (lf 10773096719422698307588) (lf 123157382692916) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1153025970829459616) (lf 1144037465621381278) (lf 3457315))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 286725) (lf 286725)) (node (lf 11611218085) (lf 139650057355316) (lf 11611218085) (lf 11611218085)) (lf 4765294659) (lf 53332555735073)) (node (node (lf 1433745) (lf 3490133) (lf 1433745) (lf 1433745)) (lf 11879686315) (lf 981897982156300482) (lf 1044962122311188646)) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (lf 11363464594523139899412) (lf 14698569875) (lf 16040927409)) (node (node (lf 14832607389) (lf 16643981319) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 68725718605901) (lf 2105597))) (node (node (node (lf 873787397950718084) (lf 3211569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 16912449608) (lf 15503515811) (lf 15503515811)) (lf 1613893) (lf 123709890896033)) (node (node (lf 1450129) (lf 3342687) (lf 1450129) (lf 1450129)) (lf 7449468967) (lf 14027432133) (lf 2040041)) (node (node (lf 119307817394325) (lf 11274616837) (lf 119307817394325) (lf 119307817394325)) (lf 101167016493206) (lf 972894631594852500) (lf 1728691)) (node (node (lf 10671579287) (lf 14227767313) (lf 10671579287) (lf 10671579287)) (lf 12685058205) (lf 139103053766869) (lf 3416479))) (node (node (node (lf 1237127) (lf 3277117) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 128657893703776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6912811079) (lf 1859779)) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (lf 11879702697) (lf 14027448519) (lf 129207784521898)) (node (node (lf 102815008792731) (lf 15704342533) (lf 102815008792731) (lf 102815008792731)) (lf 12416524441) (lf 123159866671256) (lf 140754468700348)) (node (node (lf 123705863938201) (lf 92369177608216) (lf 123705863938201) (lf 123705863938201)) (lf 1564847) (lf 9298167940976408625308) (lf 3244303))) (node (node (node (lf 1417361) (lf 3424585) (lf 1417361) (lf 1417361)) (lf 129204361715875) (lf 12101532530700077006856) (lf 1892455)) (node (node (lf 99516071190675) (lf 3375481) (lf 99516071190675) (lf 99516071190675)) (lf 1532083) (lf 15101206733) (lf 16040943823)) (node (node (lf 6241361947) (lf 12080021511) (lf 6241361947) (lf 6241361947)) (lf 34638576050203) (lf 122610379350171) (lf 140754602934462)) (node (node (lf 12013838499) (lf 119858042454056) (lf 12013838499) (lf 12013838499)) (lf 12819308721) (lf 105785658228184424664121374) (lf 3424537)))) (node (node (node (node (lf 548883) (lf 3375401) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 1585320401457250336)) (node (node (lf 1695879) (lf 3424599) (lf 1695879) (lf 1695879)) (lf 12685025453) (lf 5167996997) (lf 66527500755017)) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 51132995510293) (lf 140753462165712)) (node (node (lf 2214846487) (lf 17046683655) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 53332555767837) (lf 17249018081))) (node (node (node (lf 303109) (lf 3424565) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 126458065109076) (lf 31338833174565) (lf 31338833174565)) (lf 11953832472922519257092) (lf 9445746397716005126304)) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 1695823) (lf 7449960547)) (node (node (lf 7969822190145161576596) (lf 12482723845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638497305) (lf 5570617367) (lf 206716307046456)) (node (node (lf 14966579351) (lf 15033171985) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 123709890928845) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 128658296356966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486173379) (lf 15504007331)) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (lf 1450157) (lf 14966972619) (lf 200118230417452)) (node (node (lf 120409073885339) (lf 16912449541) (lf 120409073885339) (lf 120409073885339)) (lf 12416622745) (lf 1794139) (lf 69826438225983)) (node (node (lf 1335331) (lf 116558433779736) (lf 1335331) (lf 1335331)) (lf 17114325151) (lf 6510338127) (lf 3522835))) (node (node (node (lf 1679533) (lf 3195211) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 12175256455500821782594) (lf 61029808365607)) (node (node (lf 117110136283283) (lf 3473785) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 6107603027) (lf 16040911023)) (node (node (lf 4093878293) (lf 589831) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 120410684874907) (lf 17249067261)) (node (node (lf 15235080355) (lf 136350717116456) (lf 15235080355) (lf 15235080355)) (lf 12685090977) (lf 140202833862863) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 138550948364346) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 97322144410151951708749891) (lf 141302345490653)) (node (node (lf 927837191354318982) (lf 3391835) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 6241787981) (lf 1621361843598311496)) (node (node (lf 18143619751945) (lf 1105925) (lf 18143619751945) (lf 18143619751945)) (lf 846776247694688404) (lf 1531274456545656852) (lf 1153052362061512880)) (node (node (lf 4228112411) (lf 11274616849) (lf 4228112411) (lf 4228112411)) (lf 11658617006051033448476) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 1351813) (lf 3211577) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582308) (lf 139652204838996) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14295867589) (lf 7181492323)) (node (node (lf 3422740499) (lf 3260771) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 7449747535) (lf 7181459499)) (node (node (lf 1269787) (lf 14227767301) (lf 1269787) (lf 1269787)) (lf 1405189058262794264) (lf 188021991850006) (lf 136904835801273)) (node (node (lf 53328528793625) (lf 15704342545) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705583) (lf 139103322218653) (lf 3178765))) (node (node (node (lf 237585) (lf 3178821) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 136355146301546) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 57729259987013) (lf 15638225061)) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 16040845519) (lf 61030076833839)) (node (node (lf 120409073868947) (lf 139271) (lf 120409073868947) (lf 120409073868947)) (lf 16711622825) (lf 52232909905947) (lf 1720444884026638398)) (node (node (lf 6644080675) (lf 128653061865496) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 69825498701855) (lf 3277077))) (node (node (node (lf 647185) (lf 3178833) (lf 647185) (lf 647185)) (lf 1417261) (lf 129206509478091) (lf 13208364209916567371814)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 680003) (lf 131407411994831)) (node (node (lf 10537361557) (lf 14630469639) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 990912328639266970) (lf 141304358969569)) (node (node (lf 1351717) (lf 12080185396) (lf 1351717) (lf 1351717)) (lf 17248493745) (lf 1144037465621479630) (lf 3211553)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 15033172040) (lf 11745435815) (lf 11745435815)) (lf 15235326147) (lf 141302345490641)) (node (node (lf 401425) (lf 3195229) (lf 401425) (lf 401425)) (lf 3154468903) (lf 761933) (lf 15638257833)) (node (node (lf 10330428900450345582600) (lf 1089553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819259559) (lf 119311307415701) (lf 679987)) (node (node (lf 6375858207) (lf 12482723857) (lf 6375858207) (lf 6375858207)) (lf 16980091067) (lf 123709890977997) (lf 3260675))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 89464347826477860678565896) (lf 136354072559706) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4899528771) (lf 7181459491)) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715651750) (lf 7449731143) (lf 129207851638955)) (node (node (lf 10404224882845128286226) (lf 15033171973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622837) (lf 123709622493337) (lf 2072701)) (node (node (lf 10805829785) (lf 16912449553) (lf 10805829785) (lf 10805829785)) (lf 1564859) (lf 8265136760400524181660) (lf 3293453))) (node (node (node (lf 368645) (lf 3342661) (lf 368645) (lf 368645)) (node (lf 102815948431523) (lf 139654620758136) (lf 102815948431523) (lf 102815948431523)) (lf 12101424440460528091144) (lf 15571108004)) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 1482931) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 1286173) (lf 10200743943) (lf 1286173) (lf 1286173)) (lf 34638710399003) (lf 12765561280206010400794) (lf 141304358756543)) (node (node (lf 6644129827) (lf 98967321215016) (lf 6644129827) (lf 6644129827)) (lf 12819341497) (lf 69825364451407) (lf 3277079))) (node (node (node (lf 647199) (lf 3375445) (lf 647199) (lf 647199)) (lf 4094042157) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 93089501971846011145191444) (lf 14698586323) (lf 140203773452495)) (node (node (lf 12684894365) (lf 15435874311) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 53332555817037) (lf 17249067233)) (node (node (lf 10773132750418740527108) (lf 126455917625396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1153025970829394080) (lf 1144036915530023070) (lf 3178789))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 12148088997) (lf 12482838586) (lf 12148088997) (lf 12148088997)) (lf 5033730115) (lf 1585320401457348688)) (node (node (lf 1695889) (lf 3539285) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608667668) (lf 981901281160872082) (lf 16040730801)) (node (node (lf 8117414157133615939732) (lf 16644104312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 68725718605853) (lf 17249050849))) (node (node (node (lf 1089541) (lf 3309873) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 17046683720) (lf 15503581351) (lf 15503581351)) (lf 46734143692867) (lf 9445746397716005191888)) (node (node (lf 1712273) (lf 3375457) (lf 1712273) (lf 1712273)) (lf 7449600047) (lf 14832771277) (lf 1908905)) (node (node (lf 119309428007061) (lf 11275378728) (lf 119309428007061) (lf 119309428007061)) (lf 104465954029718) (lf 990909030104334484) (lf 15168323762)) (node (node (lf 12819095707) (lf 14228267092) (lf 12819095707) (lf 12819095707)) (lf 16980091061) (lf 121510733455517) (lf 3449251))) (node (node (node (lf 1368199) (lf 3162431) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6912794691) (lf 1859747)) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 14966989007) (lf 8389484621)) (node (node (lf 120407194837147) (lf 15704563818) (lf 120407194837147) (lf 120407194837147)) (lf 16711622825) (lf 1117015867454554264) (lf 16980345020)) (node (node (lf 15100813469) (lf 98966247473176) (lf 15100813469) (lf 15100813469)) (lf 1564831) (lf 1826911) (lf 3260687))) (node (node (node (lf 1679505) (lf 3457353) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 1663051) (lf 61029942616163)) (node (node (lf 117108257235091) (lf 3408249) (lf 117108257235091) (lf 117108257235091)) (lf 1466531) (lf 1008921229322190992) (lf 16040943791)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 32439015923739) (lf 121510733373595) (lf 1153061708313116862)) (node (node (lf 15235063971) (lf 123156577386536) (lf 15235063971) (lf 15235063971)) (lf 12819243169) (lf 123710025195727) (lf 3473689)))) (node (node (node (node (lf 548899) (lf 3408169) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 126456320278586) (lf 56627600613411) (lf 56627600613411)) (lf 5570617411) (lf 1585320401323032608)) (node (node (lf 1433759) (lf 3473751) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 6241755211) (lf 66527500754985)) (node (node (lf 18143619768341) (lf 3506559) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 1531274456545771588) (lf 140753462165680)) (node (node (lf 4228128799) (lf 17046757502) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 68725987057741) (lf 2105569))) (node (node (node (lf 565253) (lf 3473717) (lf 565253) (lf 565253)) (node (lf 57727649128487) (lf 128657088397396) (lf 57727649128487) (lf 57727649128487)) (lf 11953868503918561476612) (lf 9445746397715736690848)) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 5436465227) (lf 7449960523)) (node (node (lf 7969822186296669536392) (lf 12483338298) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 6375923735) (lf 25233924152)) (node (node (lf 14966841503) (lf 15033573472) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 139103322218709) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 113263053914246) (lf 15772442819)) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450153) (lf 16040714443) (lf 1957999)) (node (node (lf 102815008776339) (lf 16912523388) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 52233044189259) (lf 210015244632158)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 12819325103) (lf 8523620447) (lf 3178773))) (node (node (node (lf 918828892453732484) (lf 3260747) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053944579064430763) (lf 12175328513094859710530) (lf 56631493189671)) (node (node (lf 99516339658901) (lf 3506553) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 5704933443) (lf 17114718415)) (node (node (lf 6241361941) (lf 1105992) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 999920078253867210) (lf 141304359002337)) (node (node (lf 12013887651) (lf 138549740404776) (lf 12013887651) (lf 12013887651)) (lf 17248526521) (lf 140202833862815) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 139650460008506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 13356277955) (lf 123710025212065)) (node (node (lf 1187857) (lf 3440987) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 663629) (lf 1621361843598065704)) (node (node (lf 10330428900450345598996) (lf 1089543) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846777897163456660) (lf 121510330785989) (lf 140753059315888)) (node (node (lf 6375596059) (lf 11275477032) (lf 6375596059) (lf 6375596059)) (lf 12685107381) (lf 105180088500219139439820828) (lf 3219847))) (node (node (node (lf 1613957) (lf 3227961) (lf 1613957) (lf 1613957)) (node (lf 89464347790445215167578120) (lf 123159932829786) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 954875284410613892) (lf 6913024067)) (node (node (lf 5570224147) (lf 3309923) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 5302214727) (lf 7181262891)) (node (node (lf 50031738724379) (lf 14228168788) (lf 50031738724379) (lf 50031738724379)) (lf 1515701) (lf 188022797156374) (lf 140754200363224)) (node (node (lf 10625473221738958618640) (lf 15704662122) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705567) (lf 139103053717709) (lf 3195149))) (node (node (node (lf 368657) (lf 3195205) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 138554169589866) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 57729796874311) (lf 15235326117)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 1712209) (lf 69826438324303)) (node (node (lf 837756402579759250) (lf 1187847) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 12765570287955625001034) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 136349643374616) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 6376087631) (lf 3162391))) (node (node (node (lf 253959) (lf 3211601) (lf 253959) (lf 253959)) (lf 3020251173) (lf 120410282221763) (lf 13208337187768711561254)) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834773) (lf 679955) (lf 131407411994799)) (node (node (lf 12684861595) (lf 14630838362) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 999919527894007962) (lf 17249067257)) (node (node (lf 29139809902627) (lf 116560312827956) (lf 29139809902627) (lf 29139809902627)) (lf 855787295642878112) (lf 1008928926708908190) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 15435874376) (lf 15503532199) (lf 15503532199)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 663569) (lf 3277149) (lf 663569) (lf 663569)) (lf 4228243499) (lf 14027432139) (lf 16712016103)) (node (node (lf 88520954929301) (lf 1187973) (lf 88520954929301) (lf 88520954929301)) (lf 855785096216887446) (lf 121510330671253) (lf 203416228479026)) (node (node (lf 10805829787) (lf 12483436602) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 139103322218715) (lf 3285391))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 138553095848026) (lf 97318121824421) (lf 97318121824421)) (lf 56629748359235) (lf 13060772241828601151522)) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 7449862223) (lf 130857656139978)) (node (node (lf 10404368998033204142098) (lf 15033475168) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515689) (lf 136903762026649) (lf 208915598639164)) (node (node (lf 123705863954585) (lf 16912621692) (lf 123705863954585) (lf 123705863954585)) (lf 12819325103) (lf 9298167940976811344028) (lf 3326221))) (node (node (node (lf 368669) (lf 3162439) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 139654889193596) (lf 129204227498147) (lf 129204227498147)) (lf 99135754491495030974873608) (lf 127558517031076)) (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 12396644407632502292496) (lf 13503516619794991923246)) (node (node (lf 2214830107) (lf 10201653272) (lf 2214830107) (lf 2214830107)) (lf 33539064487963) (lf 12765570287405265141786) (lf 140203773386943)) (node (node (lf 87650737709102135901454371) (lf 102265856147496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819341489) (lf 69825364451359) (lf 3293463))) (node (node (node (lf 647215) (lf 3391829) (lf 647215) (lf 647215)) (lf 401453) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 1677910035) (lf 3473789) (lf 1677910035) (lf 1677910035)) (lf 11363464596172608782372) (lf 14295916739) (lf 140203773452463)) (node (node (lf 14832378013) (lf 15436144742) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 68725987057755) (lf 17249050873)) (node (node (lf 11342749859) (lf 128654940913716) (lf 11342749859) (lf 11342749859)) (lf 1153025970560958624) (lf 1843297) (lf 3195173))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 286727) (lf 286727)) (node (lf 12148121765) (lf 116560715481146) (lf 12148121765) (lf 12148121765)) (lf 5570601027) (lf 1585320401457348640)) (node (node (lf 1302663) (lf 3359063) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 1679437) (lf 1071983720075411622)) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (lf 103916265447589) (lf 1744981) (lf 17248886961)) (node (node (lf 1302559) (lf 16912449543) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 53332555767885) (lf 17249018081))) (node (node (node (lf 73733) (lf 3375413) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 119860995244116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412128323) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 14832738501) (lf 16712016041)) (node (node (lf 6789122479188201341064) (lf 12080021509) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465551376534) (lf 990910679573102740) (lf 2039929)) (node (node (lf 14966579355) (lf 14630469649) (lf 14966579355) (lf 14966579355)) (lf 16980091053) (lf 139103053766861) (lf 3482023))) (node (node (node (lf 1630343) (lf 3277119) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6912860231) (lf 15772475619)) (node (node (lf 14161207443) (lf 3457387) (lf 14161207443) (lf 14161207443)) (lf 1450159) (lf 16040730831) (lf 8389484589)) (node (node (lf 102814874558611) (lf 16643981317) (lf 102814874558611) (lf 102814874558611)) (lf 16711622809) (lf 136354006204568) (lf 140754468700348)) (node (node (lf 15100813465) (lf 102264782405656) (lf 15100813465) (lf 15100813465)) (lf 2089151) (lf 6510338139) (lf 3293455))) (node (node (node (lf 1417373) (lf 3490121) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 58829979623499) (lf 61029942616135)) (node (node (lf 99516339626131) (lf 3424633) (lf 99516339626131) (lf 99516339626131)) (lf 1466515) (lf 1728595) (lf 17114718439)) (node (node (lf 4093911069) (lf 12482723847) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 122610245066907) (lf 140203706269886)) (node (node (lf 11476983971) (lf 126455112319016) (lf 11476983971) (lf 11476983971)) (lf 17248542897) (lf 140202833862875) (lf 3490073)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 128655343566906) (lf 56628003282983) (lf 56628003282983)) (lf 6644359235) (lf 123710025212121)) (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (lf 846773498580123812) (lf 630859) (lf 57731273269289)) (node (node (lf 18143619768329) (lf 3539327) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571348) (lf 1531274456545771540) (lf 130857454665904)) (node (node (lf 6375612447) (lf 10200743953) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 1122437) (lf 3506485) (lf 1122437) (lf 1122437)) (node (lf 31338833174537) (lf 136353669906516) (lf 31338833174537) (lf 31338833174537)) (lf 13758931139) (lf 9445746396616225063072)) (node (node (lf 5570207763) (lf 3195235) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 5436465223) (lf 7449960491)) (node (node (lf 7969822190145161576584) (lf 589829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 188022797254726) (lf 206716307046456)) (node (node (lf 8191210140627843104918) (lf 15435874321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298010295745849426076) (lf 123709890928797) (lf 3178761))) (node (node (node (lf 684626317392527492) (lf 3424579) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831894059) (lf 138553901154406) (lf 58827831894059) (lf 58827831894059)) (lf 126457663250566) (lf 15772442787)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 14966972615) (lf 69826438324327)) (node (node (lf 120407194820755) (lf 17046683653) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 52233044189211) (lf 210015244632126)) (node (node (lf 2885984291) (lf 123155503644696) (lf 2885984291) (lf 2885984291)) (lf 12819325087) (lf 6510338079) (lf 3195157))) (node (node (node (lf 253969) (lf 3342667) (lf 253969) (lf 253969)) (lf 1053944578930204834) (lf 113813212455107) (lf 61029808136231)) (node (node (lf 117108525703317) (lf 3539321) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286643) (lf 5704933395) (lf 17114718383)) (node (node (lf 6241624093) (lf 14227767303) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 999920078253867162) (lf 17249067261)) (node (node (lf 15235113123) (lf 139649252048936) (lf 15235113123) (lf 15235113123)) (lf 12685025441) (lf 140202699612367) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 14227767368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13624713411) (lf 123710025179345)) (node (node (lf 139273) (lf 3490139) (lf 139273) (lf 139273)) (lf 4228259887) (lf 6241755205) (lf 1908967)) (node (node (lf 10330428896601853558792) (lf 139269) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416606375) (lf 121510599237829) (lf 811091)) (node (node (lf 4228112407) (lf 12080021521) (lf 4228112407) (lf 4228112407)) (lf 12685107373) (lf 105181121517887267174711324) (lf 3227907))) (node (node (node (lf 1105927) (lf 3277113) (lf 1105927) (lf 1105927)) (node (lf 89464347826474012186542088) (lf 126458467762266) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1630279) (lf 6913024035)) (node (node (lf 3422773267) (lf 3359079) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 7449731147) (lf 61030076801099)) (node (node (lf 50031738740763) (lf 14630469637) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 1540282755110715414) (lf 140754200363192)) (node (node (lf 10625756950164884652048) (lf 16643981329) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1432179320012783646) (lf 139103053717661) (lf 3244301))) (node (node (node (lf 630801) (lf 3227973) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 139653681234026) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453641) (lf 15637979301)) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 53331750412361) (lf 69826438324271)) (node (node (lf 981871590655615122) (lf 1105937) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399027) (lf 12765570287955625000986) (lf 141304358887647)) (node (node (lf 3422871587) (lf 138548666662936) (lf 3422871587) (lf 3422871587)) (lf 17114325167) (lf 8523604059) (lf 3211543))) (node (node (node (lf 647175) (lf 3293521) (lf 647175) (lf 647175)) (lf 368683) (lf 129206375243971) (lf 13208364209916567142438)) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538930286613) (lf 6107586627) (lf 140203773485263)) (node (node (lf 14832345243) (lf 15033171975) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 1810525) (lf 17249067233)) (node (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 1153025970829459632) (lf 1144037465621479582) (lf 3293473)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 15704342600) (lf 11745419427) (lf 11745419427)) (lf 14161633475) (lf 141302345474265)) (node (node (lf 1187977) (lf 3342685) (lf 1187977) (lf 1187977)) (lf 7449468971) (lf 13758980293) (lf 15638257833)) (node (node (lf 119307280507029) (lf 10200743941) (lf 119307280507029) (lf 119307280507029)) (lf 104465954128038) (lf 990910679573217476) (lf 1859795)) (node (node (lf 10805829783) (lf 589841) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 123709890977949) (lf 3326211))) (node (node (node (lf 581639) (lf 3506491) (lf 581639) (lf 581639)) (node (lf 92919941079177) (lf 139652607492186) (lf 92919941079177) (lf 92919941079177)) (lf 5302198343) (lf 1892579)) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (lf 1369121227842879504) (lf 100949364644900102929465414) (lf 130857656139946)) (node (node (lf 10404369013426501156891) (lf 15435874309) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1515673) (lf 136904298930329) (lf 17181941980)) (node (node (lf 15100813471) (lf 17046683665) (lf 15100813471) (lf 15100813471)) (lf 12819325087) (lf 9298167940976811278492) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3375433) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167038635) (lf 12101532526851584983048) (lf 15168209060)) (node (node (lf 83417800140907063963435012) (lf 3506547) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170915) (lf 123709085573325) (lf 16040943847)) (node (node (lf 1946378261) (lf 11274616839) (lf 1946378261) (lf 1946378261)) (lf 33539064422427) (lf 122610379350227) (lf 140754603065566)) (node (node (lf 11208532131) (lf 11274879016) (lf 11208532131) (lf 11208532131)) (lf 12819341473) (lf 8523604047) (lf 3375385))) (node (node (node (lf 9961593105864873607174) (lf 3424597) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 368677) (lf 129207314800843) (lf 1071984270166999238)) (node (node (lf 2080579607) (lf 3506557) (lf 2080579607) (lf 2080579607)) (lf 11363464596172608782356) (lf 14295916691) (lf 9372022478413690945710)) (node (node (lf 12684861589) (lf 15704342535) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 53332555816989) (lf 17249050873)) (node (node (lf 11611185315) (lf 136351522422836) (lf 11611185315) (lf 11611185315)) (lf 1153024871049330848) (lf 53332690051153) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p2457713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c01580290cda251c1a28acb064a0c8c49382cf0e420b8c39b892b063a0c1414d8827127e1eb434089030d9a1d643a7894e8cdb03ec0c8811100b6248c3cc82cf0416016448b800112222c1c193892705a224ac09d866d07a21fac255894f0f2a1f04396807f11c60a8c58b47998222016c491820b01f600ac0148b0716290856491820b005600a410a8947068a2b2c1918325124e0b3c17183b112560c7418288290f4621843cc829b127d1e6601680270d4229bc21b845f125d0c761c1838912961dfc3a0429b80b2245c0158029000600044888305104e1eb441c888706ce0a6c1098805100e1e543cc87eb0f8604f4569807e842b0854491820b00b2000c000891107620a8410988050f2a1fac09d836106b62b1449382db066e0c7210ac92304160164001800112222c2458f8215100a1e5458387eb124e0b4409d4b1f96121c6c39788e30f5a240c45b88870e322b0c58f4b218b3215ba58fc2cf00b2245c0008911160e0c9c49382d1125604ec1e887eb129e1e543a787c1163b1b6c03f48318f5620c2584cb09160e249a58dc6a50cb52c661668248961f2c3c43e4b178f5a240c3a74b15924e2c4e1808b1190522c3e3d18b0d91ca1cb2585c3a700d92c2601580290e5e239447c882906012c1e16d833706452c163d488829607220c456882e960323e443e4aff8e9e2bf64718afb920a240a57cc73115ef19c457acabd11c52bce2be873c95e311043384add90ca08b646a88ea80b7044407d822d00b61a24572894704162b7449582e306820c8a56ecadd104e1eb441c8acb124e0b441a0832507621cdc1b3877f0712252a577c74f15db240c3d68aeb91c61cb2574c913004a0b9c172802295cf23844034ae58d2224ba1b2c3410e6d016e116820b0222064407d8059122e00ac01380011222016c4a383650476202c40687ad0f46240c4148add125604ec171866d0fd60c9c255879507620f443e0894f00fe0a8c3a74add95962b8c4934acd85a20c021b2c20b15ba0a54565892700b2245c000891106ca01fc3e087950fd604ec1688acf159a2b1e1b3866f8f5a20e21b2c4ab06c919b6171866d064d0d9648c891306820c941e283c30125016e088802b004e016c1b2466d9232244c1e783cd0125016e14a8111032203ec02c891700060004488805b00fe1efc3e087c30f221e543cc87f10fd6201c398813d042e238c3d6888711ae240c278820b00b2245c0db85c70a5e19bc336874d129e0f1c19382cf0e39016e0c88ae5158e0a540c8805b00b2245c000888715a604f43f4879110420afa572c29500b2000c0008911042e200c40287910f2a1fc43f58731027a238c27885d50f5a221c44889030a5e12ec25a874d0aaa253c2bb8059122e06dc2be8aa712952b8e1688ae1805600a41804adf86821ce256ec3b106820c92567c2bd03620e0c1c4894b06821dfc1ff436584760d8e567881086bf117c129881285f7117c129c7a910cd08b6105829b045a0d8c129868f125d094e0c8825306be0d9408880fb05f52b6e1e3894e95b316b439f4ac3888e14bc25e867086c708b40c8829b04a60d7c1b283630416044407d8059122e000c0008911127e085c40288070f2a1e643f587c3027a01fc2ea84f105f61a2431f86810d061b343738437129e14bc3aa879d911623a448442fb805600a4013823b101a20443d187a7105223ac17d422d83220a6c129835f06ca0d8c105811101f6016c02c891700060004488822d0f3a04f42788ac3159a1eb444388d715a601fc3e087951032095456bc6330e392b56497844308bd2b4e27885d5088e14ba566c02b0052209c47182fb85f62b344934ac38536082c48b802b0052000c4888217100e1e643e1807f0956175456989471596249c17d88290f4621845614ad39232244c56289270e620b6c47183270f5a240c3a88ad295872b0c4974ad3929e0f641eb809295a32194567c7a711d61cba563c7ad11c61cba562c02b00520bec3978aa1954220a2561c02d004e2b1240ec3a507fd1e76116829b0416044407d805b122e000c48887eb0fde1e543ce87c1100a207403f8255158e249c56188b70f5a238c566cacb0e62251a565c2db06760c8a564c76f074a1d02563c111005600a417d88270f5a22dc5614ac588be12bc2314ac38006244410b84470c661b44338425380b6016400180010276094c3f78ac1919e207255fc2d107120bf255ec905116d2aee253806c957310cc28d831307462ade1d0806c956b128439f4ab3880a122c235842b10d223c44294aad89a22ab2558c6fd09a2024a557c2b90dd2024a556c2b901252aae3258022955309841c04aa78ede1cfa552c50d086e108c2104aa38c8a1c92550c8f911c92a7e46a88bc950f2a1c2ba4a9d819e143a54dc3d106f52a660a9856e952f14c42878a8f951e221a54ac3d10ecd2a4e171837a952303542874a8f8f5a21ea546c7ad110e14ba545c67304160c9a544c71f0832197a543c5030a02008a542c5a700d92a0e1718378950323cc3f94a7f8f8229f602f87950f6929ee3c7800e94f3193424086c294ef003c02f878f11e21eca53ac7bf11e221ca539c47f0bde15b2538c2dd072a0dea537c72114c529b623d842094d7003c03f879311e61f02534c7c100fd299e3d288fa94cb106c20b86bc94c708743414a6183e6197a52fc4310cbd) (ReplayFast.packedGroup 6 0x20a440887e706020c1408d82cf070606c41908327067a082c4918231057a1de41fd466d9502226a02cc02b0052009c39688e511da1e8c3d488290fce046c02c892706022b8c167892b167a0eec19e83271246082c572875880b31cb447587a71022238c3d6890300b2245c015802712220b6c3cc833507620c8c3a8874f16da082c2ef81b70fe21e443df866d00fe24fc14c821d167d2b3e2218670959b18fc3924acb8c821c923a1c59d0e8522de5b3872911c61eb4481874f0d9e250c10286a510cf190432d47958faa23c43f844b189622d62336c2db0cda0ec4193832104160cdc3ca483986922d0202dc34900b5202e2d687468f93135422d46a1805a00a435047a185ba0e54186435f80fe1e843e4400180020ca43c4835f01f60004194878915aa1eb439c8903101624ec497853912662cb41e3894f0e6e1a241d8802d004e2cec43e87a310c22dd2405cb2d078e253c1d88b6c8fcb0e241b44353840a092a19dc8b7120a217a000c027005203ec000878906822cf4495833b02361f944938341167a24ac16887370d1200ac01480270602209c41487ad0f4620e4406886116860d4c1058923064a08ec1d88acf06d11f9607d878906821cdc344802700561e6456583b1078e082c4a78235124608dc405892e867700ac01487e10fca1e8c3d388291022219419d8acc901700b4013880b10261eb43d4890310ce2dd63a8852d08bd2da639086be96a321f447c88a6950f1e9443148158db21d323d5c7ab11dd203e34487148f5708dc3d58814800723a44074001800603ec0008947150e0ec45b48b5096e701b45b2c4330cbd2a1e0998b5106620cbc49189271232244c3cc8b0707860f1c1e28219043a253c049893f16ce244c012872911c61eb4481874f0ea21b3c2e285d7128624dc23f8a8694cf0f1c3cc4001800603ec00083b1165a249c1a08b3d12561e241ad873716ca0cac5b947df94ce20aa000c00301f61f7c1948001129e1dd41e38b2d06bd2dce353892285f70bec45f400181f6000c3ef83290f122b543d6890300020d7e493832b124608d63538736800303ec565820b0e6e1a243538923125e0644016802b004e1d44000852d06be08d256ac32915a90d4e1a9873695ab217c39b868915aa1a7449f4ad5805a009c56a43538d1200b4013835315aa24fa5b8cb3b12652dbe1c183608fbf009c014811b0fca1e9c40888650fbe1eb44818b6f0676249c5b287e10f4620a40158341167a24ac1ae8300967b0eec59e4b35843a1a0219dc02d0056009c565833b04161cdc3448237166a24ba54dc2e315352dbe3c587751276253c5b6c5cd0ea1000602c8917000224443a8874f0bbe175c14c834496d71bec3af4b6986520cbc19082db124d2d9e345892e96a300a40138b50959b2b344934b65805600a4013811b060a2d8e5aa87e096c30ad404947a58f4a22a25afc8830e7a1ea447f4b5d8ba22d6e3058b5989661d325abc34d0e712d5647c882896a71a2c3974b518e5a046c5a7c8ed169322b43f346798d9e19e25a2c7a511cd1fa647887e8897b1d4425e874e8fd70b741bd434580fe04f43e0824191e61faa001c19101f6044400181b1068a24ec12083b1078e253c2e68b13128e0d043a889030f5a202c42f8789168700b401580270e6e1a2411b892f1246117c2218353127d2cde3518736962717345a64241805600a40138b13128e0d045968321064a249c167830110521e8c406878907fa1cdc15e8241167d2c4e0158029004e1cb447288eb0f461e9c414881116261e64493830507060fe41fd833d057a2cfa589cb1302662d2449582e306420fb41bd4b1382661e0c5a18927155e0b3c168892b07360dea557c02b00522c4a1a2c1b100b2245c00085fd036e1fc43c887e9027604f45a283c7129e175c5a789470f162abc4a5802b068a2cdc55f8926955f1e2c0158029155e249c168834506012d3e1e3894f07622d363968afd0ea12abe3c2891912260f0c1e28093074a0b6c19a83ff061a0c8c0ef823d044e138434b8aaf0e152d160158029168a251c1a0878b165a0fe44938383068a0c125a2cb4516932d244a54b4b8a5e12ec3a64b4980561e644938b11157d2d1e3d689030ea12d1601580290f0a2d0c49382d116252d0e1d2833507f12d0616683fc967f08c44914b3d85c60c821a2c02b004e20a441787a30f5220344418b3b126614e439c8735068a1a2411b8922967700b40148b2e96730e0c3a04b37805a00ac014802715960cec39c87370a721a24499892f09d2144443e87a3101a218411b8b3588be248c221821d127d2cce3c0873e966310cc0364b2f89d21442596c2db06760c82595c7a710212ca623f857495270e6c5494b2787361d02350c5890a250d4e35083530e6d2c9641387ad12061d32591c5c50e992c863738760963f16d439f4b1d8e5e2c5e39e8b1591ca2c2647c88f6958b17143a84807878229c2402c5c90ea11e6616d833506411e56491868d0eb300ac013836386c608da116c22d102119b648b89110e5a238c3d689030ea21d3c25e8b1c86c30814186431d8c7e0856102865a80b70b341ff40038222064407d805b0006085214dc4fb1641000e491820b00b2000c000891107620a8410988050f2a1fac09d836106b60c941a2894700562c1c4938b1105f9085607d81910222016c10a86891246)) (q (ReplayFast.packedGroup 6 0x30a63ba80a301420f1c613c34107f9307660e8994984b220c1fd4c2187121cf260ecb991361030e60e8779018630742bb8c2098470f443b04c21937a028c05083c707fa0fec1948341070626e458b872c983f1b9c37089b10c6626d2061c0c3010a02042d185ad0be930760618085010217e42cc85fa983702940518bb70d121cac3d6c8e30f5a240c3a686cd0e2130660788130982f2a0439e4c138146028460988f50f5a240c60ac75107620ff2609c0a301421cf41c183fe98232d9c3a64c0f8c0e1cf4606cb09114d302e3198670980f03ac1894c01814a028c3884bfb8d3a1c525ecc6cd0d9e26c434b8bc3814a028c3874b0f8efa1a8c38a4b0b9616265245dc7830e291e8e3d287288ed324242a2c8e911750d4e587850e8187021404080c306a617e2061c06500c2030c2e185e70b81030e040808506a617d42b089a5018615143b482e513721c842e2857712b2247417380230f461cb4552c32917851e8e27488e311ca1eb43d1888710fa2a94297476986821da459b4ba580c624740f182088a8b030c3928081010a0d4c2fa85631802028c0508959123a1dbc321864500462f642a28ba5024a04840664bd986822f0e3b78bc296af0f1c3b04aab911223e446c460f92b224743248aaa86a7183c1a9476d85b62b321a9cbd9134a2d5c4dc876d0aee2fec4c88c050146027c394872d0d120ca4197833113320d4c4ca4c058146028447287a310fa23dc5f880db13320cd41ff8383074a1cf44de4c0197b226945ab89b90eda15dc04280810bf22fec4c88bff0e5a23943d1887d17e2036c533899897ff028c050832917492fee050809f025e04a41a88329019e26545f8887d0f462394600872e97b30214040806500c2184c2fc876f0b851e963d288e696af0214040806500c22b7c30985f90ed2170a441c3830e791ea63d4888317e12a5e2748699134226c422187e78fce2fc23b6c9a50b8a15dc042808100ca018454b85f90b861db44dc876915bd1db607d84e90142027c3b68531019e221c5fd87ad1332238c06d899102620d441948c04952f03ec4d284e90b8a15dc050809f0c262d5c4cc8a97137214c43b68887019e036c3d6899111c62f640984a97934a15dc2e2861316ae266407d84e917fe264406d8a9697ff028404f8061123a040c1a380f902612d5e5ff8bfb16ae26e25fdc0fb09d214c444387ad11c62fec17081031322301c4d08311040a2654604c33117ed301e1948337180b1cbc4ca8c018d2226825fdc0a1013e02044ac8bfb02112ffe07d80cf0edb13a454b40c3810a020403280610abe17042fd85bb0eda030c3a04bf980b2238a5fbc6910e5d030e2af8c0100ca01842dd860f0b82020404285fb0eda2fdc391871f134a17142bb83c7018626445fc832117fe221c3d6887b180a2ec44cc4c0589d20c1c44387ad10f61434601c4230cbd2ffe3b08383010625645ff8999060e0c9c19b82270cf6196a5ffc4e901b62fc45818bfe9803020403080cb02ad2ffe041806306520bfc168852f133a0e0413586f113622ff622189a097f302044ac80c70211030e38f89a50142027c4ac8063123a2fe406181290262031c01183430832082432f4ae595ca223a5fcc0a1013e2fe45fdc33902612fe627480a1013e033c5f8830910f604bc3d680fb17f1030e030891d018603e25fcc8870a612fde010801d0abe14125facbc90e992fce274850c97e313a42874bef959e26c25f6c0a3013e0ca45854beb84461a1a5f4c2230d05146603280610a3216ea5f3c4850ae92f963b5874097c71b3c3384be18b9a1d325efc4430ce92f76344872897b71b3c3394bd986521cb25ebc5770a492f56279879097a71e043a34bd189da13bc53b4bcf85be0b840114bcd92aa246404a80d301b229da5e5c5a30e7d2f26366870e978f0ec4193479391e61e4a53fca7f00fd11ae35c848f08d52f163d688e30e512f0e05180a117492f0606b82fe965f036c5974bbf8ed61c425dec9b10dce1c425ddc7b300bd2ee62e2862a976f02940518714976b2c543964bb387820fea5d8c4e9175f036c2874a7b865e1cb23c8c79114f52eb64d88bab888614ba5d4c72901b62e9e4768b050a1d2e961e383fc9747036c17f48d180fe1b743e388a111a12e864788868973f13ec2b74b9d8f062c7e3a08b1f07512e6e271871497330cf4585c21d04910ea61d48b0a972f128c32c4b95867a0c7a5c8cb91172716c439f4b918e7e1d042d98b0a971f129c21a4b8d8dce26c25c5c689006600d4498868f1713250432ec63f0cb92e1e39f8741074e2a125c2c32b1707012c08d4b818b9228ea542c5a915092dfe1e3876290530e94187480d901a20a25bec2db06452dee366874c96f307f45bbc6450cb52dd6472872896cf24245a2872896b323544324b4385b60c4259fc63f0cb12cb6218865896372c044724b0791062b9639587a911d92b6e146806c8e730d1c39c42fb85f619c256ac675151f082c1914a8195f623d2488c9471222000448f8347166d24463c48946901b23e440648b78f3a14ba408c8e911151f9e547852e80b32414443400181f600044a3805906620cbc49189270f322b6c5838799043a0ec445b893e8f4f01fc1db87c5119e211a3acc20516350166000894701fe03ec02c894f0e5a0f1c3cc8927005600a401388e511d623b43d187a70f52) (ReplayFast.packedGroup 6 0x32460188c9098bb127c62e4cbf85c631fa65ec783164d32ee23f856c997311fc3614ad78c5618940e3854691b323e446c8ad6996f11fc35e471389a613143894cb58e1a131c38a4235877608d2463c8d5118d32ce5a2872c9963080c1254caf95da2f82415c8e91055231647c88c48f8305c41fc47b599461b5403f87c111e61ed436386c500bd32b60d3837a9957138c31547bf8f7e01fa443c443110d32a622b8534994f129c32f4c0b8886302a652c46108c6100c2164ca38b1e32861c8873c993f174c3a84c9d81ae0e4417f4c9b82da0bfa3ddc05f11421eea64cc4f10a5d325e2be8a268f271e4c0074859914221625b4cb6906f1215e4708856992b07cc330485591e62152649c4370a69324605f817301f1323e0f481e706f1323636684370cfd322e367874c94eb29d403f4c898b923042643c26706f132160ce81710391221e6428670846b0cf44438a2f046a221c3c48a2e99070b3438648bd89e2289a443c33d05c60c7c10e8a2b19060cf4171831f043a28ac1058b3d01f61ca447588e311aa241445e8887142e110c33a8c858e2e14ca641c68b142d0d8619e82e3072a0d82640c20b01f60c9242ec8f110b931fe10e831e98fb088c1934c798d16110c63c872898f71cb463ccbf90a69311647d88a90b1e311439e4be98c962fa263bc44d098613443874c75856609aa2dbcaa105f916d62db85b500d916ce2d885b300d931ce2e5860b095e14ba638c3ed07c20c7a637c311061a05fc07b4c6d878a04141904c6b91b21c7217dc04b05f52d860228b6098d30f446294c678dde0f4c3b04c658d461982631c3d90ec53186155871098bf2614049441f8ade15c420f84848f7f23c43df4c5d882e1212555c71d155614ba5e2cbc5110d316e16882fc98b30f441934c57982a14ba62ac10d17e1312e3518c4a8f53036c3d488fe98a70b8c1934c5184ce1b0a5e7c91d12b22f3a627c0a501461b7c387487f91d221fa626c4810d79312e3c48bb68fc723a43f14c498e36143a431c8e910c530763458691183923de38086bc91cf239447388f911d223dc484873d07061c44366874f07620fea623c0a501461a5c38a4c4582ce181a621c6410cb1310632086fe987f0f1c3b34c3b8c82081432f46bb8d760e0261bc2e702a930ce171872495470b945514c2d8886306e2978671182b2a7c4464c1395fa1d32602c9b10d9e26d2600c7690e992ffe58a872a90cb23ac02588d510ca117a5fdc3b1063d2fbe3c589b88a3318fc33f4161818602940b080a100c2019428c85bf0f1a18b25e1c4f1175514663c1851918012e3621b852e961f1ca454bcb1b0a19240e17087248a331b340b089a90186029405085190dc21b7c4e089b1152e26e4587890313592c3e3c0862c952f02940518b0e920717243a68909117723a4473881d8e52187e34589a08a33029405185190d2e22ea28cc0a50146020c04286ff0ed61c5434486a30d4a26e44d0899515922664196872f11d6235445e8b8c869b2394397416182c226e403280610a3214e42e089a10a7e26444d289a909e2187c2bb881d1382175c481834d1331240e06d8bf1152e21ec4828887120614bc21b8443136218fc5bd867e903b0584616434d814602841a6881c8a0b0074010850495ef081418847c38f8601fa0b0c9a902c2175c4e085190c3e2bda3bec6890ef92e3636686e7183e2fba57bc9a1014a028c43ec87d0e21222e221853290fb1b343738c1f13621a2c221886995ee1ca2205cb150e51058628c861f02c227042058c1a8f6718fc3c7c6970cb1102e0b089c10a32187c4d48577081616b44d289a1065213c405180a10f1e23a44848c148f1f21fc44588e70a1a14bc3bfc4530e51102e19485190c3e15dc60989bc82c3146430f8bff02c10f6e07d812682c314644d484f10c3e030c050809f0aee1cb447288e311f2241443e88870a6203ec0b085ad134a2fc4067840b024e1d8c1ed874088172694602899082c326a427888e3120a221c298852f11ca23e446c889311ee255404a89190aee26f439e85550aae123c1c18161050212d420581330162017c3d98a9b11e226743c7886906ba003c236863b0e391df6389868b171914664d480c30142027c0308065135a16ec2df85190efe1df40938329134213c42e38bc313821dac61d875e978714f44dc89a1021630dc2bb84f10b8e2fec5b681970e9a0a943668955012a2f0c344873111ca238c47c89051126221c2aa85570a5e12d40588c2980fe1f1446787db02012fee484890311d2241444588e7114a14bc39884550c091df64d680a5014630cc4dc89a109e2171c614877d17f61df405280a31362110c297888f115a24343888b7b13811cce39983fc987b1a6439b4c3b8d9a029405186e7183e26c4221852f111a235445e880f0ce130e6352899498671c9c2a4477f81f630cc4e0877f186f17244aa80950aee042c27885311112221c44788f9120a22b444988a5121a155c303860516da1d340ae818909620a94613c07f0f8a233c3fa81b48eff30cc4e085c901f626442788531110e223c48288ad11c6243461b89b9014602845b683b10efe309a61bc0a301422db453d83b113320e9419a83f4986b0b6c3924c33818630c25f6c33117da2652618c76f16fd22ae45688aa97cf007c0a98be6985f1b843b34c2d985226e2615c63f0cb5))) (q (q (ReplayFast.packedGroup 6 0x32244fe86cd0a85244634482d119fa13c44888a450e522394471889300b22bec297874d0cd21a5c5204cfd8d12289c51d84e90e522394471889300b22bec297874d0cd21a5c51b491185a21a2427889110ea21d3467f83b507661b343318ce30a8633dc4bf89b319fa294a488c4f11212243443f8811168a2144455852f0a621ca401f8911145e333e2bc8cce99ff0b4434487510e9a0ed41d986cd0a861a5c2788a4d19ee26bc4bd8cfd8e5215e467dc8ed175222ac5c845438c821af439f8741156a150a1a3c6a3068e1cd267cc6b10aa933de5138a2b145a13c467145bb8c821cfc3a08659094e150e0c185ba868f1cdc1a3854299eb1e743a64cf381b615e428747c78f8e33c6351836499df20ac62d8ced83e6196a671c6330d9e224c483874c99bb134422647c78a0e26243e38a3d148e280452c89ed14ba13c4168832d0e5a23944718b551122224c57d857e8f8f1f1c4cc8929163d33663448c890d9e1a5c4fd47c799ba1f1c4928995163d1f1e4c48cf10f8e24245a28cec935313f421884208f8f33bc4488b5519c626a4283857f127a26b458f457f865a2b8c3a883b3076a1d3438b872d11c623b402c88ab0a5e14c466b803f081e19a425d857f0f8607d466c87c699e30b4467889eb13c613c45558893086e239448387290e9a1a2433386cd0a32279a678c2d119de224c27889a9927226a458f4cef91ca33b66728ce299b31e5c35b8cd899d70ed4674c3b314fd339e390832099cb0cb43964ce3929226e458f4ce181f60c8266fc13914ed1ce629e873899b71f443db457f832e335c01f83b30e9a12ec3dc87bf0fa61fd42bf85570c0e04d466d457f85a215fc2bd8bbb070a0c0c62d80a90656038266ec95113822c7a66dc35b036a0cac62d4cd98162157266bc09d0132182a66ac9a90036005c00c88ac99a70cb416884e90af21cb447288e311da2c04449805919a322ac2978ccf88921812666c7950aad003e215800f10b521763ea81008893103c257850f0a1a035422884910891214e1688892889310ac429885d0f2218dc2244ccb876630a2664c2e5044d331e44989068f2b062c09a8139036a1e540804cc5836a1e7c3fa486d836a11b443687f498d7171c4fb4bdb8fe206d25c8c4eb0af2181430384b10f721fd40da815d02ca155c287887f11292a4e2788530931b181c5ae858714fd26264c485cd0bae28d24c4ca490b8e28fa4c2ca450afa28ea4c0c0f307460c3a4bec331009608ea4bcca490afa28fa4bac1a103911a1e15982b703e10886110868692e3099c35f496d89961af24b4c63317b52596521857d147125860d381548bef00cc01883108be717dc04785f292bb06ac08449598c9219fa4abc09f00a124b63208c4c923b148c0c0851e9227011c0228686920b1afc47cc65f11d3078447448f38ac21af2478c2e505ce233a474c285041123863c28b90804724d401148df929a238246ec93d11bd236e4a488dc91af254446d48d5928a235a467c93111a9230649488ce916b248446048b3928222d2458c925116522be49688b0915b24e445748a187762a4a425c91d1159024e48d88a0808300bc0204037922a00da012c025109501460178050809f00bc027404d812e00e4026401b8036024a00cc0190125005e00b8092804725c401148e19312008a46fc979004523764c2802291b7263401148d79302008a46ac96d0045233e4b280229183257401148b592fa008a459c961004522c64b48022915f25d401148ad92b2008a450c957004502260448022810f021c0114047808e008a022c045004501060208022806f00dc011484b9226008a045c08b0045010e021802280bf212c02f400f9096003a03fc8a100fd21de45088768fef22843fb47dd91421f723e5c8cf0f951ee646787b88f3f233c3cf479b919e1e6a436c8cf10d91f1e47087c68f2f23843cb489b91c2230241ac8e110691ffe47087fe8fb323843ec47d191c21f423d8c8e10f6118f6479863c912f23cc44d486b91e621aa40cc8f310311ff647987fc8f9f23cc3e7484591e2211240bc8f1102d200e47888028fab23c43ea485191d22142209c8e90825224e47c8c6a912323e4449483b91f220ea427c905109d12fe48284be909b241444840bb909a02ea420c84d10811ef645687bc911f22b444b4871915a223a0eec8d503b91c7646f871c90a3236c38e484f91ae1c723fcc8dd0e3918f6457863c8f9722cc31e47c7916218f23e2c8b50c7912fe43884be8827213c20947bd90a2104a0eec7f903b902ee3e580ba80ff1f1c03f47b98f8a01fa02fc7bd00bd1ede3db805e8f3f1ee402f400f8f3e003a3cdc79b001d1e5e3cb800e957300d455c4cc38e5a291263bc04718ed2f9e2818be699831e0c5c346798c6619e263ec2e518f931b619f8c6c9563011c55842bf81360afa0dac099036906de04c81b681c300a407041fb805607ea0fcc02b03f1040601d8100842700f41094217807a085a224c03f089110ae016842a956700b4559442d805a10b2026c0270099137604e84dc89b7027426d40df8052037a627c697189d2e3e01a8b8e889b011c226444f808e113a028c04100a1139605284e481eb00c407a40f7806203da07cc03101f1013e020804e839302840e44aad808e2ab2084c043021110d601a8434844f0114113420980660822642c0a11909) (ReplayFast.packedGroup 6 0x2914196872d1a6b0cb4168838911ca238c5848b55107630846818c5b1a4e0bfc24d81f501aa14245dd87b70f2e213c3f488170c7204f412a836c9a670ecc1da83b10e760d542c48c2111ea23fc57d88ab1a0a0ca4196832b130626dc698c5cd1a5f181c3a68605036212cc1fc83fd0f7e0a2c3f883af02b606d2682c589184223fc45588f515f623ec5a2882b10fe0ecc1da82d10712316c69385bb15c20bfc0fa80d50e5a260c4db8ce9868e0dbe2e88d2e868f1efc6748a6883b30d1c0ec836f1401034e3df8a691a0a034c276835281a703640698ce99776109c3c9436f933224a45c341d9868e07641b78a469797196c59cc63f0c8229044c6c6cf148524f624b851086df26b449e8b8683b30d1c5e58b3913da29740ec836f13ad13b627684ef0f250dbe1b780db0656252c4dd898705a2152c1aa8a7b11ca238c4768b5515f622ac69385bb05fe0c041c181f51a6634dc1d883b507661b343a58d35131a205436a81b1149e29541fd863f05960b1c34b86bf0d02332e0f382688f5f0ed466541d993da0764196836e83b3152c4f681d906df33c452c41d98e5a23945aa810b129626ec4c38ce918b6252c4dd872d11ca2d542dd8987021633a41b783b3076a238c57d88ed1156349c41085d114d234143df8bbb0f5e34d419f83b111d62cac58082d1070613a444983f703b20af4118850d08520132674c72d11ca2d542dd8d2711da22ac4718afb03ea34cc69b83b507661d2c4104b3997960d1c59c89c112a22e1a59ccce9167233c41968d3a967333c46748d3f1a761cb44728b551671208669881b513190dbe168872d11ca2d5418080db01aa16ec6938ae111da22ac4718afb11d62cac41d874f0ea2174c2e88d491a6a1efc53487af0fe220845dd82411a0a06d409e860d06de13640ea804d057e08c26a4c299053e0a8c118836f046604f434887ed0f6201326a3c097013608ea6a2c27706d9350e14c82a30465350614f8a7e9a7f0b442a5802b03ea07dc69d872d11ca238c4768b0116aa2bec4558d271a7234fc69b8d330e960ed41d9898d1a6206d406d8d350962205436a86050b0e2f443dd87c59126144420487c49a6b1cb44728b011a6934fe48a8955170d34ce39688e315f61d442e885d30e9e23945aa8d2710762c040fa802b05a234cc41d8b0103ee07d401582d10b0e34145e887bb14d2224c36b86db053e1f14204836705f2144269cc91b012a2e1a699cd331a7213b42868d3d8812224a69cc79b0f2e1fbc3e1813d1a7134ee4a489b9170d34e614f836e9a6f1cb44728b551a4e238c57d8b010e9a1d3c2e985d1076634d63df87c314d22eec68284270f2e34ce27780d506a5109e27684270a1934c63f887f30f7e3414697c4b10c0934b6276863910a134ae27485309a5313a44284d2785a20e1c06e82fe9a4b1ffc0fc4ce9924a26545c34bcb868e33c45e58ce914b9348e00d8017008933a62e68ce89a3b0bfc0af83689a27123c35c4ce993da29646748d118d22288a674c9ed065a1cb44718afb0ea20ecc1da874d11ca2d5468188ed115623ac5ac8b2b1076152c4dd898705a2346c68882fd05fe07d468e8d1314aa19046908a69102a33a45274d218482206412a836d1a3f02ac09e4d1d8ea20ecc1da874d1376261c0b6815f02ca344c1b6860904aa12c440c8a689a231d441d983b5070e344268dc6cd13da07cc68d8a550c8223a435f4d1b8d9a26ec4c386cf0daa293c3df86970c7e208434082bf041608ca688c74d1a3620546884d1b929626ec4c3854b14d21efc53e87f11a262954320865f1a33108c51184d90b2e118c02581b49a2f190432f4d158096118a689c6cf1a23293c687c63f19d31a5c32d4597929626ec303860b0926017c44f859697972f2c6744d0d853e0d12674c935134a2e1a245c4eb0e5a23944718b0111222bec28685570aaa1d443a68137091612dc6744d0b8dae1d3a684c4230a21341e2118a609a0b162c2c38a7c9a070cb42ddc2d10b752f460fa81f717a1340634c865c99ff13b4277879099fb161c4884b399672316a67dc4f90f2d33de4d7897b14fd336631c8cd389ee224a668c1b50c19333e107820d14d52e46609872a9223136430247c7884619623cacb9709c916ee1c281f705f9073611d8239039a085a1a3c9890f8e0d1c5188a3d148e28044c389bb129627b452e84e90af20b442a18751076a0ecc6788a59065a1cb447288ed160222ac28780db1721150e2748909121a21fc4088cd110a10d1e4c483470a86296c524894f131627bc5198a3f19a6280a2a1c3471312150c2dd891113ea276c4fc89ff13ee27f42748579199e2424483890d10222d1444888ab0a621cb42ab860706621e52667c74d0d9a1b3c66c89fa922326241a385430b760b4467b84f1122227945228a43065a338c6618ccf148133de1688a2713c628ec51c84e9065a338c3968a37199f238c31f805915f614bc646874c92230b442788ccf0ea224441da83b30cc6338c67b89e912fe26cc5298cfd0af21a3467d4ccf89e22424486887f10222d1442888ab0a5e00fc67f872d065a27844918cce99ff00fc5178947199d33f64f48ce514a52446168874d0d9a33644884a8d951a238a66cc63f0e1a1a0432d82cb04460822488ca4d19ee279c19685790e161cb426a88ed115618122a1c689122227e44ff89f719b2)) (q (ReplayFast.packedGroup 6 0x2abc1d880050132025c04d89a306821cdc39c8689131e173466b88a90fc6000c08c8c81047100161d8854b021e1f8c0018005022600ec01c803d02320d040d883fd0e6e0af4344823882270e24168882b05fe327462d81f50b762b84001872707660ed433288f511fe19bc57d88ab107e1d340898d5517760db440b8d730f7d044e3a683b3076a0b441c4858d06de181c302807f14d2044c26c8809104a230c3498d20907f0ecc1da82d1071217446b7466587120b4441582ff01a232742dd8c5b15c20ecc1da8c210b1a35545dd87bb1ac21efc46585d10cca0db4420890f0e9a1ec63da86ca8ccb20ac5708c9d0b1a2eec40b81f5009b18f42798850800b20ac1c482d105fe1c9c2a5800511fe22ac3358d71000a23fc45588f515f619bc41585bb05a22b841d983b5009a085e2e8836f09621634662860a809b0e244158c5b03ea0b4417f85bb15c2000c3dc807f0f8629a43e987f51012209446187b114fa348407081b50b1a02bc306885109b218cc15f804d042d00161c4882b18b607d416882ff0b762b841d983b51842328c2c68d55177629f43cf88170fe61f4c0da80e1000a02bc3df88510ba218f41b6883f108222ac4878b5a8c7b1acc12a410f8a9620f445488fb121230846b5882d104e20bc595805916921994087803f007600e408c86010a69043e01385cd021d009e01480270002045a087c74d00b230842c68ca307660ed42a587b50c7a12c425d860b1aae07dc13e8535021e08ec6afc68906c918f61d983b50f7229a43f7863c893b127427246658cca19ae4b7873912b519962a58d6b105a2cac41388fb184216341c48ca3121220f41d983b51a6617343fb874d1abe18f439c891e8c7b30842c6838919460ecc1da82d114fa1ed40fb827704fa0db409e80b90012002c427863d0cca19ac1194d5f8a9624cc6af4d6b91f630842c683891946242441e83b3076a0b445708c5b0b7635540fa8bbb06da205c12a86af17c12abe55788fb168a35ac39689b69ad72abc47d882b11fe22ac47a8afb0cde2d1440888631ad535ce36a82549ad70e2416882ff1ad635c62c781650b9a181a6b5c72d0712316c0fa82d105fe16ec570854b1ae215dc2c68d6a9ae3260c1d983b505a20e241b78d6f94d229f43628d208d271b3c15f82178d26085c11c4aaf9842328c2bb858d1ace2abc415886310222d146b54d6d945e13ec2904d6b9ace0b4457085bb0f3e1f4c1c482ff019e29f41d983b50e5a28bc4c184fb14d2174429284231442135c6b480d10096358421c845a9ad3038405780a90a61359e1688389136e268c27d8d65812e027439688e511d62d545ac82ff019e1494211899f0d22118a557c2d1155e3594014802700022b844178b49022d35965578909107a30842c6838919460ecc1da854b05a2359401d80070072260c39688e511da2d545a485bb1aaa04643dd836d0c02207c3a686af04a935962a58d63106223bc484883d184216342bb8ca307660ed41aa872d145e252427d8d650e9a1b343da8a531aae09cc320892d0e4a1afc17282e7011209a26b2c3b3076a0b441c485c50ba229a453e827706da04cc5cf4d63921220f4610858d19460ecc1da82d10712316c2dd8d5503ea29f43dd836d14d2207c2e882550f6a1d326adc3b3076a356a557c2d10b9a31ec6b18aaf128d31ee01f803b18f6260a6b1cc210b1a0e24651854b1abd358662d85bb14ef07d453b4d5f8b9a20f41d983b505a234cc3fb8a7d0b7609dc413836d00b204f46aec4f5016214c26adc72d11ca2d542dd8a7d14d217443fb4d598862147a6abc7bb11961b2a6aac2d10b760bfc3cf80ab0fde04f23fbc90911521fcc3fb8a689aa72c446814d33921222a43f787e90f721fc42e887f7896206d430543b98a960b440ec83891a6629244a7898b137e27bc2c48c2111f623d447f887f102219bc4558d51065613a45f98bf11522214420480dd07720da41b381db0f2e1fb409e85cf0312181a1dcc3b90893066c0c6860687732fc406e8a9109d20b441dc829d06da04f43f687e90fb21fc408081b50a66112430643b9877221243fb807f036a31ca6a8c589184223ec415887f137e262c4a782d10712316c69385bb05fe07d406a84e917e621442048791177610a45124d3383b234cc6a88d5299df0b441c486d70db60a7c5218a4106ce191c34e8cef1079354e6788b389a7f0b441c487b90f7e1fbc69f8c210b22164c5dd8ac78b7609dc56388269a7f0b4447d88f5105619bc69f8368967327941688389148a0cb466188e511c620ec57d83670e9e1abc12686cd16721afc5214d518b1230846a7c8f51a9b2bec5b647fb8ba2174c2c48c2111f620ac43f854b05a20e24674899312be1efc53487fb04822a4409e805d01ba352e1818d49839e07e2674c54b19d134fe1688d2705fe035409e4ce98b12308447d882b10fe0b441c486a119d20cb44c189b714d20904548813d01ba0c0c2878d3b83ea13b2548c4ef152133a62c48c2111f621fc35088ff115623d457d8b4510560b441c4872d18b6349c2dd82ff130626dc0fa80d519d134ce0ec8cf11a651fe654f87f89a6f10fc45b4b4b8bbe2d2a45bc5df116e2052699c3b3076a0ec439d83551a6627944c9895f13d6162461088fb11ea23fc5a28afb11561cb453d83291a6134ce1d983b50a9634cc4bb893b1356) (q (ReplayFast.packedGroup 6 0x7d4168836906ce355403c81950c7a2aaa0c4cb1103121ad65da8c2083130e2416882ff0b762b1c4df894f0b1a32cc3db883d0fa20da43968a251aaa02ac4768191031203845a4804b023119761dc8003146613ec4f78a490a960b440ec8389081a296c35a88fb11ea20ac431866f18b61ce44ec84d9125a0b4441582ff13b203444f78c5b03ea16ec4df898b129e1ef43dd8d6106da207c14e804c89b307cc512804b09b219742118d5f08c5197632e846108863404528465d8d121a3c32e8a508d6b28cc4f784fb081a296c2a583891842328c2c686b5105a209c4178b2b16b201645a48d6d04e61b1c52b86410d46196c10481e30e4935b651989bf1316253c53e87b710ae1ce44ec8a25009635b467782a1052e357c11c4cef8b9629a421f8cef0a5e35be203842c9adb065c0c6811899df135c21f845a8b97066c2e58a688d6b15dc4df898b129e0b4462d85bb05fe07d43dd80cf103e1484292853d0846276451280d100963584279843b0d6a1ef41b685ff907a218c408845b0bfe14ba3dec1931aa91ad614e82550c7a1ad43de871c881b2ed46108ca30aee1634588838914660b44659883d137e262c4a78c5b0b760bfc0fa87b70f76033c3e8881f0a4a108c3968a2511ca23ac3488b59124a03846b0804b08be103c2068892924b02ac057836d11260a7431e40038772152c0ec800313ca28a46b68d6f068b26ac49d897705a20e246b88a45124a23ec47a882b0cde2bec17f83690e9e1d4425e815f015633bc0ca8344924b0b441c48c210936249444e816302da0da417f882b107935c64d5893b05a20e245ad8d7111ea19bc57d8369032a1d426b8c2d10712308424d89251966227441e816306d135b65148d6d1adf0cb41958a450e72273a6b6c3b516b634ce6788a4496c70b44610849b101a22740b4816d193a2d8c08d489d8b2a1e7c44e480d83ee16ec13e880d04752d6e5da8389135624ec1688c21196620f43e5816d10832c4417f47cb89360b441c485951132227c44e87e900be16ec13b86c7104e20c41b688ef027a1cac004800b01721a343e5884e80070ee42a582d103b20e240018b5b1326248c69985cd0ea22424483882b10222c2441d8c2119460da41b3858d04ee1edc3cf87d10ffe1fbc6a089eb06ca277c6ae813d032214d422188409a830cbc6a04d4b803222c26a0c2771a8203846a54d41801202ac0fc83029a67248c4c982d107122b1c2e687511212241c4158b091076316c610836704ea073c2c68d259a4a1eda639c2d111ca238c5aa883b15f6316c1b3874f04fe35025adc2d1071231cc699832d065617343a88909120e24344158811107622ac1b483671612152c16883891842328c2c682771ad219ac56f853d19ae247c5ad4d698a96251c4c189b716b5359e00c88da9a67152c6a78cc5958e0b441c48c210b1a24942e687511212241c48687e3105620ec4558ae105fe0da40558cd714fa33143db4ac785a20e245634cc59aaa21d43e88cc49a3b353c2a582d1071230842bb858d124a359c2e687511212241c48687e3105620ec4558ae105fe0da453e879f0156355443a87d3198b01ec0c8818901c2182c08c804b09b531ce678890e96b72eec3cf87b70fd21f4c6ae80e1027a0c0c0c881f50a6a14c42068796958f328c47d88f5105619bc68e492d99461f7c64e492585a22b1a488ccdb01c1243e4d189330a9628bc196872d0f630b441c488e511c62c245aa883b15f6308465183690ea216342e98d5480070ee40ec80030f6233c44f548c391fe22ac303485d8b1a2442420c69d13cd1ec639b8329065e17344af899307660ed41d8873b06aa1a4c47d88f511fe20445a28afb11561ca43a68d2f0b1a163c05ac0b516ba12ec0da85350a5e1fc427a885c816b0ecc1da87b906be1fd443c81b50c16136c22a85350a5e02d43d7469393c217344af892313260b441c48c2119461634420874d12122434415881111561a4c3e78a7d04fe1ec2349c7d70fe629a40da86929083328c4e185cd12be2494491899513261b343da89e90fee29f413986410d7a1afc23c88e900da196c0e080ef0d2e279c4ab89df07b70f6c63c47f78fae1fdc5348811107f12ec40bc5350a5e02d4080473792be248c4c983b3076a0e2439688e511c62c245aa8afb1842328c62d858d04fe17343dd87370e99000e67880028f6335a4181473791961ec210bca7d042e29a2349c60b18e612bc27a81010a69199616587148a371b3c526400383b20d541dc8003065a28bc19585cd136e260c19483b3076a0ec416883890e7600144158811013623d447f8afb115634bc2c6858f021d026e194832d065628bc0028811105617341d983b505a20e246108ca30b1a043c45388a510762bec04d874c821f0cac19689b71306251c510810f0f9e29f46b481f70605043e3f98a69036a135c305409b871230842bb8a2f13aa26dc4c1894707660ed416886cd0f6a294c04d86410d7e1af44ab824d11d211fc1b6865f0266146c5cf85f9035606ec093409b945e13ec4dc89491ada190449680ef01ca147c35f88db08660974036400593aa173427d89b7130626e44a383b3076a0ec42a582d1071220f447d8909188a1fdc610874d1a6615dc2c686cd0f6a29f4529827706da04cc09e8641125a2e7c2b980a70d7e132c46d81e704c60c9408280188007) (ReplayFast.packedGroup 6 0xecc534404d99e20132088c4b109761182026c003009a24245a281108d330cc4396411193fe1a644ed404d800627fc0ec8355140601344fa899712c6249c4fc89db02220cc439688e511d6238c4768b4516122cac02c88ab0b9a1d4462283b50766109c2bb858d0f4629a453e827d04fe19744be89f28f47280c3a686cd0ea20ec44fc873b09562d7440a84bb0daa06c44fd89fd0c8e1e8c35f8287075e05d45cf85f9011a06ac63e82688f47191c1fd82c7059614d407d8c7d04d21afa213c75107660ed439e860506de0e2c24a8a7e822327fc4ed81110d6e23ea088c9c513fe01344fa899712c62664493892913f204442c6858f0b9a1d443a683b507661b3419f87f714fa09cc36389fd0c821afc474865b16e61a5c0e080ef12ae27cc1edc3db13f504464ff899712c6249c4fc89db0e7a0e2c1c685cd0ea20ed41d9865d01631e8c058404d884e013419489f90b12265c49389db06622a0459b8909120e243443f8811161222ac39e838b071a17342748110966f2db44fc4a818b12265c4b1873b06aa0ec41da83b3150223d447f8afb115634c2540c3b3076a16244cb8963124e1cf41c5838d0d6e22a448480b08d6f2d1434cc7290cbb1a444f9404d93b60134213ccf113fd10464cc801700360064460411197e614c430384990f3e1fd40c581b4809b27e42c4872d11ca23ac47188ed16022c2454f8afb11561cf41b7838307160e340268b6c81630dbc3df82170fe21254668404d8b12265c4b1892706aa0ec41da83b314d229f421386c5092a12644fe86050c1a1434320874b03621c5c27784ed07f6072c16582c704d21afc36f89fb0d1a333c339400383b2000c02689ef022228cc0588979184223ec5a2872d19e2296a088c979184223fc45588f5109a23ec43f8a3f1316253c52482d11aa213ac1958851131215542ab8135027204dc20886070c0a06d425687f10d3218ec3c8404d80060d540ec873b009a19744f2899312be278c2be85c9170230841d883b5076623ec47a88ff10fe204457d88ab0d6e278454089eb0e72270c303811115252a064f289e30b92257c4c98329065e34ba35bc5c9065213ac5d78d2e8cbb013400181d9065a0cac35b865d146a29144e78739131228a43a88581150121b65848c208cbb2e0451d886d131219ac32e4a819502308235bc04d065a34cc0268329166e1ada436c73913991ade0268329065a0cac0ec80030b9a0ecc1da83b106aa1cec4c28983136e308447a88ff15f622ac69746998a1a181c302849110d919ae2c48c9682270ecc1da82d1145e28ec4c28983136e13ac2e48c2111f623d447f8851109a2bec45585550aae1d3425b86b7082204d41af87b910de1fd423681b509121822026c00305a207641c4811313ca264c491895f13c615f42e48b8118420ed41d988fb11ea23fc4158811168a213457d88ab18b60bfc3a6872d13d601344f087391386153e303810d1525013627580d510a215540e9804c8227000c16881d90712044c51a866b0d32209c418866f15f624041b487510a9e308234cc66b124a0e2462d85bb03e607d45e58a35135624ec4bb82d10712308424d85850f6e26243a884f11212241c428883b0c620da432d81390d321e5c31a8a40924b28d45228925179723d4496cafb13121d42492c38905a23084396885791ca238c41d8afb06d2153c3a8466b99e214f6522853d106223bc335453d948a14f447d8b450cd71cac3488a1a8a7b0e2462d81f503e60b4417f85bb148a28d41d983b5135624ec4bb8c210936161453e87bb14d2207c46585db0cd614f46b08cd90d9519ae47289070e561d343448bca8a7b20ec492411380060764089853d1a9e2e042838cc4822714f428383b507663404089882d104e20c45ac805912023084651849b0afa24dc4b989a70e720d944e686891432012c4068a7d0f6e215c67741138a7a34041d983b505a20e245708c5b0b760bfc0fa81130afa172461088fb11ea23fc408884d15f622ac335892d01a2172466b86071a3e043401f85348cd7308447f88ab11ea2bec283866b02cb335c1b786070f7e05945ed411392e6269c6b5873902262732680c3b3076a0ec416883890e760d54588857d184223ec47a88ff10562d144268afb11562b8462d85bb05fe07d43968983136e340469fc92d01a2347e2e4836f0c0a29a453e8793091213dc2aa4d01936e260c2e489d5176b0cfc6974b1194762ed44d38973126e2c446598d628a7b0b441c4853d170224dc4b989a7144e162461088f50cde2bec1b3874f0ea212f414f85d31a7d2e062be85c90cbb308454087508bff162461088fb11ea2d1457d872d17021d4229eccf109b334145138a2f077315f435a404d896e104453540038772000c4f78a33009a02c6196832b0bfe296a026c3b9000628cc27d89ef137e253c524854b05a207641c4865d158e062452d804d104e20bc418866f169224041b48367184209dc2c6879f0fde01e439c89d9144a012c08c81170366347a03cc191016204f2026ca330312296c56389bf1316253c168838918b616ec17f81f50a7a23ec47a88630cde0da41b380ab1a0213643dd8d551ac2207c03c804c9a0328cc2ffc73913b114f61c482d105fe033c56389bf1316253c61085770b1a1484292853d0846276451280d100963584279843b0bfe16ec3dd881f18b6))))) (q (q (q (ReplayFast.packedGroup 6 0x18220c4c18913dd1ad631c86ca881b230c610418983121e2452d4189865a1ad4524832d0f6228cc4bc857d09f610340c447df800a162c52e47378c82329c39b47bd8602341c28947378c82197c32d870114ca10d2349c43b02c918f614b8238800b000c3c4800483b7076c31e41138f76207c1c482d1022517fe24d889c8a7b10d432f44d98fbe30821dcc32b17450a7e3ef82fe82272afc3de8112836b13ec4c4416589e614ba0aec02900560c0a089c36d03ea0952087c67f086e034e274852e816b0cac59b85bb14f9026e5e0856c800b034c05a89eb148a0ee41958005145e026c51d81131701026e5228589184223fc45588f515f619bc47d882b10fe0e24168809b0ea21d3c1b48367097a174c14f8ce8813726dc4c18947148a0b441da83b30b9a05941b783030a1e34ec3d14005816a27ac06983b9065629141c485cd000a261461088fb11ea23fc415866f15f6043a002c0b513d6034c1dc8a4506561734283838905a20014484890710562044584883b1842328c2c6809b0fee35a41b4409b816a034c4f583b9000a241c5848a450a0e026a002c0b513d6034c1dc8a45065617341c48005184223ec47a88ff105619bc087c8ab0ea20ecc1da874d136e260c168816506de181c18187a30f7e07cc0fa81f710321fc40da815d06da09543678d0f1499001605a80d313d60ee41958329148a163c2c685cd0ea20ecc1da850707120b4404d800511fe20ac40888ab021d0ee652289eb07120b441dc84d9145e17fc2c48c2111ea19bc57d836906ce1d3c3498750877326dc4c18947148a27ac1c482d1129a28ec4c285c9170230841da83b311f623d447f882b109a2bec4558abf05fe16ec0fa8d3f02c90d163c987a2816b034c05a8977127626ac4f2832d0772152c1a28a2919862ce41da83b31a690ee629e8924868b141c196854b068a0ed45ad40b581a60e241dc832d065e264c4af80b513c2162461088fb11ea23fc415866f15f622ac2e687368d270a7c3fd40b587720cbc196895f1326034c1c485cd016a278c2be8c2111f623d447f882b0cde2bec3fe40b58a0e0cb44918993065e0ca41c482d1016a2424483882b161220ec6108ca30b1a1a4c3fb836906ce1edc3e887ff1a811a4e28383b507661a4a05ac32d0b9a0cbc4af899306520e2405a8c2111f623d447f882b0cde1ff645587378ea20ecc1da82d106de181c0b287a30f7e0c0c3fe87f1036a01740ae8d4906d902d63a883b3076a1d34283895f132616342c7869311f623fc4088b45115602d439443b995da034c1dc895f1246264c39b8751097a174c3968ac7071223945848c210b1a31ca1dcc0d30f620ee426c8b81121e289a3d8c5890d69136626c8d05155d0ee606983b90b922534588872d126e269c3d8494d8a0e2abc5638507155e34721dcc5070ea22abc1dc8b10907f197c47486c28fc7140c3eac2e70e491e960f98d0e81a7034c4848b450b1627b46728a588b2f0cb465940d381a6162c523457f85ca193c392457b8aae12342ae40d380061e942e680d30a0e162c4c389bb129627b42bf857b065a26ec4c3875107660ed43a6872d009a239447188ed16aa016445587e30b2e06d43f887d5107e1efa2bfc58b13da17340698507129a15fc51e494d93da0cb453d88e516aa2cdc28388ed115601342a5859711c601644758b591656252c4dd89870ea20ecc1da874d17960cb45aa894b129a26ec4c386cd05a2313452a86d50f461a5c31f867f086e14d40868b5d1769313627d86470e4a0b9c1728c4d12252f6e025845e9797293c34688150d9e1e8c3dc8a5514fa1fd43208d191a36197a5e0c1a70ae515ee196875107660ed467288e511da2d145aa88ab0fc6356c2bd860706de309a088c691009604425dac0fd0f2613cc449840f0a5d15fe53d88e511222d5416884f10afe224a540c10b0a9120860b980bf01e907660ec872c8fc71d441d983b505a20e1c34c816505fd1f160fa80e106011a66168882081a7000c0698783148d162e3c18002832b0b4417f836906ce03540ca8d0c83b323b44558cd681a7000c0ec85cd15021f8c34c858b0b0e034c3d246b78d9a1ada069c0db06561d441d983b50e9a0b4453d804d11ca23b45808b5511562b8c1808cd703ea034c3dd8077102a1b545e887c48fc71f8c34c4821870e326a3f1c58b0f4a1d441d983b5065a013467288e511da2d544558ae319ae31ec41041d9800607642e68a810d321d441d983b50fc61e925aec1f506011f8e19580db0fc629ec06988ed11560dba59bc2d1070e2f023f1c09d0132025c306811b0fc622a2069c0db06560b4453d804d11ca23b45808b5516922b8c18081f501a600ec01c811683b3000c0ec8a818f0627b23d7c7af0a61076600185cd03b21a663c18a3083b31a644db81d919ad1a6634c87a58f06296235bc24d0d7d1a663a883b3076a0cb402680b119ca23944768b5511562b8c4108783130d07663d28ce481630cb43968aa11a4d01361968d52800707640018a03009a33c44ed89ff01621adc48440b193fe27e44fb85c90afa1cec1aa8751076a0ecc05888fb11fe2d1445586990ea20ec44cb896313f22ed44e240b193f227dc2e4875107660ed44ff857d132e258c493873d05020e3432e80b106621cac3d28426816327fc4cb8963124e02c44fc47f7871609dc1b347a3876a) (ReplayFast.packedGroup 6 0x1e1e50c899f12d6287431a8ad30689154e1958a2f134625bc50b869100961cb447288eb11c631345848b5915f61d346108b63022230321c2c4e70f1a243c1c482d116b614842bb85af0b56308403688fb11ea0b2c5a2866f15f60fec1478623049a1c54388836d0d121b34395874d0aa628ea08ac003070a04523c0c53915bd0e163c38cf0868f0a2432d411585a2000c08a87af07060d1c4c389bb129629641968ce511ca238c5aa805905fa0bfc0fa80cf070a28c465980d513ae071c19f89571446049c27480fb1a5614cc2ef843b06890e1667288e315f623ac5ac8b2b11ca2d54026832d0a760e144eb4347868e26e44a488e0891710cc3c743478f7a0cb4168838319ca23945aa82ff01aa02c417e81f515c22c04026878107660ed41d3873f0aee16740b085b3122a246c49c848b0bb60d1a3e2c09d012e118c4cf47bd966616b42d8859d02c224d41d447af87621b2452c87af065a339402688e511d6238c5aa8b2b16b22bec1c2cb37070913b62ef8814870b252c4dd898707660ed45118691009608ec221843f0f8601fc5738825057e073211dc46108be12c411d411585a2000c08a8385129226e452c87810d920e0c1d485b109c6189431785c507de071c38889d50d9a2c941dc438587620b441aa832d070a0e0c65984ed137a275c3c68051838e0cfc1fe828b075e05fc028457b89c618ba276c781121e0b44196838319662ccc2d883a9005e00c44908387838e0cfc0984385865a0ec4168838519661b243d74385865a0ec41c383850d921ebc67288e511c623b45808b5515f62d245d8857707621ebc06d82d1060207d40f9878d1a1e293c276874d0b8a18a40d88b85144513b64a589bb130e0b4436786d914aa33ac3d1864109da24f43de44f985960fea246c4eb0aad045608a8949137229645ce8a2e85f302f407a4115800604543e2832d05f21d0c2468d110e55123619682d111ca2d5417f80cf16b6175c51e42f987660ed41d88387070a0e0c27c832d0bfa12344dd87af14461a44025872b11d6238c4768b2b16b22bec5a481890f7201fc3fa8825036e0afc08d82f912f90456001811513761d0c4d14115800604542bd87c5918628c22bdc3b100060d542bd87430f1a1f144eb81c7067e0ff414583af0b5e03bc317862916b604ac27081050bf51f16196894b130e0b4451186910e5623944718b5500b22bec17f82fd0e9a033c0fa8b5b097628f23a1c78115b115ee1d884f90af61d0c24687af93ae1e34557474399ca0cb416888e511c62d5402c8afb05fe0bf43a680cf03ea12ec3a1459785961c4225dc4f10a6214bc5da84bb0f4504561c184f90af6165c08a457b9296123449944f9930e25bc246c78110150456672811512121d3444a835b070a0e1c19682d111ca2d5424687af0f4633ac3e7857b09f213dc0708b5d0f251ebe25b84f10ab912361d88383022a1f14484848d0f5d1f1651889cb0f022aba3d7c3b3076a23945aa890907060cb416887c50e86033c18081f512121d341d983b50f86238c02c88e50f5e1e5c27a86ab11251ebe00584f30f5d1f163dc87db06be234c47180590e9a1b743648a230886205a246c74d076a12ec1c3832d05a2238c02c88e516aa205c29787d70fb613d427987cf0f8a1e6a08acce512121d3444a835b070a0e1c4718059022a13c4297855d0aae12ec2468cea91930afc11946c98f021d0208ac385070e0e0c19683b3076a0b442fe86c90f461ee43fa81b7022a033c3a18a31134a24d46608a268e8723245ad8bd3147904564768b4911c601644728b55060204540fa8bb48d93238c02c874d0daa12ec29a852f01fa139c27986c91462289c3c087428d9323945aa832d0d920c040678521119316b42cc8a3c8d9307d43cb88c90d9132ce06d8a7b15432a8417f4ca783a607e264dc4e9192f14c463dcbf90e5931ce44e85db19d5315641e890906ce1abc3a74c4d91ca2c24610849b16aa0cb434c883b076a0ecc67585db1a6a1f2a028c051026130362c1858519d52f2e318865a978313c419686910e5623944718b0900b22bec610852f0e9a05b42c184430ffb10fc3fe4b05960a1c725d1c1c70c512e0627489e096b713ec2cc85209673036c5c24b11819e14ec2904ac793962abe0e3833f07f125e62148458929b23843208924921f243c05080a5018618ba492c033006a197a487c0a1014a18b2461c9a5126a238240cc03f007614ca32ecd39134d08ee2488cea846f08ec11b8295057d062625884b908c1000e001878903111636221858b8ce21c5c29743db8b1e0e3439e42178c0e204443f8c551a5506262c58189140627e42e6821685330a641518238842f085c4ff89db0ea224245a2865d1031085e4fc85cd07660ed44ff899712c62664493892913f2276c4f9869112ae1ca447288e311da2d145848afb11563114213874d10ba162436689f50b1a271410b833f04e61b1c4fe86410d7e23a432d8b730d2e03bc0e083da8b1b249c4cb86910e5223b44558963168a31144718afb11ca2c24213858910ba1d3402c88eb16b2012c08887a30b1a2154221852f1ade117a40cc72913fd163639488e511da2d1458488ab188a109c2c687fc84f308e411b8279057d1ff61d983b506be33ac3fdc8d30d8e1b722c5c1890b1628023efc637041a19ca0c4c003000a06243ef4609981a)) (q (ReplayFast.packedGroup 6 0x104a06bc43b087e0d12058c04b065626dc4c1894707120ecc1da82d11842126c0588827105e19bc02c8afb169204445c2811901ae034408984f1070a175c427852f0c6e1ff43a641138936165444e889904ee1fa403c836c822305a40db87f10fe61efc44b85df087e32642ca40b18712308419582d1157e0bfc59b81f301a20622026c38907660ed41688ce511ca2c245aa8c2102ba044402685810162267c4b58d34809b33944728b55065a2c24610869905a20e2417f815d107601341da85fd022614ec4d1896f142e1f2c6268bc0822733944728b0918420e2424d8b55065a1a6416882ff02ba20ec02683b50bfa256c4c789c918e608ea088c38905a20cb42fe8cb3022101460018355022a1cec018878d121e0ec4089823100a22752118c11300060d5408a873b00621e341d8823112ae02c421c89c884630cb4089800306aa045439d80310f1a0e241d882d112ae142c11888fb10562d1417f8bf7019e0e1c4e4450b939610e619f81c707fa04c4145843884630cb41aa873b046220c44778bf713921e1c19f81c71a1e04c4146843982fe0eba118cc210712126c2bb832d05a217f40ae8abf0b760bfc34c81f3019e343c2908b5b0e3e196c344872b11c62bec3de83870a55044e00181150f1a0e241d983b505a217f419581131966036c1dc8983136e209c417883100b22d244808c210aee164c5108b85036206dc31487f10b8a1efc21f80d28227000c08a803106560e241688113145e288411888fb11ea20ac4088abf05fe07d406780d1087112ee2ed881488732d6c51d8947070b2bec27885d7109e1ebc3a6852f0c621a5c6464231945e26dc4c189470bfa08c44138059184215dc1aa873b0216288402589b71306251c19583b10bfa0e14526868f101a10e21c2c78d1a1e0a3410483af003a31f40bd895d0c5108c66108389093615dc19582d1166e2afc2dd82ff177607cc0fa889d019e03443c88d0f0a96148427b878e8227000c08a85fd0223044402689330aa500c608a8003006208c41c283b109760ec408943858a0e042c2a3423180620ec40018231070a12ee3c68920870b04541d88003022702c43c6838481630cb41c483b3076a0b445fb869111ca23ac02680b116122d5441d8b591842057417f85810b22142428588930f8a355408986b306d908c60188507022a0e241da83b105a2000c2fe832b1966036c1dc89b9105e20c43c68b49120230842bb8581147628845c2880b03620fec3178629058e138427187090bd2006c21a866080630454001803107120ed41d882d10bfa1e341188ac71186248429d8ce5009a256c48f898f139223946268b0916aa20ec61082ff0d3208ee5e087ca84630ed416885fd065608c451789a312de24cc672804d189a23944718b0916aa20ec02c8afb18422cdc55f874d0f9607d425d423186561e342fe81111442012c11d882d16561f240fb86c7101a09f452986890d1e08c43208a4d0416216636f86808f9320c44808c210936209c57d8059136e260c4a383b105a210e45268d0f0f92035c44e891b09e2213a21ccc2100960cac347891516c508ee02589b71306251c195838905a22cdc55f85bb05fe07cc0688439184223ec47a886315f608ea21cc389157e07cc2fe81888477343c526868f088608ea0c4c5bb136e260c4a3849b1a1e22746b08ceb149a13c421c88b682230cac1c483b3076a0b44672804d11ca23ac4718b0916aa2d6457d8c2102ba2cdc55f82ff093607cc0fa80d11a1e1ef4025869102221d340c4885909ce13ec3c748598d220b441c48ce511ca2d5417f80cf1612308424d857702ba23ac5ac804d0a4a35942118ceb007e117a088c6910096044467b86cf0d96232c42c887709ba32923dec99f12d628746758c73102900c6001878d022a0ec40188ac7070a230c4908bf711ca2c245aa8c210aee1ef2490caaf13a9230e194832d07f2071c4ea47bd85a20e240ae83b10f1a2afc17f81f3019e2d6c290871f0cb614ac0e383fb0e1218ba295c9d512b6263c4e685d717810e1655789c8806304541958385006200d44a489350a4e15dc5c58bff18410e161958385106223bc295872d145d14ae001878d022a0e1441888ef065614ac46187bc9237126c3dd8c7311961d3435586ca9187012c4188901184223bc4178b49104e016419585fd004e33944c189b711861a2434b880d16c6293448acad31819230e41888ef19ca0cac4178b49004e209c168884f0c6215dc02c878d076a0ec42fe865b0cb210c440580cf01a22d6c2908a3b09fe175c46d852f0396077c21b86830f5d202e41888ef19ca26dc195882f1692009c025849b170a1f240b481b7149a1fcc347880d14f91f26025882f16920cac5c28117036203ec1fd8c7d05960822295c11510622404610857709ce148428f8423019e04544188901184215dc477882f169220b45ac832b00061ef4025832b170a045c0d8852b0f9218ba3dec72d14411e1e5108a1d0d1a1caa1c2c003065604541c483b105a217f464e8abf02ba16ec17f81f303ea033c068855316b60e14687878f0a4215dc61088fb11ea2144318865b0d121e1a3c7c32b0e3e196c344878711ea238c610872b0936260c4db8a21149a34dc675478785a20164427878700961e3c3d7c5d70a5e00fc221843b087e26bc1a2478f865628ec4d38bff16c5) (q (ReplayFast.packedGroup 6 0x2845d9410f903a26c434b810e8a330b4c5ae410f903a26c431f881d1362146407d8abd0e5a238c57d80590a5a189c3a686cd0c4e021408786590862113433f410f821e2692296c81d1362146407d8abd0e5a238c57d80a501462fd440e89b10a3203ec55e872d11c6058402c85cd0a5a26b42cc89a50f8e2fb255ec0a1013e2af228cc9a1103a26c4051809f1a0a2c2c6868519134a13a4682881d136223946098b011a0d343628c89a51a0a268440e89b10d9a343468887289a1b13a44d888e511c62c0402c85311a0f189c2bb850d0c7e1f1a28ccd05014a028c28c81610b3226b42e68d0d1792304a28ccd05103a26c43138d070a6a10dc6868c130d9a1462688c691132a18fc59a4d0d934220744d880a3013e2c2e394872d0d220ca45854d07814a028c408890917e9341640e869713612f165e285308c4f029405085c50b9a189c4d64bed89d220744d880a50142027c29785330b8a173407d89ad0c4e15dc2868b0111ca1cb455ec329025e2fb44c8481d8c3e2af440e88eb11c62a7c4d08c3980b22bec4aa80a50146025448c8443175614d42c5871709ea13cc36686d90ea219d40cb8ccf18721c3a55ec61f0e52238c55e8afb0b9a26b40408083010a175c66a80a10b8a02943138599134a13a42ce89bd0aee177c2f08955012a24643948b0f11ca2c045848bfd0a1e1cf40b58499050229f453486db0cee0a843a74d018ada335267dc0f10a412026404821299e710bc35e84d1084133c61dd8cef02e629c2677c335061d214639e88fb10fe2d14428850f05e21cb2019c32300660c82674c2dd061a0e761ce839f00d91ebe55e80590b1614bc29a86d90e2e13cc27a87ae8b172af402c858a99b7223c4864cd18c8a197a27bc4f719f521161c4838f076e21145dd44d790ba181430384d702ce29fa662c76f0f0f1bf43c34cc18f060b3438a466f89f619bc5cf4cbf818e257264fc9910032006c00b88b488771c8c18f8323035204220b2c40302c90046008843a80a3004402843ab80220eaa088c01102212c7e0088b1e8873004421c40b1802202c264ac0111a452dce0088b728113004404440878022021a021c0110085022e008808a808b004402240478022011a489c011122516d600885b48b6700442d94c6f802231ba5cec01117392e1e0088b86875300441d44c8d80223302542c011150901b6008806c98e7060c0bb837c98cb175c3a64c59893e120a626c01110962e72606c17502a92ffe142826896fb00440228043066a2df25e0c17907f505f60be81c8976b0e9444c45b78b6e1caa470c01111c12e2e2e68604860b32541824b89867a0eec65f4b638022011402182cf05a231644574b57878e2cce19e832496632c6c28847818f161e0226cc4d9157d2c963b587609607068c0844adf8d3e2cd256dc44315b313c42e3852e8e0f0fe438383f4957713c455d4ac78d9e1d3a547c0fb151d2aee2eb853092a313843854949896213724a2c5d70ea124c627885c70a6124962c48bf2922b13a429949018ada1bde26986bc8bef1bdc2f78766831b06340c78750806b1d9c380876280670ad411340118022252401a803318c9004601a803300222452017c33f038e0fd200ac227064d004e3578366802300540098011005e22c42fb89010e5623ac54f8945124a18c433884431261251601a80330cbe1b3432089450d9e2544406c77916ad17de4068329065a17da017c33d0d4a00ba55bc4af09b92abe2c0873c94ef336c06f494189d6160428740bb81aa02ea49ec4b90ce124e6135837e926b07dc53b443f8bbe10fc297492985660e02490c6890cc1246e36a87be922b250431f865e920300d401986890d1a2e22465c72d11872fe429948998f061d0244bc4fb0a49218e2e487510aae0ec4099837a9087065444e423189d608c21c9c79f10860e4a118c0db046120be42788e2905b0e6c1bc45f78bee24a2406c7211249202e1da8c9e892712442498bf28ffb05bc0b58bf08fe3179c3b147cb84360f0c19247c984ca1afa017c02f00660b3412547bd87821dd43b147af8cea03fc667478f8dde1e1e1eb87608cdf132c2b9455381e20c3a295c5330a17305433a448988861a3c025867506770cec23043ad888a111c53543ab87560eb4036443b8e821cfc1d583ad157510e63a0873f0cb6060c56d441389d633ca1c2c37b050e0e0217ec71905f90d161e88378847726b400c801711b9057601f8a7d02b908c61c4858105fe2c0c287418986961e820aec4b9033629a208ac4f3087614ca089c0d105aa0bfa06bc78919e102c6290852303062cc2028c981156d013632b84a880630454001803100a20d5439d878d07620b440268949137202c44ea853b038e0cfc4ab8a2f07fa0a2c16383af030605fc09380fb020a040c06b88f51842160451d811109c2179456b41118032006c02140d7945e13a4510878d00b2213c29885330c62171421b844315ae293438487050cfd02c64db894707120ed416885fd065602c406d83b9104e20bc418866f1692240461085810b22164c510804b170a045c0db87f10fe61fa453e80791a8902c619589b71306251c1c483b3076a0b442fe8a2f1442012c05888fb11ea20ac43188110cde2bec55f85bb05fe2cdc0fa80cf01a20e1451d84fb0b32149421180d708b612c43d18ceb1a421e4c24484f30c72) (ReplayFast.packedGroup 6 0x15dc032872d134a239429ccb0117e5027e4dc80a50146027c3bc887c818723ac54f8ace813f26e44e0878b11c62bec04f8539018626e44e08995065a0294051870f0d2e2fb44d840c38142030c4d64539814226b44e0878b11c62bec05280a30d4a1c3c061c6cd17c1027e348868b132a027c4d840818102018432c408181021a8c4dc40818d2e0202042c2e307a20c7a040c6a51362110c3448061010602040428bb717da270429c84110e5e23945848b550cbe07cc5d288e90efa26f43b58aa701862dfa3bec061157e26741a2872507061df439e4539936202844d684430d4a2edc03080830102021432f82010a7233542e38bef15d514e6030853918692fbe02c80611756139c61a4bed814226b42e6873111d6238c54f8c38976f2654030808306520cb44cc82db0cbe080411380a1135a0c7c19183b1078e03ec4e08bb38b9a14d43ce8b6c921f1b3460f867288070b6c6378403003a00ca04fc0a3013e1a6c5cc48e78ba2205239cc7750e7103e600e80f88efb02844d68083010202142c4857d0efa2692296c3950a59228e1e38b9490970e6c3a247ad982e1d3a3bec4fb19a914e628185011095058627885d7175502863c680a0821f00740aa40a182c2043c4d280a501460284487862b0a7217144dc89a10efa179c4e087ad0f151df608789a5121e0204041808519aa13c405280a102c218ac2fd8539137226842e2860f0e52238c02c8bb282c3043c4d2859902c1183e05280a30ef9043e274860f0aee043a407c7510a7f065c298410f9146043c29f89b913421e2c47180590a0e02943c68ad70b8a2eca3c5c0a3013e1ca43448c1c8c1f2edc4e088a3021e14fc4dc860f137a0294051878d0f16029405180a111cd1e2e4078728821f2edc4e0890f0f16043c4dc4be789d22c3a5e6c5930e792efe2c884290a192ede3bd8bb6977b0c846648324976f02940518bbd014a028c38888a3121e26842218bb70d1214fc4dc84e9014a028404f86cd183e306c33885c5117222fc54f862b160221c447585770a661cbc28780fb0652033c0934bb39756311c4d848a38a0e228c4878c4b0a8d2d2e0f3838094c7140439248a394c62fba2f1c35f1146178a531c7270a0e1dec53189c095ef03fc2f0853095ab0cf463f4a9980b22bec5a54a778a062a62531c547021d26463e3850c917703dc189460f8f0a183a428c4810ad91dc634d8a628c3f1064392460f8e7e16740b04403862202f463741b38366181a053c0a7109504a61d2874480cb168c0b040618c7e01844de864100ca02940518083010a1c3c38a876b0dfd01963b889b90c7e26c432089b500c226f431880a501461a2439488eb153e2684221867117c61b345df89c080c31dc44dc863f1362018445d88fa80c31914321884b0252030c0b0871f00ca021432084850aea02fc5f3899d00c21cec31f84030b8615dc39080a501461cf4610838313320c4c3c686530e29100e09481610b321dc44dc80c30aee1c8438f808500ca26c432086430c8a1214425857517ce02fc4ce89a10d161ca447288eb16122a7c39e8c2117660e0c4cc8523061e0d2c2a4412990a204a44d2871f0a3e1dc44dc863f1362187c39488eb153e2eca094c129019e2b543b889b90e3e020c040808500ca18fc3208643136212142b68cd50c3e250458d872882531dc44dc8721025226442018329065e0cc44cc8af71329100e094899115aa214438f8521134a020c040808500ca190c3208403090a3402094c0a110a21c7c29089a5013e04c4094832901f6040c30789b10ee226e42748bfd1195214656a877113721c7c0418081010a019432086430c8a1214425856d19aa2f344c88851134a03942928bed17662bd43964851932213c432186451096029c32089b50ee226e431f89b1012a24642c0885117da1cb41a988e516022c2446c8bf3155e12643fe82f50d8e29da5f6c0a1013e0ca4081812690a316043b889b90c62020c0408085019e038c4a08353082221ec42882ef109d2f36321864510961dc44dc872102162f34194832f066226644ca8205062203ac2a34bcd8102020c042871f15aa01943208643090a15b466a84f10ee226e431f89b10c8a212c031826b136a1c84396840311ca23ac4d288d9153e2ecc29280bf01d61044168899d07760e025d9c771137218fc4d8863113421a2c22186710d9a2eca201c4eb0b021dc44dc863f13621c8431880a501461cb41a988e511d6033c06d8b0116122a7c4cc850d155e12641c182810626194c102870f132a1b3434687df0ce2100c5e64ad595aa2fb25fac721067a0c825f6c771137227042e280a50146020c042863f0c822fb437f874d12122d1439486890e1d2fb631f864118092ece05280a30ca21c3a5d6c8e511c6224457d85550d5a1d3256acad50ef22ecc34487711372029405180a10e221d7439488e51612309256ac9a117da2ecc34485c50ee226e438f80a50146020c040808517ea269428f85250e52238c02c8ad50bce1ddc66a871109e21b9c5d64ad58ee226e439488eb153e1c843188549024a039408f860f1362110c56a4bf58106020404285890b0226b42f38cd497db19445d9c0a501461c3c3ab87148ee3190431f86a3014a028c04180850e1e1c543b886fe96bb2a7c4858be0961713a46164abd82a615ca40ec5c50c4f01645d5452d8146)))) (q (q (ReplayFast.packedGroup 6 0x36c63c687109b5b36b46d7c1ad034a15c26d6c01d003202940aa82b10ae61c8c0f84dab82e60552136c26d09f62a8a6d4c00314252f7e5288bdf1449369e16887e484db0084136847108692cc659887288ce718cc339426d8d4609b26d2c3a11b470cd41864da189d2281a6cfc5711a3f0554034843484db023c1dd8091078e0b9432b8645004200741d884230d121a5c646843500d201ac0aa85710ae617142f284d309ce36046cc826d0ea207c4484820b10222d146cb8d1f1756287a6cec34b0aa5146e28d8a529b371ddc3124d9994b629745198d8d1491365e3948a4c9b2b293c4bd8a41149a28ac64a89fa9b2729742e68a469b2317345204d8f8cee110c50f4beb8c8a2faa6c6c589161d362e2e68a449b132d9c3a84d87843207c26c2c4a30869360e19483229b0301b423c86bc9aff06a40d183809afb01a403583ae90a314044284d7b865e2d4a369c20f0da619ca464c20d1191350600c8d408af71e342bd42c3858635e61e183fc9aef0b3434f82488b532a141d385a90b3a22841dd815107ee0fec19f81c89aeb13ec3378c5d0ae5210629280cf1081348e03683a11a4535ce57a872e9ae30b644274d6f8de21d9a6b6c721062135ae102869b0cb535a631f869b0d01337e09a8cde9acf0b9c1728c4c9acb069c171838118a20a1c1354d6385ca021a6afc7e90275356e19f8324964b1bbc5924d558862190c32c4d5387ae0f6400d411f8a4a047c28f4d5186860f646a7c10506491dc631f87709a970eec1bd4d4987521d026a2c4650aa9185e30c86170e21350600b801b11ad1bd61e280a505b60cd41e1811106451bce37a86f3022134fe3ff87b69a771b9c3bc876498ff0b6c19b8c7e956f0e8c0e4446388be2adc2314b4f80da10cc28f47318662012c3988b4f022d34e6198804b06c534de261844c9a6b14ec6278520984b17a46124d3385c20b7c46b497989d22aaa0f7c6c10d7a07bc134491b8dae246a249c49312f134c619f8b3c99831a7c66049a98d9e18cc4d448c389d2230c3944d2f98ce1d8437681109a4703b4187455b8b02156a1d0c3a3074201b2690c5010a0622ca21dc43b0432011260ec3d71839347e3678c0112d133763408cdd0d0534762198d1b8402197a68cc8e516120e2416888571841344610083109a1b098c00c4b1f8ede2c7a683c74507c21cfa37ec6fd0ec134161cc839700d934061dd831e99d31b8c372801680c30184674401180c20042028c06100a10eae03083aa963f018458f494d80c2253221cc061087102c603080b096e701845b9401980c2006200bc061002d006e030801a8b6b01842da45b380c216ca5cec06117392e1e0308b8691c3018447043a980c20ea2646c06119192a160308a849573018455c4ab180c22ac2027c061009d2ab60308aac80db01840364cf785020e4a679c4e9105e1cb2667c0610146005c00d8019008e1a12665c0610b4a16840364cad867232b2664c6430c8a236a659c0610036359a62fc0610bde17c462f4aed95da25121cec061073932b603080510aa5325639488ed1156238c57d88e516121734274858917c2328c3038ba906de1d440c682a5134131be030801b1a95270603083230d0627043404c51835a32b2627c0610b5616bc0364c4b8d861af41598268988f018400c8017003622ba61cc2b104d1309e60a853488fb008423e826a984b018423c806d0b3e05142b74c1f803e042260ec6fd0ecd2d860d18b6098271a5c3404c0584be1afa5ffc6cf13f92ff6376875e97df0b2c1ff4bed80c2165c2d944c180c21c3438582cb09c616cc1d48746893b130424e4be3800627c25cac21b17292f66112868097a30a341bc45378bc21d440cb853691a32bec42687510e9a155415284b711a12f3e1a0831e976f12842424ba58aea15b40bb815496c303140aa411180c2005c088466b8cd628a42c08a3496070ac435f4aeb87ae1be43b04aa580c2006400d801711bd27060d48aac937b0adc051c061014526e60228043064d00c61768030936b0cbc659400585da00124d2c64d134916f6030817300d916e62dc80690b7921161c88844806308a401843ad807e0eb24d8c02b17a100163a48004935b00f466749a98d1630b24d2c46f19e508c6168823093430264613499d927e33da4ccc4d312d925f6348897c932b18cc5f142218c9608824aac64f18a11f2e19e87ca868b0b8c1a241db84ee076a48cc6431351243e1578cca8f8f07845ff478b80c2006400b801b11651dae0628b028c1f018400b801b0032244a296c1ab064d029e4f5821d149902960308b608147006464a40a18412197a030c0611341027e0f984230cc1025616d8335078e0c7a041c0cf061d02062c487c717e5019600e820118dd018e174872480c3312c04f8999010226942188bcf00ca26f405089ad13721dac0308955014a028c04a808300c624643bc87110e2a183c2968c470d9a307c37086570d4a267413689b1136a265436286c70f1623944758b09153e0f6c338890f0fbe2eec21e820b0f2207c405349a5814226b44dc8065137a1dac0408423134a16243bc860f17cd01963b5806513711dae4e089b9014226b43c588e315f61dac4da8bd917c11dae4e089b9189e26c4345878b11c623ac54f876b187121f639e860705021df60c684d68ed702842e689ac80cb02042118aa5154e) (ReplayFast.packedGroup 6 0x17bc62e857301920b94353c5ef0d4e237a489cc5d1bb217bc3b2482f905e1ca2110c60f0442244a550caa10e55378e05e80429bc316245204ddf8d7a0acc3614ddd9462280459789d69ac70b9c6b14ddb8ece15b46ecc4cd18b90c4e188831307da0fac3174dd787120db26eac3290649374e3278d0d0d7d053e0d1814f064e079c0434dc180da09a407480889b5b15b458b85729af7293c5d58a229a9b1c8c193831f067232fa5c3c321063e010c10f8110962f069c6d54afd8dd60b1c6d8499995f62dea49cc9e7141a00c44fd4851858e1c423c0c01702a91d761e682e312710c6e12f86c28507106c531426d8b9a290a12ec2e30487194439241a585ba2142028c3bb04da19440288b0304861a8c0d24243850626640d6801a834b09b40d284fb171d06961368d7b0b320f1c02886510cae09b45c7851d19962c0c61a875d034a097419e82c90e4a0b9c18d804104851d761d88003141628444ee8a1513e228141968bf70b3b3534471440b942230844ff4377962e1ca2141c50105050dd661c80228507007c240828280a31a8c1ba8051086200841bb81ad04da195c25384230d2e102c542859d0bf202441388b8707520f9c147440b803e06b41d886890d4a102c57e85e50c2618443c0801a881715dc16d8da508151d6e2cf806c86eb01441ba837680a31a8c3ad826d1af6166432b84a707621a5c02886a515f91d6e1368d7b199616641bb85ef1b6e1d743ad85969a0f13a451846a78112341a1bbc26d06ee007c28086a686e721fc5a28372960b28bc5088a53149a27fc2748bf30c660b44582440b8ed236b407b8339061a102c4418be797ce28c26d6cb4306260ca439588e511c62c2457d888314aa293c5638a5c9b4b06040c18312866f0cdc5a1437786ee09b46bd86570d4a1a5c35183b10b322bf4253805095fb000c5078a0d1422277450a89f1140a1b3c196874f15fa2fda1bbc26d1af613ec32883d706ed35ee5c7826c9aa7000c587ca071b422c3a65cc2db1b4931863b78b8698732c1c5f943e186722d0a1bbc37707c21c9212ec25d0032193c65c41a58afe06a40d2808705ce03323c0c2b918c11a9e20b828287c30b94173808a86ef0ddc62e801705050dde04781a518ba15d21bac5ef1aa50dce3948bf3145d0a0e2ba8177034a0552136c3b10d1209b41f082830ca22c0c1bb84311b5a0dcc1ba8d7b011630e21b9c4fb06ea1d7435f83730e490dd627d8b9f06ea2b2a1bbc6a7035a0a0c1f0865116061e0413683b10d1237441bb84d3003630e63518dc08d4f0f841418dd10d4d21461ce83128f030f4414143778d7a1b0438f83770ae51a9e2b685710e3e0ddc361428390a210c41368dad07c219445818657086630e44cc8017188e0ec4344828311ae01442088dc10d4e1e040024dc1802e2d9a141c8511b5a0f843288b0304da195c2188433187226643ad875d0bce1afc6db826905061c4265dc19114fd30e627d8b0307622e7c2b68cbb0266055423f88af00ce05d461c87450d7e237c36686e111ae01442088da71076241c3a7485187c21944581826d10a206b44cc801b1b5d341e00b8cb30036008c2f38d07047521461f0865104da21446d74cbb8a0632ec00b4daf9ba210d40358c4a96cf235c2e28b6687c30eec1f04b678ea22d9c46d4d7b802e132c55e4a6385c6298a55ec50315791f9646b802311aa233c3f288b29a0f13a46c643e19a0e1a8c1f04c0787420b8460343e1878e1a5c35283e1086636bc32b83b10d120f0c6bd85c500a237043a88909168a0ec439487689b8328546a085e50005014616d833500a20c326bdc3e109f6370217dca53144229344f589d50c661b3c22182fa90cb296c51289ef140629444ec844310ca35ea009c7690e52239447588e3168a20ec5ac8a9f15f6004c3a78bff1b922b1c6e78a4e9b93287c4f48a4b1b92274a6e7cac7141a0b441c48c548027285452b8a5d144a280c52882d1071218cc22180130ce11f9627489a887c31a8c3448657078e373c13683e10b8a194435286970fca139c28085031a42235c46d88d51352233a3f2cdd10b8a0f0c6d783b10e4a0b3c17385730266055403484350036179400187690fca284a1f0c2db0dea0cd418684d3098a0f741f087109b9f36bc32b826d1b821c8c28085031b9e22bc46d802311be011402188c107120b4419189b5067e22d26e0c65104da37026e8c49f082e10d26e7cda5066a127c5a18dab0ae137361d083128fab1f540444dcb856a30d26e4c44317b51da652d8a531442293456384430ed2265248fc027123d371e27385010a06371646f802311ba363446d4daf811e31746d74cc7945e28445298a4d13fe0b442748633198e2b1a6e1c00314292b8e571892a9b831c942b7856d019236fe62e841701152ffe5ff89fa9b7b10542264dbb818a04226dcca550d9e293a6dbc4a309c920a616d88289b6b1404281808a9b6730343a24dab817e36aa15ac5010a060222136c26d056a36b400c82b1014a191432b8db48fcb1ca447288e310762bec3a88a150fca280a6d6c1ad034a2e7a15ac26d004236b43228657056a00640a881ad0ae2317423c8434856b0ba415a81f184c207c26d6c65104da195c6d68c5d16060f1400c4b0385722c0a6d6cdad1b6606b400c80a5056236d617281f09b6715c40a28019014a0ac40f887230ad9)) (q (ReplayFast.packedGroup 6 0x3752251c32d172107c6009825d0d46140c39180511372004c32b81f109f636146e8854110ca1c8c38f8619086b1e3456b41f18d2e195c281872300a2159c4dc801309f63744432843509461c8c38f878d15ae17940f845679516140c27d84e708461a246e284fb0d4e2a2c6e8801308461a244aa86a50ace33a46ca8daf12221ca447288e316022bec3f283758d9e2f841ba4567951613ec6e887230acd2a2e425801294e7099c1c048bb85ba0e546ce46a78d4e004c27d82dd04851a9e5c786a68187296452e8a4f14aa288c3948633018518662f2861903e11a1e2c48a2c83e300640f8868705521c42432c1510bd215c20f8c1f100311a9e32b801300a2219455e843500d21a9a2b3c435094629cc2b346a785ba0e540c488ba8acf1a9c3288013157a014421187250d12139c6e380350bde159c5548d8c94e7179c6cd48f18dc23602432c2dd093e0e7432b83790fd606940a985bd04be096c6df47f1844a0c7a3b9cde30065168e27d8dad1aea31740478daa80271a8c00944d79bc2293a18ac7730fe1004e00983150b462e3a18ac697062a004c253865708461a243528b8f0a3a166426b8a110006301c6e682df11b5135e2bb8ccb0b3209cc39488e511d6238c4768b0916b22bec45587c51972000c6e1892b12ce28145098a0b141a1cf45f08b6d0b9a1b6c22484d68f830cf41fb43759436290452189e513f218cc432431580a2004c3e0831509f619441ba80350e4a317c1728a7286eb014400987c1062a332c2d285770d121ca447288eb16122a7c47886cd0dc20dd44418a4f1446302c52a437585961de41fd837507ed23c63bc85970eca13146db4375867e25d45bf4315894e15dc32b84230d12170c18a8a59145e2fcc43f88fb0816369416f82e111b50c560c181810aee2c3c3948be711ca2c045848c2111e2369418a82df05c20ca41ba47c180a21f02404c10502211f062f3877b0ec517de6b3872480273234009425980fe18dc404414f935a19d2009c5f70d2e1a940a786570d12096421980131972000c5088a0f140a282c5068a150e52110c2e686cf0f812196196844315f1004e34484230cae1a5c35284fb086632e44328d990d12108c34b86a509f6152c32b8433197221943c685fd0a0e1ca447588e316b22a7c57d87c5151624e400987510a76071c2e28628927324e4423c6cf0c6626544b4874d007e0a8425c819b0f72211c1db8acf13be00c44f94a8b8e5223ac5ac87c511ca2d545848943141e295452589e9143e27f4681832d0886308422c84951a3d219650a8a5b14ba27bc501838905a20cb45508b1110c9030e36780c2862714ec67d42598bee1a5c12c814f00a2108c3448dd1086a01a41898ce91b5e17144888d910ae21ca45b08c3711ca23ac5808a9f15161f926d7cdaf1b2e1ca45298de5944228bc6e0c6cf0c662c2a6d7c8e511c62c0457d874d0fca1b3c5278a2b124a29023f2ca55148624945164313886a128c6e885f70d2e1a9412c814f0cae19440288689062635f43c68ad70b8a179468687e51b3328444f587691aa700c44ff47e58f1a1f941638db107ee1b341948b908fcb006400b87e495171b3c3198a8a9a1b285452d8a5714a227bc512878114060b4419688d911ca2fda189c3131b5615c42f282db066a2f7c1638db1137a1a1c6f1832497bf028c088832486270b6c1f0854706252bbe3948add1a290316062804284b3053c2fb80510d121a5c3528259011e317457747d59a2a274217dca5b14ae2944394863311d62a7c5ef4259811e317421184350946358c3ea825919d231b43cc82fb0006354c5098a0b0b12281a674c7811b3109663c6825895df13ec04d47d583561f52488cd8b14b51f560d185708f0313a451942598bd237ac2b8414f8ca2053c27d8901086617dc352865700a2244412c8cb900061e046238dd30fa9096627d89010f1a32e43c086bf1ba609645cf8aef0b2e0a1c165861d07f52bbe1348dc1058e185c29047818d9a1b946748019188e3504637841111b60cb40188aee84b337945b982590f012446328814f09f624420a7c65100a237446d786bd0d86079c3718d0d03da053c6f383269bd70674315490188fe24026f3c1ab0ae11bde23f86f69bb717345054d9f85160eba68fc69911392ba64de832494e70b9c0444913832604f22fbcc610bed087e39183270146087c02245f78d4e17da12ac36d06d20a7412a49119ac61c92478c9f5124a27e2353c5f100a200d22fbc0510bee13ec35385e70ada179c3bb89130dc21d92460c4430f83162c47146a78d4e1b840288dea8df305d43e046a78bee13ec6ba8dab0a42141c32880510d4e17142a4810b0d4a1a5c3448725186e03240ad82cf186a0b9457488f11182237c45988af0126236c45888d518f20e241968aa10d8e1b1405489108d4f13ec6ed45f78cae194402885f70bce29cc39185030ece379c68f8571099a26f408883268bef0144211868914e6139c28186a70bee363437c8dd305693636659801904762a946c680228d4f140c3538d9e843f1c8c10f83268d4f108c34485ef0d4e00643778deb8ef21d826ecca2b1756285a6cfc5030ece37646cf4de78e461a1c15a4bc182fe2f026f2c067029202241344a738ca237945398de69663036c5984de999ae26aa6f3cdd11b5e377c00c4de580a2108c34482431bb6) (q (ReplayFast.packedGroup 6 0x47427d8309135e25ec49f8a4f143a1ca447288e311da2c2457d88ab062e290408f86a2823b0bb42e28355023a17942f483091456365c3c584e911c60a4454c8afb00b21d444bd89af1a56065c3d34123805e17143528689024604965268a2114a61b3c6008c0a8247097434485c5048613ec06187290612239447188ed135e25ec49f8a1d149627ec5848afb11561d343a882a507620c5c52087b5023e061c28f85250bf2152409284c50996048c2548d050e0d0c5e2e2872911c62bec3a686cd09f616642f285e90a3e1e2c163861686131ca447588e3153e2bec02c874d0ea2205436789b31286287c4f48693088631e41848baa84871f9439488e511c62c045848afb00b2090c3a68751157a293c50e8a2b13f60a9436a84e91a562efc0cb83750b260c5a1bacbf10e7a03741c7899c84872bec02c874d0d9e2af208ec72911ca238c4768b4516122bec455874d1bd20474367893f149e28745158a41188a135c67e8cf70e79047e3a8874d054a15dc665873d0c0e09cc3be411d8ea21d341528de912fe250c52a8a1f145a290c2c4887c805f0974344802f023a090c52d8a5d0e52239458482fb04160b8c27d83750a3e14942a48125023e0c8a1bac2e309f615dc39e838307760dec392832702a609c2121c11d005e13ec352825d0d120dd412186a31996081c32f86430c8a22cc46a86cf09663322351c51f0a4a03c42a444b38b42332c103865f00c2190c3228329119e237439585cd11810dd63448375149a28845298a450d9e10265398be086eb1a2406184fb0e52239447188ed16122bec02c88ab06ea26bc4bd893f13ce292c4fd8d9114820cb45a3874d07621b5c3da8197089214c42bb871b0a3e14944208549024a0e0c091870686eb1ca4471805915f623ac54f83751366250c50f89e914862db42e6844309da31e45d586930613065c38b84f5029d090e16e84fb003a054c53b80eb0486168410381a485632e7c1be828d1995047601784fb0a0e1a9412e86890bfa166414d8a770ada147c292815108ca14ec067810910420a0c08e89bf1316294452b89ef144a276431984430662012c39788eb11da2d6454f8b4908c2117c33886d3022e12cc24880ff14ea1372141ccc90cbe081c10085bd08ea236a08ec6a5019e17f4344872911da2d2408e89e7143a2744198804b023606c41ca83bb050504764768b4911c62bec4758a9f16b2033c08e89b312fe250c50f89e91b92274c276844300961ebc2308491129221cc43a8855085a0cc408b81990f7e102436d8670823b238c57d88eb153e239446282dd0c661b3c4b48ac70d72082c1d8824d064a0c241bc402f8d4a1a2401782b1072a0b741dd833519e229c41bc87a1061e1c1c0a98207040203dc08e826b055e0c92158c0c3056229445198a5b149227bc17d8a2514061e042c483bb065a082c22188cb175203ec6ad89d88563365435182b08d4f1b3c60d46a38e52238c02c83751486173455e43758e52238c57d8374883f11ec00d42b1945e288452989111b81090e2ba84a1073a1fac1bf82b104d500be12186a5086a138c270841f029600bc036453d908e2b1a27cc59700d90c5e363899c851f2a644ce42438b36167c03686a5005f0eec165878d1a0a0fec171802f037e0e141bc8dbb04b60a141218326850f0a341be42718c861914021425d8d2e004a121c317044d004e3518c8d0025067619e83fc82e313e4036405187060dda009c53d0026105c28082430aea007c0b8817702aa067412e84a700da008432b80510d1209c439b8a6514f21c0c14383fa84e315d40bb8155033a023425385c300da15dc21182710f1a0b2c1fe828f06520e84582833f0e5e23945808b091106377230ac77b16fd14f632b865104ba05c42538a630a79184e3398d8e8ac718cc33a425d89f609722b0c2cb1a0a0a3a2afcd0506f9106e5a88bf286e7302c2218c2684bb10c412e801284871a8c1214317855e2be2121cc8d0abe0c5c1b982430b8a106c2f785f11b6e1c0220dc4230d121a5c3534317848624e40b886130c22129c2cf806d05821c4437583730bce18542af805108461a24352831702e2129c2cf806d0ac60144171838486e7090c20d802102e2158425384230d12299453c86f71bbe1b3449c801b0abe0dcc6258067050e170c47b874086e717c42e2857704be2a14674874d06e624222afc431048705c400982e30abe090a49cc5e50bd2006a343c687148507c616383fa82e31a8c0f884170a0205c42b642838f1a0fec384862a82e307c420b8501003e0a0c0b88573013636ca3f2ca531bca293218bc5e90b8a0c5c1d08d0d0fca28446638d5313d51f96686872911d6238c5ac8a9f15f601643e2875112722af20b8c1710bce17bc6db81f10a02105c04d870190a2006a0b8c1f1082e0a0c20d890100a205c218bc78d0bca0fec163801a84df0b3419e83f482e310c4010801f082e14042b9896100ce09bc0b8809b181a108c34486970fca006c16383fb07ea1c0415d831704852c3e5738212957b2af450f4af985520a3a55eca2d14962aa62748baa85070a0c0f84a8b898a134c3884a73921218cc2a28ace9203140404d89011bbe006a35dc7210ad21aea478c8f11b022dec6a049b985d2321a432c2e914e52146377877910a11f962e285e50d4f36bc67446198e9619da2b3c043008a) (ReplayFast.packedGroup 6 0xec41da8031132e249c4f98443159e13b444386770c6a03ec10589ad064a03f419f89c485f719044b3899b140a28344ee89f1031e0cb439588e315f613b402c88eb153e110c443874f172219dc0cc820f0f4d0a6e196833113890a0e107863c831f1b3448240c38662012c07f872f11c623b402c8b490a6a02f60c7811880ff117c230849109b9017629e802f0d4a1a2402e89bf129e262c5288a5b142a297452b89ef144a0bec107872911ca23ac47188ed161220ec5958a9f00b22d2460586d1017a01fc39e849b0d8e1abc1b3836b0e36058c65d888a80ff110c16d838307160e3419a830d061e07cc10380cf00fe030c4ec855314661e0446181991755030e07f873080ff262c4a789bf14d201fc53e8825090e0afc691897d13b102f6584820f041628544c5894f137e0ec405e873d09361b1c06180fb032e0c945348329067229f44ec816d02d22e0a061c4430a66045463c84f5033626b205ec3b104160b6c4a789bf07060d5c46c83350f0213cc27a8325061e154c4d680bd030e042202ec689018614f401780130d1201744a38983136e29345298a2114221b3c3198769181622e454f8b09118a242c3a684ed0b8a362c1ac8a11136e260c4a3873d0aee126c3638ceb0b2628bc27d829b0a4a15b4075828286b30e2c1c683591a2633aa02ec6890e521a9434488eb153e01744f3830993d2185c4ef405d8d121bdc47688ab11c6016457d88eb16b2239441d8b0905b61a9402e8a1d14960cd425c86d50dae0c2439e849b0d8e1abc216875106d617840b1899c885b15dc36a893f12f626bc1da874b0f4633ac48d869310aa164c2c78873145610b4520894909f60c4c3ea430987060e2c1c6830d061e081c1008d2106121d442e285e11b22267418b84870b7a15ba184c38d071624fc4bd89af07620ed43a58ceb10ba29043c68308897324fc4bd89af0e9e1d345f083b107660ed46c885df0f1a0d7c42d887906121cf42bb849b0d8e26744a48593194a28ac02584fb06262742184c38307160e3418683f9133a081c0e2848700d9017637b88e315f623ac54f8b5911ca20ec584854b097226cc4bf8943143e110c27683090b9a1784380873d093615ac36d874b06be21e444f88cd12921b2c22c805d0fee165438c82d9084a053a2b5ca1f066a15aa380ca1f128625fc4d988eb16560b6c1c1838b071a0cd418681f3040e15ac36d807f14d2209453e82bf090e25f469189d28ad7238c02c8afb11d62a7c3a78613110e0ec464044b98d9e26544b48ac70e9a12e41da8c0b0a521114497899f11b20b644d6453d8d1200bc352854b0a7a26fc4a78a5114b628546e18a5d14ae27bc50182d1071217f41968aa10e5623945848b5511b2308468185090d3217fa29ec56b1376293c52c8a5513da2804196853d0e5515ae6cc856b132e27f44fd87290a7b23ac4718a9f15f614f22b5c7290a96239447588e3168a2c245aa883b153e2bec37b8003184217f424d856b0e02264c29e89e88e030e2416880311a060cb4563874f0ea212f45708699136625fc42146f791d62a7c5028a0d141e185e3678c0a8ad7279c52580311b9d15a6682853785c6352a183c3d10c8a190c39086a50d1200d42f785f10ef2319c3b08d2f044e317c3c580170d9a360c39788d5119e0ad657a8c0a850f00bc1e8825d0cbe0ad41008207072a0b741438378856b097432f86a5005e0ad43bc820911d20f440ef82e90702054429b80190bde0c1a29bc6ef058e0aea1cfc5ef17f90dfe2218a22860f1bb43b242b58d4a23a4017828d068900be646802e84db2bec5a38d91158e09b2158cccb0a490a1e13582b50e4904961dd8a82805f0974352802f024a19040f883751a820ac432081f106ea35040a883cf10ca0a1a092c02f0c820dd40f886a504ba04941bf81c302a206b40d58865044e0e7c3f583070cbd0e7e0d682878cbe23a4143820886ff0494017864106ea1a9412e868906fe0b7432f82070402089c1cf81ad03563144183c30706490e7e2e2864106ea07c400d801716ce0ec439488e315f623c40a5839f0fd5128e1a58d2286ff19041ba81f111f229e435f86c30d9a15a41bf81ad05c60e021bfc5c50032005c20884a311610496017864106ea07c4352825d024a070c1bf82b185ba197c10082b086ff19040f883750386197c0a888e914f20dfc10483cf10c90dfe14681ff06fe0bac46d41c3802e32ca092c02f0c821a9412e8689024a197c103820105ba070c158cacb0a02140c04341c38c820dd411382dd03e21e2c00d8111002e024c45888cf006e110c39488e511d6238c5808b5915f601642768acb09ce13ec5d585370562008c2e686cd0db6124c11d86bd1b020d7c18b856b073e21e44a484610096327c0e180ed030912ce274888a824b00bc320837503e21a9412e86890c821ca4092865e85632f1c57f412591d21afc36186cd15fe0ec4259812502a21c8c1c0412588f223a42598151024a15bc1588c730b8512ce474801904120a3454143758dca1f2218bc59b0eb5090e5e8820883e311fc37186bc824b05441438c24823b20841c0402f823a289435289ef14b6295c528894f137e00bc2e2868905f6110c63c820b0e5203ec47180590b161a4c5d586d109ea26b407f89d902470eec6ad411d805e1714352825d0d12048c08e8124823f0ef40f8411d8b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132433f44d18d0213443414bb79a0a0fe25cfc6430c8a0222154c2a90e192e3e3208374970f190418d421f8a0236d4021821e96f70f043b14b75858e1c325b3c0db06052c4616383c316211dce3b98a2a92ff250c4bf89b314fd0b16162821b0491018e322806296a315d45db856e968f105432c4b1187fa0fdc0bd81c8853f0a7c39e43658f120d923f3c4e90fcd2c1e103865a80c30b741ce8061061e081c076806c960b197c12e865a9607028c0888c6895f30e141354acb8e9a1b343b44a9d955227ca040cb0101012a1610384a291072c04584888311252a0e3c682c70dca1c3253ccbb113b129de00b801b14ed233e00b801b0032233a53bc01900451ed6027824a813f036c597809f06050c1e38b83068ca31b5c3da418f8ca2063a53ac6911a7129ce2fe8004916f06b4539455b89d6156a05dc2d50175109e66b842681871a4406140318e9200c2223c447116d063e31f818e8deb0cd437a47318d221cc2539c08d1ac91b4e3c68bec8ac301ac2b0436b81160daa2d1c51d0b4513be31986d289831e3426040bb89de02ea420c53b1081298e1688dd685870cf41614519865a14621e9c77907a520a619a882894c30b7c688447d812211f2245c63f091525c620b8c5892c3173464549498156095249cc715196a1392485c2ff0fca209a482c25108d5220e44187f8920713d45ea490184022dda47cc4a70cb11ea63d48c2091e7317432c4445888a19e2478c6410cb619646e888db9bbe1f1c36141738e4a078c32d40f7851a01b205fc0bf02e603da3fcc2cf0e362a7418744a5894a1c521ebc01f0a060f5c2ba46538ff22b3a0c7c653031d22ce1008cd086770cec338406585be019243ac77516fd1bd616d86f5170d21565ff8a028ee728b43678a3285130a2414683fa8d772c1c5f845cb8c6a1e5a1ebc4cd09090cde1028336860f18d431b8793075a172c29742878ec60ae44594013802600bc1438c5f0dde1de446d8760850f004c0178287060d0f4e37783c90ec90c1e183803507b2070a183c3d700690a1e01788f1073d004e01786890d7621d42e285ef0be2004c39488e300b20a1c1e9877300362152009c02f0d4a004c4798287805e0c1c143487590ea1aea0f8c64103e11aee01786bb0be217bc2e286890e52238c02c88eb153e203436686ef002e1e2c00c801b0b1a233a479c4fb0bce190437086bf11e61a8c47c46bb805e00d401788f10d12004c39488eb153e1aec1ec83d7073e1d7c00b878b0032006c36688d51816233a47bc4110712311a35dc6e10d7523c63bc802e91bb0b6c65646bb8c822c0c35f87c70cbd0f4e13286ef07a60dd435d86c091b70f641eb839f0385235e3bc8b7e91971b3440648c1935e1f244cf48b5941a28146d08baa91670f64552489f838a18aa443c35107f921f63268481120121d601783d100691aee35d803490ab005c3c580231552233a423c6e11019210e6d68896897b27c419789c6832b1d4425e8194908303bc5ad443b8a02140c21d417982f205ec187483d841603ec19e83bb064920ae05780e08fd733fc6b887908fcb0b44427423b803608ea1decd05077a0fea3eaca0b05a227e2306c09d013218323e4c09d012e110c23046af9a0a1aba3d0c0190dca374a02dc78d00b51df61a881c707fd1dce3278375003116a654282cb0b511da632789708eb71b6422386708e6f0f3c1e681c28e0f089c1924701802e31ba37bc87309b51ade682826516d11abe1bd83790296185a31ecd430e9e0a5c15082328c2f097c03645bd807e00f433a45b787222f3229ec5930ffa1cf225cc68916e910b63678c1086af03ec3cc42fb8dea0c82158ca0d0d9e283a12cc8c7121500be646802e8457040c021418f85b6197c18886430c8a1dca02ecb5506ad00be01780130d120174320818f14a2296c51282590cbe081c1008c4b08f212040368d3311ae08ac281814901ce0ac4519425994ba285435286410026280c16883890cbe296c4f78a03065a1a240f985b6831f0174320802f0026063c32f82070402312c2408259085a236a12cc013031e0174320865f040e00bc1008c4b08f201b411584810d4a1a2416d82590972277c45882fb13c112e61008641040e312c23c848105b612e419483310a7a140c2b5c641186914f669188b48973190410382010e5612e457f86cd0d7e372c3e344b98c82312c24081f107620dac216c50318690dae0438089066a2f7a17dc5030292039c158c44306d6033212ccd21120622ca115c4fb01e60ac20c7c02f00ba1a94009868904b229640c78a2080ff0d7c43c807e831f27fc50882d1071227ac52686410d5200c417d882b0a8a110c216818f13fe28441688389136e251c3a78677120e08ac584883b0606102c3fb816d0936355a216c82b06af298455f42fb907a24241b386b70e9d0966017805d0d4a004c3448258817b066405e42598a960bec00185fd0e5223944718b0916aa20ec57d8259135e25ec49f8a4f13ce27ec1c48c2100620cb42dd849b15fe1d4425e86991085096639488e315f6239441d8b090c82152c1ab895f132627b44ef89db0712308416884ed04b21b3435f824d06b20db43a587a302c631e4120807884b3110c4758a9f15fe2b3c33b83b3076a09621abc7290c82063c1ab436b81f6230a1acc38905a20d9a1abc8eb11c62bfc54f8afb00b2) (ReplayFast.packedGroup 6 0x1044196872f11c62bec2e58d4114e608ec4a687870062172c5638d408047172c6a0802f0e02035c0e1868d0036006400b8729004a008c04986f5006d024e08880a30a5100de06b81c311ca2c2420885b7005e1c0419688e315f620ec5aa801b0032005c0498037115e23dc0188d19032a2bfa0a7c3b11589009600d80170032053c28380d7038600bc380868d0b96350439488e510762d545848093004a044405186f508220cb427987190a5222bc47b8a73006234646d385bb18422a840af85fe8a530eec62944f39126214c16788af07760c9a0a7c71701ae070c01787010d1a172c6a0872911c62bec4758a9f0036006400b8093004a13b427a84f3119e1784294814e919f172c06b80170032006c27984f50386350401787010d1a1ca44718afb09da23ac54f8717012600943a888cf0d1a110c63c8675032e26b241fc641107d172e00c801b002e172c46f80d7038600bc380868d154a008c39488e51602011466a811100360064051801716fa238446a841104760cfc2098c9e954b2cfc55285cb9606011466a84f1008a33545a885850b06006c00b8019115e035c0e188b111ca2d5401787010d1a024c01280370222028c59a8a6711aa104447b833f16c616ec55f8aa1193e224c3db81f501a2172a5a8c01b002e006445780d7038622c44728b09022230845338410967f006c00b801918992cd619488d495ff035c0e18aff116101061b789a10c0d00be08880a3005e2d5c6a0402f8032006c00b80470ee2233c06b81c30f1600bc66a816110e223b4458402f81ae1d2400d8019002e0104051802f059a0cf41244b2998ae19da58ccabb0bae33d246ac3c7064922c639687290d120ca400d8019002e010405188d50f161a3458c88b091ab0ca400d8019002e010405188d51aee22c246ac01b002e339437a8410919b13cc31c88928d9714ec6ac46b59466162452e441f898a107a2adc045108e28e206fc9a7008a26fa005cb09160213ac557850d050205ac24c8bbb0f3e017c3e9885b119a156c00580df05ea235435a88928017002c215455b960213ac28684991122109436588d501be02b405588930d62156a46acb010a1a126454888d50f212bae5ae8ace8d5b1ab42aa45398a722222574c22319b92ac626588ca94ef13a45144a6d8b9a2db43ce80d2917b175c06947818f020114451c4e91179086e10d88a2922b016456d4913840e01b2479c43d088229aa335c66b147a291c2bc8a3091ab0b4c365863b1125232e0d585f4912f18fc59a8771078a2ab2443c3c507f117d62fa80450bf121d6274850f0cd615e451e44c7898e134c31645e789d628fa022c0450bce18523dec6c50d8e1eda3c3c01b002e006446a444d8376221a20ec41d0899055600b8b51174a005c0aa84848eeb21c429947398c7e1a5c33f4735827a073c1b64045808a235a041c33505b6020a399c6e7187d1bc6142826a869f08141a7830c8cdf1dc410e86651aa22ac2332c21d1ad1183e01f803b122917c631f8d6a8bdf00fc01d88c2859318fc60940c98cb6080c036404581ae17c42f782c90032032400b823b008a29dc62f8c61154a2c0c62386f5078e10442b387b0895f00ec614410d8b1213a447288e311da2d145808059115631145f880d31a5620643028607095e043218ac18b18510b2606b8315059104360c5810d13411396520868b1435125e6de865888f729045148aa914350f5e135834482ab01a423a808702a90f2624b84910c090a9e15387c6873f15dc35143419206224a164c0130681011642380448583244c1b641738a762e8a0a4c2c91961030626a8bc8808b235c02280c10026179c2f781490b42139466587790cc905262f385f10bde011406084fb002605cc0e1839f1aea10c4219814882e7011406080130be217bc2e283410f16233c221868b0e52238c465858a82931394377870f058201b40a48b9f02e602221cfc4fb112e147c2a480e5199219621a0c6ef0ef22dd20ffc3f91b3e0ff20bec1ff16ed0116022817d0de235bc3238cb7183a0f2c30740458c7e13ec392869702fa01141a0856d0aea169461b86590862358a1a0c63f099223ca0bec69702f90c563bc878682fb18fc59f843102f90ab63248a6d0035011634b84fb167e18fc2188063008a1c920f1c64917bd0116175804482fb17bc2f88bc681eb1dac19340c98bde17c400d40c18eea0e7c06480c10e422f9c3ba801707921d844de8bce81932f9c3ba84fb068217bc3de80f481832f9c3ba84fb0e4a030400e82e9019200642f780f58ebe13345d240c98eea2f9c06084fb0e4a078c16f801d0e720f2418a8761055a03240be865a81932f0407a40c189f61c945f3877508f6032443a80c10bde19bc3af85a107ad030627d877517ce11ec39280c910ea030400f8739002e2d441e485e70ec20ab40be87350cb2145c6ba417d89f60974292852302fa1cca43acaeb002e17bc594447b97ce13ec1a085ef011611ec3de8ba486831ce45f3877510ea0f1c1a0876112ba2ba25f3c7750be2318a5e3c44d178d2f7e37d844b0cfd096612c86b897ab023404382eb15f12f4660b874c979b133c269867e95f32be41c04681855e0acc3404a7994f228ca34ecbc7014a2ab434043658d3a0d92022c045008e1a0a536c44b14d9107e048808f0a02107c2b64bc78d0626f433f44c9899a)) (q (ReplayFast.packedGroup 6 0x21a353c589175d0c5e18b86a68d3b2404073830e838713ec240843103851a162748a8d0e5918862748a9885d713a454b872c85d30ba417541eb8e420c8c0f58032821b238c0868afb032905be0b3816f0c0d17e638c844309d6222445c8aa915a614cc56786750bb202cc1518c288147110c278863301450f8607883e08bcf04dc53f45c1920e1d422d4c5cd0b12249443d8b0110fe2bec45388fb0ea2065442e873d089221122b3c3c107f1142e0d6869c885b29044c68a48883f0874342440d87aa005a201c5c919150f4e221850b17550e9e190831f12ba007411343158c420e9a170c9df1756279a156c08f011a1bfa066c0cd010d041e50a82d11405010e08380428553179c519409381261cfa12ec2b70551011e02387628443071c3c683fe843f023458841ef85b60f1c18f81ef0dd61d9469d86ed137a089c0df81df07fa32e420187050b5618aa0f7c3d30f16187442841c98f1e1e1a04dc1ef13b60cbc194809b13c607244ee8003078e279410f89ed18622c94170421f89e2171c2be840d184223ec47a8811109a333449841c98136278c0f789e506520b8c1dd85c709e2072441689ed0afa087c4448220843f2c24448873d0aae0e0c099837c839307bc4f283bb0652276c19789c305c6026c4f181c9043e1fc46368d31063e005c21c80fb044624c42b38871089623b45ee8958843f0ca41dd809b13c6279c156821f04ce079c12e421f8776026c0f78329043d0ab6157826504bb0c9404289e901f627bc3678b18843f279c4f289e30b8e089c19280fb18f2277a04dc1ef13b60cbc4e18329008a000c4ee82e3077607240f789e5008a27bc00189dd07760ca417185cd0b52026c29b837902a217044f4842d0fe20c54165825b002e10e42b3821f055a097420f870e885b01144f789e7085a279c24fc68b13bd0c563f8831f044609aa04dc5a903de279402289ef13b6000c4ee832f0e4e0e0c682839b13da026c18a43f18e1e0fc4385409b8136127c23a8087091619140098658813713ec022856d013617e426285eb886612a218ac5cd1326257c4f08b810b121cf447d88f5062a23fa2d4c1ef13ca01144f789db0006277419785cd1326257c2bb85a913da17ac1c18d050e7a168447d88f511fe27845c0831590fe204457d8a9911562a446958195062a181a2f5c1ef13b6011400189dd05c60eec2d489ed13de27944af837911d217ac25385a113c2248464a45eb83de011400189dd07760b8c1bc88e90a6e052c2d4857713ca27bc19485cd0b8601b435782cb04b627a41fa85670362181c4528afb12c2279c31f8a5e8b531e0c2d445c1937221f42b343d98ede30c4636828b8eba1d82110cce1126107be4ed8329065e1e344e181c70f1607bc110853b189e0b2c1fe83c5002e1384545862c8443270c0e381ef074e27b42bb878b13c20f6400b84e1051603ec110806b00ce0b2c2e083ff07fa01141c183b113de17ac2cb4221874e27b418b89e304420fe41c18183155e0ebc47d8811157634ac4f785c50dda2a52110c3b1078e08844f743a7874e16ca145c9c3038e07bc2bb89db13da0a2c1fc83ff07620f1c1dd82cb13de277418b8c2113c623d457d8944851727b44e181c70f160f6400b84e103de15dc1c1828b07620f1c1ee89ef1b6217ae36687ac8517060c4e181c705160ff21ecc9c303de071c1e2810507b20fe41fe818305170a2c3bf41ef838e1e2c4ed81ef0bd6005c1e2810507f20ff41458957024e05fc3bfcd31075d17ae4f681c71246264c270862f0c56277c29d85c50bca17ac5c089e113c627bc2c0877f112a23ec48485570aaa1cf44a28195091e064c422477f90fe20445a2850d0efe22f20f7c1c70f160f641d3801709c218bc315853b0b8a17ac26584d3170227bc41f83f90736277426081ef05a227a4671869713cd0e9e1d38bee907f1d1c1ee8a8a87b3071c1e28b9307b11e2e1638d788f0f1bac5bf42e1901a1b9c37688cb1779075e31b889303ae19d2138cc6b0b9a0114501410399b6155a00dc10304e2006c04342df85be0b84043477581da0ce418740e781ce021a375c5eb0dd502fe05f830e8ebb134c2fa470192260c3237acab5094e20fa375c5ed002d0bae17580868d071dd438e43438686353a153c70b0e1a13844b882a70d81125e26884970d051b9637186e5002d1a9e612809a8c530cf459e461f8eba0dea074c0e9010d0726081832082f305e40e445ff96ca32e22e5c6db07661d3a2ddc78d113d14a631a8cd28a07313c5a745018cb61964103843300d9022e1d286c88113140c2808087810e022c04480168a4f152429344f39a0a0efc1fd43c9843a1a7c1e444398dd61ba400b44118a8e18a21ecc78507520fe21e4c64710b10dae52c8bd114b508ee1468d0e844325143ce8aba8387332c42141958e9a0a943a8415586a22d02088c5d71615028e2eb86a68127129c21c404787b2005a00dc61f0cb1006657d884d10c5005e0178d410032006c00b804700461e2c3738738805f024c06b802f0e02006c00c8017115e028c1d8803106d61042051c01b002e006406b81c31162238c57d80230f16011c3a787510d9a17142eb88ad0442008c3c5801b00321c7c3238154806f0f242864025809601fa011c01b002e00640118093115d008e06b81c3005e1c0434680170036006401188df16fa) (ReplayFast.packedGroup 6 0xb3435285250a4210c4075804f10c60b1455b878d0a9121b637286be90832abc07045a38e3e1c8c0ab81fd0b46361a3e4c5fd11391d7e3208b0488bf2c241c4873d0b0a126c08c883b05a2117c39388928ddf046458483890e7a161437787bc816b2c2428386c707121cf42bb849b0bfa04645aa82d115c22afc17f8699113a033c3de8cd90a421ffc29d86ef000e00e44ad80b503f11bbe24d811910760e2416885e708be224a337cb1900b9179e31d86c70ebd103e4c1894714d5093e3528c82826b035c4a38983023220ec1ac8da7049e04d42f341d391b229320d6c6a5059a0cf4125405d808a035c08c8b5516120e2439d82d10e7a15dc33589850ef2017449b8a35194606b43de87d103a62afc17f81f31a1e28dc46c80cf0a0e139c0578521150203820e9c04505da0cb4197809b139a1a9416683c7190632d422686ef19a906b62ad805d8ef2011406b8b0907121cf44c2873b0cd620ec16882ed15e60174196832f0136273c3378a4109e223644b286e1035901761c48b0915e624ec4bb873d0b0a141c24d811910762d541688abf05fe07cc13f87bb0f6e207c3e8845f112618c439381d300ba196c211868914361cac4758b590ebe252412a804b081e337a3afc83b19b21acc3af445f8aa213dc0e78a62881f103c22f475f99be0db2393c27f1a7e329a0d6c75f0ec20ec40d683590bea093426586c08a172f3428545a3849a079c5fd836682fb191c592411983b61c9c08c89a316aa2c241c482d106aa21b44d380df0e7a15dc0be89ab000a25642d184fb0a4a10c4039807100de015c04c8053013a01544cf80eb10c617344ce860b0d162a1c3e445a3819e0c0c0f98b050cc219042d1417d96120e24436873d0aee04644d189a709f61c9c43e832d065e264c4c789590a761b2c420817d16b521f6436899f01be025c039807100de015c029809d00aa21f4318863f0c8226744bf868b0677110c367833a90db13c4436491795ba2302436c2d1112618c4436857d135621f4196832f1326263c42cc6a5059a1e3442c889e90fb267c04b807300e201bc02b805300aa2d5455f805d03e6108c32d8d0f0d4a1a244ce89930e56110c4758b5908bd04665848c210232076e06b89b6823313a408c899305a20e242c08727134e15dc5aa8b0103b6035418181f312b2342433041db85a2224c4d3807100de014c41d887d0fda206c09e81db14c521f616888931326254c48b8ac10f2e18ec31b89b3135e21f407588629583100431a80eb10c626ba08cc58101be1c9c038806f00a620ec5aa838905a20cb401882ff06b2369c06a8509027a224c3f78ac103b502d6195838902262cdc11482ed016a35843f98ba3023230244b5411980ea00ec19588ed169206dc08c4ba38bfa000c5798b9f808a25ca22fc69108bd101e2038d3c9727012c68a849508c52e063488a2496fb013c0a44b7781ae27bc1968a5a96eb035c52d4b658a3a145c05840138d2e004a5b1c2f518912d7616d8da296af2c242db4b518c86038a404c21d04891fc63f88809064105ae0b3816b02352d3e010864f09050576362815c8d8706fc27944838d7e1b0c266848296830de41e6c3cf079a005a59fc0ff01fa29aa29cc53901a52cd659e876b0a6d2cb61d383210122232a592c6df0d7d0bf61c7827f05f922b63a686cd0cc90c463bd850281630c4410380b10a460c3c21882de862322b4188494981c200244a445d58baa17643e14a5f8c86297a547c731151e29d2457c645115d22b63908a5f05bd153e2e3854e814301ac050440d8dd6103237ec5850f6d140e37e8502881b10343b14671809622e4456435d8b1e2c72096c0e3045604b2151c675054619c20b7c5c70afa239447188ed16120164455873d05022244278853102de181c30688930aae062c0598bbb06ba357a58cc78d039105763638c8b158e05744ca4b158b0a3282588cc4f02e52c0e3bb8c670dd61d7a55dc1bf0f1a1c1427184f286af0ec41ab8aba95ff05a408d441f8d3e107a562c04f1aed2ade3868cb50dfd002e2c0800a92a31e3421c895108722dd400b480f8bc2203a552c3c3078a005a17dc2db05f52a863c683a107f20fdc0e28a97859601b2546c6eb0ec929fe373880c93bf1de43738c22931b26340d1801c931b03140d1801e927b205436c893c92e3270418f495d831a06da4acc69b002524863948b150b6d23fe36c8af091ef071c3c6815491bf10cc1d048d583520422467c1df041122b627788ac917b1c8459680ea9163085419b8901115f190c04348ad888613c443088890a662b4c07f807e913f071c19f83fc90730b343bc83c714ce16cc41c819f156d16ce1e387c08b232e6c1d48d0f0e8e080c2d942eb8b22126417548958ba621d60c686068367174c0d948638d36225c56a400b9602002c4a0485987860f14422ccb5002d140e375876282fb140c0be80e49087010c0a080cc907f141c43a482d8e4e00c23bac14d17a913fe16d877485cf13f46ac415789fa0b9a075c2e502ad021e0758086828f051c04341418282021a0a6c14d010d0396072808681c7038c043415382a6021a065c0cb010d0b9e27f808682af0b9c04340c7818e021a00fc01f02ad007600e81568213007408447e39396273455789d68f5b2364346834c8f0f28f42e38a468eff033c4a046af8d6a29222bfc7e30afe))) (q (q (ReplayFast.packedGroup 6 0xec447b89d88093029c41d8359039e01da017c0d7000e260c01780a70056046441d8b0907121cf413f849b009201d41ac81cf00ee08a46ab86b3014e00ac58483890e7a126c13f8119177619bc16882ed0dde224c0018cff0f9101d6053802b16120e2439e849b04fe0464017800700921e7c41b87d301ae042c5aa82d100621c9c19982ff11261424415404981ae20ec5aa83890e760b44176835502b6163c0b18699148a0da4194878d038e0ec40ff4007805e029c0f980d710762d54584838905a20bb439e827f0936001c2c7858502c61a64057836914c60ca404d83b1039e0b342d18a3512b2092c09a80491436139439481f911d619844008b59084621dc231400796120e2439e849b014e09fc015811910760b443cf87b70fde1ffc03a80050452001c11c80770012073c1b3836d076a04f203bc0a7161209fc1c4873d093604640158d24800f001c0fc4075814e00ac58483890e7a126c13f81190f3e1fbc5dd802f10760b4417685fd0f1a071c0578727016a224c04d815507620d646d381cf0172154444e813d00ea33fa017cb09071200bc03b80050452070c0898af312ee08e2089cb0907121cf400282290936029c13f802b023220ec5aa82d1139a28d41978c9d022629ec3cf81f70f6d070e01780d7000a029c0f98959038507de47187ff0fde2bec0fc880b0e6901de58480d7005e0e2439e80a703e619bc4c2801300ee27ac0e1c2cd067a1ed209ac33d101101de1768229000500be05380d702320e241688077038600bc4ea81f316aa0cac0898c9d026907c63478633067504d609a86c503e104d60fb8983005624d44668d56805f035c0e18077026a27ac3c6833d005d07c64338a52838701dc09a85fd16aa2c241c4873d015e070c34c80b483871e341768329005e026a05ac2d10232029c0158b0907121cf424d87271126139c13f87bb103e17f441d8b5505fe142444e82390aa2001c4b780b504a902be0538b0904fe0e2439e849b0056046441d8b5505a220b41968da705fe1a646ab81c30a1202ba03bc5fd014e00ac08c8b5516120e24168868903e21cf424d827f00ee20b419686990e56355c5a28c5480ef035c03b895b138608e44ac89cc8473029c584827f07121cf424d802b0232117c37e4077814e2c2413f83890e7a126c015811916aa0b4419789b5193a0c0c44e87b700ee117a0f8c0d713aa07c435289ea83e3035c053801314761a2408c8b5507120b441958c9d02261a5c0f88a21149a12640258495091e08e422085db0db212fc42f845c8473035c053801316aa0b441c48a3b02320cac64e811303e21b140fb802b130607d434b8a4d0a521e5c40d883b04aa04dc3c888730f26288402584990d1217f43d189ad081e0d6414982391026094c5c941f1930600ac49a86970a52293209ac1f10bfa0a9c06b89830956029c015811916120e2439e849b04fe004c51d858519d604d46ab42a78d1212ac053802b01ae046458483890e7a126c13f8013054e141c181895b139a1bbc2c28d568607029c584827f07121cf424d86890056035c08c8b5505a20cbc64e872b113a23ac42b8a9f076a00c467583b30e4e16f44af869f13390a9e0538b0904fe0e2439e849b005604645aa873b05a21f8c19789b5193a1cac4b78a2719d6215a0f8c4e10f1a029c0f980d716120e2439e85770e16134c56b84e10f1a32d433082cb0866313c2dd806c83a71384269870a81c3255c09340af8aa22272017c2cd154a0ff40df802f009e0b12053cb5505a20e24181802918b6046441d8b090e7a126c0b680af01c21e7c6ab87ef0fa6029c19788930d660d9c1b681930156210409e40a785a2035c057811916120e2439e849b16aa0c0c014816d01c2355c0e9866318b60ca40f889d5065627ac0538ac483e3042c33780d714b62c241c4873d09362d541688303005205b408c80e114fa20cc6ab80af18b60ccc0e1c0d710760b4444980310d660d62070cb5505a20e241818b090e7a05b462d866f01ae20ec13b87f706da064c05580e10b022d9c09e87ed106a070c2bf8a5a83872d54168838906062c2439e816d107609dc1b680ab0fee064c0708581027a09045b385890a0e1b1c13980af18b60ca433781190e760bb4196809b0d4a070c4ec89cf13a61f8c0f8843b15060c5c01741c3876223dc2c4873b1492290c4bb83c90f46111c26b40e196aa0b441c4830310762c2413b836d015604cc3fb819307621b1c057873d02da033c62d83290e760bb40e1832d065e224c04d80e10c621f343f4813d0a962bcc15389cb11ee19aa2d1c78d113d0a9e35283550b46196c32c81fd086203ac066822b0086273c4e986e50f1a0a9a0e1cb5505a20e24181883b161209dc1b680ab0fee1cf40b68c5b0cde035c52d8a2f038603843e788330aff00c419941c381ae1b1c529864105a220ec3fb866f14b60ecc5aa8389060609dc1b680ab0266064c05780cf18b60ca408c810b0656013c4f581ad0d4a0f242d181fd0cb20b145268431112618dc31a80eb081e03342558043002d02be5aa82d107120c0c584873d02da316c33780d7023220ec1aa84e70a1202bc43e82730d8e09dc3fb836d0326154409e87ed0fa203841978a53145e28ec32081c30afd21f6057850909ce05b42bb849b019e00a4194879f1aae1f4c35480e102160cbc1958a2f13d6) (ReplayFast.packedGroup 6 0xe400387b88437001c3cf4215800e1eea02fc00700bd081600387b683ff001c53e41f9800e2eea0f7c0390a85079600389ac83b3001c01c8650839f1b9435e41b988861f9a0c2c68f159d04d64aa84a1169d029e19188d5063d010616f8040813b07945a8403f8ef201141a5839505ba201c1e0803f0df206ec00f801d0083038c187403f872a159a01ec039032a3114020403b800e2cec3fe8cf6807325ac04e897b007200fc31f86971a1e196421181ff12ee00f421c8205014e135422d885f00b200ea053c135013a25ec31f86970cb210c4687848b014e1c2c38781f9059a0fcc036820905be1a7201ec96b03fe073c09a809d12f618fc34b86590862343c245808f0f2a029c102803d12c60614280403d83e604d4102803d12be080c036818583720612053c09d12f61a5c09a8d0f03e6122c0f7898701ae260c1d08d0507e2258c4b386e7014e000c4728a7b03b107fe04e897b0d2e073c09a863f0cb210c468781f3091625ac0f7898701ae260c4a881bf03fe01b4102815701d2061469a83a11a0a256c4b1896714f6029c472420583e607f4100895f007a258a0c2c0e90282061201ec0d7007a260a0ffc1bf011e1e345528288839f04d404e897b0c7e1a5c32c85150a3a145c0ff8d0f12d607e466581cf12e507fe09a80d713060ca40588963065a0cbc4af81d983b2256a0fcc0d7130607cc04e897b0d2e18fc583820312c6257c01ec32d007907be09a809d12f6076e470878309161a5c1d489390e8e0b2c2da41cf89e2035c4c18c7b103100f606b8983007a00e434887ab17ed04d609a895f013a25ec34d896f03de02744bd863f01ae260c0ed895b026a257c53d81ce83ef0b3434f859083df238c02c860e83b704d44af81d9813a070c4bd41cf842a258a0e1c63f0d3e087456f8897068610e209ac13501ae260c348896a82ab2c1c251413592de035c2f7898281bf0f1c18840b98ef602e201dc03b007e14d449885cd173e262a05ac6e30ed102be1a486a5040a0b3412589010cb6190c6b680e3009d027606b898312d600f401d803f0d161ca447588e3153e016433a87171115026613889f8812f099c12f814d028611dc0364007800e076a039c5ab0af501c63bb8b0318ce1bb4206406f80122c3202bc4e11b6101560a3806c800f015c4d58055000e076202bc155016a264c19e899f009e015c4d7821d1aed015e003868b088602ba02ac5c70b9a037a029c6a51161001e04b89ab000e26ec3c180530132027430588a9168a1ca44cf86890f0602d44c982cd0d1626bc660863f172e24e2029c5c5186226fc2e4865c800f025c4d581c3137e173404b89ab026a265c0e189bf01320274305832f016a264c039807100de015c02980551152229c4528811168a001c57d899b0ea21d345c483b7133a21243ee87290cce205a0e1c0b513260b3404c809d0e921de45bf85b301be17141c1857d0c121cf209ac1350e92037c04b89ab016a264c16d8839078e0f644dd857d012e26ac19480b5132618344538b0916de1cf209ac9bf012e26ac05a8993133e073c0e18729076223ac63f8134839f02d44c986890d160c744d741c38b3a1ca204bc32902aa263c1978997012e02d44c982cd0f1a07244df81a90e521a241028b9b197106a63c682cd11c62bec3a783b11542058e3528b9a812f02d44c982cd133e013c04b86890d162e644d74097816a264c366899f05b6058c4df809700e601c4037805700a6027402a872911d62d643e28461084610dc20f899d0d9e30ec4d941638ef60f1c10d8a8c82ab02d442c8992816b035c4db806f00e20154039805300ae02d44ce868d122e1ca209ec2e31a0104d65ac88c082330b6c1d28da281730cd40f78b7f0dd6071c3c540b586ca26dc05c8365136e046468781f30169046608c8135136e1e2408c8135136e0ca461e4135865a0b6c4cb412b8e5215e42758ba68233076c4cf86911a1e07cc05a86971a1e18fc194832d0662265c4c78207040231b42518439172e19fc1f88659061e105407141138512082205cc691133d02d6395822d1a8d02be04b809d15a21182052c68b0e5101de004832d069901d61d0804985b633ba017c1bf0c461b946d8402b86960882009c63314ad00261c482d105da2d54337802f00122ddc00182ff019e004c59b8d2713b228cc29d8957070d004e5aa838905a219bc017800901ae296c4f780a703ea340c1768003131600ac08c8b01002601243db84f71126179c6ab40498a962ddc17f80cf0932160c24a804914660aa4286404993de2e04512895715de276429d8386802719bc01780a703e628fc00986c50ebe295a009c66f005e2d5406b8a5b001227bc51f801305a2029c0fa8d03131600ac0f981191776196c31883408013029403a82290cde00bc053802b023220ec584838905a22924579873d04fe126c3cf87ef009201dc00481cf05810296337802f059a035c52d878d014a0cbc4ec88f7154a1a9465a40a58cde0b3405381f30d4a029402782470d4a1e34166865b1906097465a8d0f18810296337802f0d4a0e2405381f316aa0b4417f8a25019e1e341668075045200ac08c883b1602071c1a888f7196a09141d880a506b206a40e78275025607e429d880114661e045df87ba80eb19bc01780d714b620ec5aa8b0907120b4439e83db02c61a645248369065e)) (q (ReplayFast.packedGroup 6 0x278c34888e300b22bec4758b2b16120bb449b838306ee1cf451a85770b2602e451f8621101e074431784350c7a171420782390e9a2aa43fd40838106143a07fc33505b6055406b8a3b130203fc08d89cd07c23674100875f095e0e0c0ab8433073e2c7208dc0ff146a278c50c811b03e605ac1d08049019e062a0b5c0d71476055407f8a3513c62864348804b023607cc1b1820b012a05ac51f872d11d62cac4be829511c62bec0858335126e121c0b68b1d0aee10cc08582db0a4e033c547416d857a0bb41c1827b02da0d640ff84ab1016094a0b5c72d11da2d240b5835c8237012c06b8a3b0d22055439688ed1692238c57d88eb16b22394584833505b60c345a18383019e1cf4398811b01f6180c3008a671a2a28fc21187510762339c32f416d866a0b6c55283f502f2067c17d40ff866a0b6c4c089e302da154c024830d019e03fc257418b81ae28ec19a82db151d03fe0f989cd0bfa055406b8a3b126e121c07f8a190096302447588ed16562d244be811702d6046c13d818b036e086c3fa416d866a278c0e183a1070627340b680cf090e03fe2fe850702aa035c51d8a1918121a4402588ed1692046c08b80ff163a05a42ca866d036d05b64e684870bfa141c19a815501ae28ec49b8b4303e628646048691009623ac4768b2b169225f458e827d02da0aa20e1c1c70a76255c60c4155838612e40aa8a270652035c51d805b139a0cc402989e280b7071c29d807318320e8402d895682ab070c06b8a3b02aa0cc40dec0af13c505564e681c3015e141c4518a190972071c0e182db06c2282449b80b90dfa28fc47288e316022c2457d80590c422efc29e880f0f1a18bc0aa8245047207e4469838b0e7a15dc0de862b0b8a2aa436e874c82ab035c2e58195146e171431f8697086a23e40aa41a98d9a06a21b0c4b903860d8406b8a3b13c60cc432e89cc86ef0e0c1bb44b981ae28ec25c89e30662273451a81c306521d741c183a10ebe0ddc513872701e210cc4728a611612055c5eb873c86ef16241bb475f93c6035c37b8a3a8ebb070c06b8a3b0972278c16d8331139a28d4194873b061e36740678a27107e2c6c37e44b9815e070e19480d7147627dc196832f13c6273425c89f70eba070c51b475d946a035c51d8a190d161ca447288e300122bec504875d147e26245b688e718f206542ea475d85c60eec3bc8b3d18da34ba39ac3bb11ed12e606b8a3b065e273419689e301ae28ec47b82cd0f1a0eec5528a09196a002425c46fd81ae28ec37e89e28e4f035c51d86fd8e521bde3488a188cdf0bb410482cd0f1a047c279884484ff0a243fa41fb87a20b8c376875d1196069c33741d181ae28ec49b827f042a20041f981fb03a218ec67946ef81ae1cb451d46c391c228f2207c72d11c62a64175840e8d670df4340826a8d3f23b4455863506de0f0201ecb450c6a00f234ec68b181505be47288910afa33e40b74671919e343a149c8a911f6242462286050e7a0a4c24a834085170a2c5bf466f916e2d2c19346678d2e1c2a0dec1bd0b02164c49b8440837b24cc0de8a268cbb071c19c839507761e341fc465191ee151a31bc2cb09e518d647688ab11c62bec44a462f866a138c2708aa515411616166877c89931e34127441d832a0f020dec5850881064e264841c83030604317415f837a0414097413b8b922bec4268751032a239c2ab8193078102ae055815f0275183e474837c8c1b036c0054609871a0b022fcc20b12e117be0a6837a896312c412286f6866f017c43c4033866e00ca2f3c1df044d0f5604683d515f1105e32184170cb1178e0ba898c8bb7035406e8414889b127436043cb879611322eac197078116f648a88e28b6b1f6412545a981ae1ca451d459d9b62138427186c3002d164621b8bb283d7191431f81ea848723a4121458f848a11022c1c255088115fe048808d0be9159e587824a8aa318fc574416d82da2bfa2a1c891111114a61d48bd28a3b307c043450193021402053c2e5014d12d61c082af15f111b625a846c8a2f055c29241eb8c8608ac0f5450985b6367227bc091011a2f1a26bc8df0a4912d64358252868f0d1c38744ad896a12b423044bf948e152c3c38d7b15b21b9c21b8738895f244c65c403984ba00e2247c71f1a36055a231c64111b6197a22fc2df15711176321864501c50f3e1718017079e2be222dc1ef0ea1110636386c503f110ee52289110b8e011451d41898402062201ec8a90079109e51b8bab1431107e14487ee882b09540fc440f848a07e2206cd0507ed001e003840e87e7001c6ab40398072001c2ea400b8072001c00543db8072001c59f415d800e05721ecc039000e19c21e4c039000e17e21e0c039000e1e9a1dbc0070b510eb601c800711e5009601c800700490e4e01c80070bc50e1e00387bc86cf001c25743658072240a007c039001d0d7e01c87ea86b3001c1c94307800e00e4183407f800e00e403f43518072001c66f434d8072001c48d4341800e33da19dc039000e2342199c03919290c7600380390f5d0c5e00383ac862300e467f43038072001c3d142ff8072001c4d842c1800e00e467542a9800e2272153c03913410a4e01c8426851300e43cd427580721e4a12ec0390f2d095601c879084a700e40038a68849700e400387c2848b001c01c87be847300e4003835e845b) (q (ReplayFast.packedGroup 6 0x28e40f6c6a511e1072604581ec829f035c51d8057146a1a2c39488e315f623ac54f88e5118a18cc51f800311fe1b3c4b48995158e172c40582290606159c0ea843d10d611aa045c05313ee022c504800911ca053a0dec2a10781067e32d870f059a082208dc6bd093a1c3a045c0d71476015c08d814f11c62bec50c8a3f146a239c1aa8155011626246578c79054a175208dc77900ae156c4068b7b0d5207ea07fc64d0d79020e02a86bc80a72ed451e82ed00ae020c51f898900a5020e2ad8bb5010606f406b8a3b00ae0bb451a8a3d02aa1cb44718afb00ba28fc4c48b6d02360ec463f80fe8107072451f8083159228f2041c1c9147e0254105805d146e0f1c16d833500ae067c4758a9f0ce61b340578c3f01062cb20e4c05705da28d42e681c9147a014e08d805301fd072602b8a350b9a16a44718afb00b225843a68a370d9a1a5c31f81db0cfe228c5c641bd81ae28ec51b868d037906d619a82db063d04d61d880d714760c9c599879905c6278c4fb882d1411022e0aa8057146a035c5898a3a8047022c1dd8022811706d45044023804630bc0454035806a196a045c64f0042015c51a80d7147628fc0da8a090ed2099c4dc88650d9a05d4045813500d607245b989f703fa278c1968cae836b06d40f6cb9d147906d60da8a3701ae28ec0aa81ed11ca1cac3458a1883db193c00489f7040217fa0f2c1750039008e01180570dc217ca011c64f12da193c35f81e703da098c0da8a370a5a008a0dac05d00ae035c51d8a3f03ca0ec40da8a3d02aa1cb449688e2836b07941d880d71476015c51f864f04fa1cb44718afb00b200842fb84e7036a14bc3a984370d9a2faa13ec0d71476015c010832905ca088c2fb83231382139c0da80fb0d122f120f2c64f00420b9463e822301f60c7c1948283147a09f4504876904ce0792141c0d71476015c2fb84e7036a325a13ec32901ae28ec39688e500120cd44fb427b834e0f5202ec05d13be282202ec0d71476015c13d8a3d02aa1cb4472805d13ee0b6c06b827b147a055439985c514760f1c3cc8ad501f603fc64d8a2684f70f1c3b78b2083ef1b9c16441e59afe1bca0e8c7c71a1d07261ce84330cbe0804185851683871c3430d870e83530b8c5a081798bc60e020b6c4f51125058e19f82e30fe1022e30b848280af015c50c40778f1a32ac29440578f1a015c06b8a3b011627dc03b86890d221a2c4f18a37059a07dc21c8715147a2aec0aa817880ef01dc3614097859a058a03bc07714721e3402b86cd01ae28ec04589f70bfa24dc0aa8097146e1b9c34b8951147e061c0df8b910e56171447288ed161200245a486c714120efc55d862b0e2a15dc16682cb0e7a278c62786c507060e4451381ff07f21fcc0db8b39067e273204bc15501ae28ec39580570d9a0ad203bc78d00ae1b3406b8a3b011627dc49b86a9129a1b8436f86410dca28f451f8a37037e0554345872b172223942e28b09001228241df8abb0c5615dc39e838307220e3c1f983fb1372121c38182cb0cde196a02bc08b13ee035c51d805711c228f404b84c913c605b451c864100ee28dc346819f11ca002450489b916d21af4474805506f60ba4532865e82db13244f188e1147a035c51d8077146e1a340cf8077146e015c04b84c913c6238451e878d011627dc06b8a3b11ca23ac4718009153e2bec5048143147e1d9454688510c3a047a0a1c68d09de18cc49e8ac71916066c1e0407780ae025c26489e311c228f43c6808b13ee035c51d869712a21c2c38684e305962864036869100ee28240a1860f1a1d025e4708a3d011627dc04b84e31a0a282400488e502da067e0aa80d70e5628ea0b6c08b13ee238451e809709c63414504800911ca286402b80d714761a444f188f714f6273204bc38311c228f40aa878d00ae035c51d870b0e221a2416683ef058e278c5468a3f0e562c7447588e30aee2a7c57d80590c56171406b8a3b0ea21a2449b8697143228dc2138c790d262054221871709ea065c0f2867480ab099412f8097002e11cc23e8054829f0554377405781ae28ec04589f7029e0cb44f18aa5059a015a0a7c08b13ee035c51d816d147a053c27083cd02f301bc504414f829e36c20b6c16d078e28fc06b8a3b0d921e141d883a907be16c431585c5169905b6552878509be35220a7c14f0556022c4fb80d714760b34270870913c6005c50c84c1077e1a4451e80771411053e1ee82ab07ce0ec404589f7029e17143758a3f077628240b68a3d001217020b6c6d30e8d053e16689e307ca0f8c1f380d71476022c4fb862d0c560c5451e8ce511ca00241dd8a0881171e3404581c9147d022e045815501ae28ec317816d0e5605e4166814f1b6105e606b8a3b011605540b6872b11c6016457d88eb16b22cac2fe89e301fe020c51389cd02f228dc4518af70c42286402584430317009436d82830e9d05e60458083139a278c06b8a3b02da0cd416d86970c7e30ac0f98a190bf234e20b6c0d7147602bc37b89e282d70b341a483f6829f0d240d4408b811628f208dc0d7147605543968b450e7624dc51a866b0525020e07f88a301ae28ec0aa80ff144e1cb44728b010236020c08d80d71476055407f872d11c62bec19a873b0aee19ac0e380b9147e1e343178435029e0fe208dc0d71476055407f8a270e5a23945808a19177e) (ReplayFast.packedGroup 6 0x7a619481a18ef215fc1e383f50bea232c0d0832506420ff40f482cd1642089a1fac3c70ef21bb43b0416f89e21b140b743ed8dda30fa155c2ed065e0aac00489d687cf0b44485410d8b9a0432041c769010500ce321803287bb152c2fd43db8a9616fa00ec54b0039007e2a5801e87b3152c2dc43d78a9614120acc54b02b1008e2b9802287ab15bc011415382a6008a1e8c5a100450f3e2d28022875715940114145828a008a0a5c14b004505460a88022873f11d4011439d8b4e008a1bbc5e900450dc62f2802286d7167c01143638b36008a1b0c59900450d7623f802286b311c401143498902008a1a2c479004502260448022867313ec01143238d1e0f6218bc0210aa10c561c5860885170f1c14540c98d4a0322181c33117050bee01485da85cf03ac421400180020f6a016cb191071003e016800e85bf0f0c5ca403385be00ca0b1caa502c5016e1a5805a85cb14545b242bf85c62d0215ec33505f50ad627e86ca855f13940f042ab897a01ea04dc09b03c90aa62b68022852b15c4011428988721992143c57500450a0e34580a50886238c02c858b102e1b6436d85b481af035c28d427d81ae194213dc0d70875001e06b800684cf035c208426381ae0daa130c0d70e6d097606b86a28453035c21a421981ae102a018c0d70061085606b854083cb035c4f541e181ae29120e5c0d7128d06a606b8a52834f035c52c41a381ae28820c9c0d70a9105e606b854682eb035c661414f81ae28ba090c0d713fd032e06b89d4816f035c52640b3832a0d9a047ca9309e202cc6ae871d111e155a045c1930cfd021614487da80e31cac022c00911c900d61e882e3010a0c9c01a8c8f068a2a6c157816d008a089c31f87250cbe10640654045810a18a201ac2e307a20214193803503ce0abc1b88af8806b0214314807105c60f44193803501160adc2bf8a94806b0b8c1e88381064e011432281df03ca069c01a408b844e1b9c39c8697152a133c45b8cce810b0f441718045010a05e41bc4085808a0b8c1e8808501160acc54a857f010a011417183d101160acc581408b95f209ac033898c810b0f44171804501160984042408b9afe0792042c24d010a1bac30a4085811e048454a82e3008a0f4404580850652072c07d80b70e5a23944718b09118a016436680fb008a008c54989311486053c2a686b90c661b9c520414f8e7a0e0c54d86ed0346005a05bc0d7008a008c4a38a53130a10ec52284f11526222440888910aae155436386b11126311405b805c82430b8c02283d1011602140d58212811f0f441718045011e04840f281e7064e084c042412187a20b8c0908327096a0b8c1e88121064e0c840ba8c23029e0abc0d4414f85c60f44090832102ea308c0a781a987da0de20a7c08f05c60f44090804504d6019c0f0801f01962b32090c3d105c601140a780d701f605d454a85c5011e29641e882e3008a02440d482af04ae021419482150c3e03144c68177183e326c09082e7146108561718175184601141e8809103520abc6384175811e0f441718215043205d44948af882eb01144c6806702ea31d41a2421987a20b8c19386ed1379085604783d105c601140f281e7042a0c9a0f2c37903ca0e0210ac2e3008a0f440458085011e084e19f8108811f0f441718045011e023410981ab03462a5414383cf06f6022c638421387a20b8c1938213152a22dc0d38b4a8427035c17183d106420ca4193820b14b2295436682130eea086463e89ed149e1a346b986728427023c171802104f61de414341fd85d217ba0fdc0d70e522962041c0830d7d07861938629044d075611c88d2839b110c2788aaa83930114011419f8c7e125a0b6c1e10de1055625086c0829f2be44c6806702ea0f5a045c1e7191e0e046bf8399003901ee06b8a1080bb11a4233841480af0c5c16a816c801b084c0ea800d08d5014e19c82db075613fc38040338c8a18fc22e822b067200ca023c2d504b9008e0458a3700ba008c3998a3e8047011c51e80d700ae28ec0aa872d11c62bec3a4802313120652011c057146a035c0238a3d147605540458a370e5a2394584805313ee008c651893714721b14363805f10f20854412820515ce07fc0048a0911da22ac471805915f623ac59582bf029e01ec2e9818d0ea2182c0cb8b8909b6278c3488ca90399053e09a85d104a5008e02b8047029e19ac011805313ee28f406b8a3b02aa022c51b872d11ca002450486df0c8e301435e8697093a067a0a7c08b146e014c4fb8047147a035c51d81550e5a23940048a090dbe2c24323873d0706015635e86bf04ce015429b413591ca238c5848afb03b21d3202ec0570116017451b404780ae022c51b804700bb01742f94047829e022c51b80d71476014c4fb8057146a011c51f81c9065a278c0fd8909168a1ca43448135112e087456a8b3314de03ec2c8413581ae28ec0fd8909168a1ca43448811011628dc10e83b1026a2b5407d8c9314dd07ee04588ad146d07260e48b9d144d072606b8a3b011628dc39688e315f6011c51f814f0d0a10dc3a686cd0e71053e0458a3700ae17144c480478ede33145b580468117022c51e8cbd0392022c51e814f0ede2a9c50c81fb14721d041d48ab5094e118a0fdc0d714761a2c02989f714120b4431988a3105d053e50c805300ae282400181c9029e))))) (q (q (q (ReplayFast.packedGroup 6 0x6a4006814f00ea0014090863f0d2e1964211805304f613a45f9811910f5014e0f085770b1204a40d340419a1e080402940058352006c006800500f6053c0f081cb04f613a4020811910f622940478bf301b207bc30284490e9a065425884510d562aaa08ccafb109e1aac3a64005800a01d4081c63f0d36040c10e84d082071a6c31f86591b7a1dc206cc1e1039609ec22d40b38d4a2de2058c6a50e2a2adc38682b905660df41bc814b0e422e5c06440ad8472001c4378904811f15dc2c4817680eb06a400d800d029e02dc3198d2912120362006c1e103522e740d3800d00f601d406b81a3016e18cc4b08aeb120e1a3c00481e5015e048203ac6971aaa01d41668c770ee101d6687807b0e9201d4100800280eb1a5c6aa848b00f61d24001808700e90036006805d89161a5c6aa8d051a1e1a5c31f83bb09ee0c5c0b6837d029a051c21c8bc700da1ce42618346801b2e740d3801b03c206a405b80d700ba0ce413d800d117602c416e81b2801b258448388c5161224242a28811039604846518ce308820e1c4018ba106ca226c04781e5001a1a542218679107a14d2006c63312d21d6c108800c811f2584484854500c718cc0c281a280bb02dc0f08403120e13c446c405381121db2020c4950936126420d8b8a80371c6c38c81e10352072c031810b00ba053c00d807b05b20b440908041034e1b1c362858900a609ec0f18889114e241c49880fb14ce02b45ba4053834e053c0e48b7503c216241688121067e0b64085871b0e32220c0818889114e202c1b7871b04f602cc298404180f60b44090833f05ae0b640a7810b03c2072c1d288290232014c06782010082100413a87d704f6023c044839f073a0d42047c71b0af22fc443d8059109a34ac2ab81910201006e02e814f00c607840d4808f03922dd465e81a70b120eec19f82cf0206258405b869706420c5c00d41038e361c64484890710fe2c24441850f0e7a0bd4090408f997a078402e814f0af2018c13d810b0e361c640e581a7006a2dd40058889114e241c0478d2b015b06541b7880f06cd0176031871b03c206a40e580ad0206069445d812105a60b5413d82070e8a069c01a86c70afa0172103c063015a069413d810303c20e0c1cd8d05034e00d42be8b750916035c13141a5859e01ec168833f0242154c07883a114c210cc28b4103815a018c1678339020601ec168833f0242154c07884d6820707245ba8339015a018c0f088bb02420b4c16a85cd07760894484890710222c2408181779096069a081c1e10352072c651844103461a4c12a40ad80c60b3c05683d1050a01ec46e82d1024102b603180ad00f60b4419f812105ca00cc2478c34815b15dc031871b0352072c45d812105a60b5413d80ad1142069c01a86c700bb0e440d1844100ba09542aa85430d2502b65ce8177026615dc0f0803507b62dd424580ac81630f441e7806d040e158412d81a514be021a056c0d7020502062e4829280c71c6c38c81a90816069c0318335015a15dc05883d9029e02040e4876d16ea02dc441890701b309ec64540b1866a0b942478c35091e0cd44578193016102b619a81a7059e08cc06c871f010226040ab8d1d095d020638f82ed034e032c0f081cb029e09ec05680110d2e2dd40408293114e085a056c14f0e3e1d640f280cb039602b405b40d9859e08cc3b680b7015e07940d9814f0196072c13d80ad83461c6c38c868f07a606e4221820d01b202b4208853883670cd40d94233866a07842be8589029e0ce40d9c981095e10cc0c9851e80c7102c0d38719059e07840d4812105a201ec01a83bb16ea08cc0d9857d0b12053c19c80630ad2008c1c083d50916119412685c5016e035c12c8c8a836708cc205812105a201ec01a8b75034e032c38d81e1035210540d98baf029e0ce403185370ad20f541c1848b0b8a035c5e8406386722084292843100c6054a0d9c1e1039621ec580887f15f6229c47d81b303b209ec3a6423388160484168807b006a2dd41dd81a701961c6c16781e10352072c2bb841d029e1a9c43d8881160221fc57d8b2b114e23ec1b781b30e7a16dc0ec838305de0bcc220874f0a6e0de41228177190a0a4415082970b8609bc0b684a703ca19843448232883b15dc09082d100f6032c16781e1082a0a161dd83d1079e34142b4806d06f20a1412d8a5f02a510565ba82d505a60b440d386c70e36072c2e4839100ba155444888a7120e06cc1b7841d0ea1104621285828723069c38d8b15072223d4131884d0d59102e65e807b05a22ed409041038e361724081874c87eb1e0c3a0873f073a0ea21a8c2a9162e008a112c2e303c206a44b080b71866192c324815315f215fc1ea41e39122078c234855483c72244449848d05ae0d42026c777151900461e38099009a1dbc31f876d00221d8c3b086590cf63532026c099009a0f1c28187630ec21bec4658a66809b0f1c31f8099036a088c11282db03921db40ab840b0dd61d5c1fa83d914ce031c4658cbf03c62a24262804d1509102e0da82230eda1d9c37d867b137a196420c804314cd0fd661f8ab114cd07a65a38738834318cc3688af081332c6409080990e5a07a446b409983922c6442389fd034228044fc8927013205ba0d0c8ed1156238c02c88e516022c644fc81c9173a30c44fa81a10af22fc419f854f1389) (ReplayFast.packedGroup 6 0x1ec051800906c60dac257812080a71e342d183f701960cd402941498f1a30fc2cb8b75014605061b1836b00d9047e3c684e309c2188c552826f07f6079416587050d1e01b461f836b01462dd205ec0b7088613a40d486330aee1e3438a870b059a0b1c36681e50d1e061432988b9117e0b3c580887117e614cc21180fb0cc2179c08f83ed16ea02f4051836a823f2a941934111809e0524036410f809e0b1455b40f781b60cac1f340d18a0e013400280d109c208a4002804d0a0e034427080f707da2dd40c18109016e035c08780bd8f1a32d416682cb03ca02f4036410f89d21a2435281e50346061408888b906c634141d0807b10a60482084c00509c21e34374866681ef06a43188633045203dc05b40d18a0e013400281a9154a027c3188633016e034407bc1830d2e343c47c80f681a31a5c3c6822912a206fc133889f18da1c140f480ea813f0344274809e81a30134002878d0352053c58c8b7501a2042431783a10b5602bc2458433034618ac0f280b7091e06fc3478525014636ac1ea4109829e034403d800516322dd45528121021216b4627823b01890426090814f01a201ec0028b1916ea2a940848529018a1a5c3d98d0f062e36f41468771041104263a18d7c81a30134002878d1a0a0e5c2d58b110039031606b80b7000a06a40d38009034622e42218acf030a19e434481e504160cf416688f7009e092204fc0051632141c026800516ea027c09083a50c5e0e840d380d904522dd43c681a906c6129c2eb87b3003e2e6c38582c70dfd027e5ba8383009a00140d4809f00f634141cd81a7012e03640f280c50196007406d832b0aee0d8c2538bb10bae221400f883106090316271878d02c6071c05b862b017b068c347811106c5027e1768383154a0134002878d06aa0b443f2887b104e02f404f80cb038e0cfc44f878b0596005c1d781050df206ba04fc09f07721a940f240bd8a0e0e0c3c683a909c616c43158625038e09f406583b903c9029e55283fa809b001447080051632069c02686890d2e02dc35281e5014e2dd406c81a3000a0f0c16385a30196012c0468091035218cc2e2878d07ba061458581f106e622e40a784d501f60d840c8801d064a01ec19a80090241029e0d481a3000a1bac5ba80a7002e028c1b840a781460dda026c0050f1a06a405380b703a62a9405e86cd0d9e070c5ba82c7009902f6002878d03a62a940d481a7014e02dc31980bd002e0b1c2d187150c5e184430e81a302420074161807b03ca002445c8184817b06a405b878d0bda0ddc1568b75049e07940d1868f0145029e3c6863f12a2142c0df81ab0f3231f405381130cb5029e10e8b32803f1a2434b80c5016d00563c68747034e01ec0d481cb002a0ec41e38aa516ea13842dd862b095e01b40d883e50242165c65a80090dd21a2435287e11172241c05b8673132a07940d187550fbe083c195804b170a02f406883ac802b01ec3c681a9002a007c14a8063002e12140df83fb0c561c2420b40638f1a138426685bb09f1007e3c68747034e007c00b84e10b7612bc03681210596165c00483f70dd222e419e80b700c6079200fc78d0bfa06fc1fd826f07f218ac0d781e5066a1c1418c812103460b240048323016d005603d878d002a029c0df801f07f618ac5ba87050099029e00b815909c216ea00fc78d0e8e069c0df83fb07f218ac1658329066a1c240368121034608c4004814f1112355469b814102c22fa405b40158f1a00540df814502e100563c6801709c216ec0368b61021e0b2c2cb83f70dd20cf400a401d800a1e3417183bb003a029c08f853706f2052c00f806d0596095c12d859d002e022426984cd0551007e1dd82e3014e0de429b878d00d6138c07a801e814f212c01a83bb05c6341405383810ed6138c3c68321064e0fa41f58191021218aa04bc78d012d007642581a7006a2dd406c8005003a212c01a82e30f1a056c43186a5059a0b7c55b4191858e0adc388415b9a0a138c425803516ea1e340d484f10bae056c1638afd173602dc34480c58c6603120adcd0509c6212c01a8b750f1a06a40c8862b037e0fbc0ad41919a0a0eec171878d02120fa459e83a7035605de34b89508213138c5cd871115161a5c37f40a79a0a138c1cb83bb05c61e3407a826b03ce029c19383eb021206ac31540f5858e0acc388401d800a212c01a8b7507760b8c06581a90a6e0de400e82cb058e007e1358c8f01e900761dd878d07f607140df801d003d031661681a2803f0eec3c683f7067a07941fd81bf038a056c00f8db109c601b412b82bb04161c3426a8697016e068c3198488803f024417189bd05660c9c1be801f0189056e3c6859d002e1ba465a80b70d12028c0d1414d8f1a0ddc0df8266825313841b8862a823f05441bb837b0e460f5200dc6390035046608f801681b300143c681a903961b3406b869712a21c3438581870596138c1a6806d02b61102047c6a50f1a0b340df8b9b09e5014e5d88120803718ec17d400d8f1a161435282cd049e013c55b82b7048d00160d4800d016e18cc0028b750392006c02980b680eb094410681dc80a709ec0e681a280231de439086430c8a0a2c3c782270021003631f800516ea003434b8d0f03ee1b9c39c805309861e52029c3470e1e08f4467401180860c9a006c00516ea0bb400840058036)) (q (ReplayFast.packedGroup 6 0x3a417386e50235066e5638c8b033625a2150c3bb038e01cc19f8bb685370d84011402f8f1a313c1658397005d08ce2ee8750823f0ce411940938126047a14bc093055500d604980348523024c25f428f81260dfa146c0930d5d0a2e0498d068513024c35a42858126364a13fc0931b5109f60498db883f7024c0fd42758126252a137c09314a9069e04981a684d7024c50042638126275a12fc0931461096e0498a4e84b3024c523425181262972126c0931445091e04983ae8463024c4f6415b8126284a062c78d0461008e19c80eb02b60314011415b82b603ac682855f06f6097c174806d06920f3c01142458afa04ea11ec5c5050d08ee02c8afb101e0a3a119c0eb0ad2056e1e8815a846336c42ce84e30d6d08963c686e50e161c342708210843b009410989c4842f020c239856883fb07f400b420791c613c42eb8bad0675051602c8afb09e2081c0a28944814f0ddc05341c1838a0702103cafb040e0d3463242138f1a0cfc0e3853b0f1604a40af801684230b1c00b420780b22bec278894518ca203c21f82a5030108062c482f105de2d7c62441f78bc236240cb8c7880af0a8c02b40018e52239458084e9177e238c02c84b3088623ac54f8b5512420cbc59880fd084a095400081f905fa0a8a02bc4e9105e0b54169872911ca015c1b388c283b7076c39441f183ba1b920f3c72d11c6016457d880f081d076e00588e483830e640e041398f1a0b3419e81dd051104de0a8814d070a0502083c4e302f208a42bd81bf07de2a2c1ee409391c2024a017c02f07f502861e68017037e0fe2049cbb5012607c400240938f062c9c0f3809301322f8a049c1f703e21e0c59383f503ce01340498b1f03b604dc52b89ef020e294427887ac81271e0c04981f703e21e0c59383f503ce04e41e38aa717ca00441d484a701420f5c55141f783e21e0c59383f503ce27944fc87d514860cb427887ad012629020f8c78303ce1d0439f86f5075104e6026813714ae27bc0838a3314a213ac3d6413794e627741588a0d0d1a3222003c139026e001a0f3c6a503cd07a62e686850e5a10dc47189990cfd079e166878311320ea4252873e83ab07544fe41dd837e0f141fe41c1879a0fea076c34b038203b4098416982d20a9a068c64101a20d745c341d5865e274a00cc4eb0af200620e9c29b0135073627489f4822f012c1818117036e03f413f40ab960202ac548841e82cb07cc6018510801f2aa40b2800e838715e42e484eb11ca238c47686351602224457d833b115600dc2868555032a12ec202846c82031b7c1644085810a040201bc587006d02ae2758b011122143c055848c837b1afc35e88e91ba2345a049c6970c7e024c3d941b38bae2af20d8c37710d906960a8837707a9066e0cd81bc830b13a43a7880f0379060e1bb80168303075436e41719786287a023c2d3008d05ae4238004826704cc432415b868a008c075c0eb02a21b920acc63f1865052e16c827482930e7c0434073838e14ec0394145833614fa010c02105d20eec111831f04260c9a095c02101222694135411f834e04ac523410980da128c1878179030103fe1b1814107420b2c01783fe81ef020c53840eb81b21da40a940d9869203fa068c25f06360f341d5855e818b0d741e6409f86ba2e1c4aa809e81831af4602834500d902f63a680c10c09029e0a283d4813f0504044807786ba0dc4154405391c62bec2e4857d00790136176832d0135007e1e6837a803b175c55440158bce197a002c00500a6053c00a85ad034e007458c80d916e9007600e800500a6053c00a8c4f05960d840d484f116322dd42eb801f014e0a345e5809e803b0014029814f002a313c16581a306c201343c681a907da042465a8b75016e1a24051401580a6053c02680050f1a05cc065801d00ee06fc05e83c3154a0f7c1f284e11b621b3455684cd123203ac2f58014817b0014029814f0e8602f40d4800500ee06fc0bb80b70c66014c0a7804d0f1a05cc00e807b01a2005c58c82c716ea0fdc06283350241034605e81a9000a01dc0df8177016e18cc029814f009a1e340b9801d00f602441f68b75018a048419a8b5d02d601242f382010a3a0c9205ec1a9000a01dc0df8177016e18cc029814f009a1e340d183ef017a1c546d88689013e0fb42668b7501460ce415440bd8352001403b81bf02ee02dc31984e1013d01de029814f009a00143c68173003a06a431580770c5e13840d38aa516322dd406c80bd013e18cc05b86970f66343c18b8dbd0ee2044a05ec78d0c56138455284e302e6032c1fd82c70e1222f400a4053809a00143c6850701a2014c05e862b09c22a941fc833f04cd02f606880050f1a014c283804d037e071c00e807b02ee02f455284e102f2189205ec507017a048406fc62f045102f60d480b70c66071c065878d0e8e069c283800907121f8405e862504fa079427480f6817b071c06581c503621e3427181a300da2ce416587c103c9014e00288e100a5029e3c68715196a188c05340538aee0344002878d034e014c084863f0d2e037c4a88aa516ea06fc1fd83f905960ca419f83350282032c09080db0bae2ec411887e710f601ec21b884d17d2123409986b280a7069c068804d000a068c0d480b70c6615dc08f80bd0d121a940f281490d9a1c0c0c288b91602014c1e383bb16ea) (q (ReplayFast.packedGroup 6 0xa6c03b80bd01b314ec0b982b50a420ddc3d080e4817b1cb447288eb11c600245958b5915f6283450289dd138e1a2c276844303ee012c0c540b1808e007a056c2cd012e1e3468280b0814f23944758009153e283450282b10d3a283a02ec6a5012e0d8419c8641044a029c0644047859a1a9404b8361067a00840e381c5022100863c68129154a0ff200fc021003e011c0618004804300844fc8259127602b402e8a2902ea077c47240ad804209644fc801f0e5a2394004813b14150176010801f0206000c061805d14150086010801f015a094434b825f0c7e07a2056c021003e040c00180c300ba056a010c01f0cc604d4010872d11ca009c5808a33129e02f45014021803e011c06c80c3026a1cb44728b09004228cc1448a0314ae1e041a9873d0d8a0bd4140801b1125008639680ad0e5a238c02c8afb11ca2c2434b863f05c60eec0b6873d070614dc1bc81510d0210e401080170e72112c0a9416d8b121a1c4998caf0b9a2db436681d90e72065c649413b8d2e056418b8088826b011c00f80c300ba0362013c57d11da22ac5a488e315f62d142e480530e9a065431a836f004e060409a829281b3007c02380c300061cb447688ab11c6016457d88eb1656239458486971b8627745f1892b140a328c3488a0f0d8a1b1c0ff88231bb6067c09a8d89032a082c0c6819704f232a430540c382fa23a468740ad821a27d2023c103003f030c0238003015a04845ba814f000a07840d3858900f6072c06c8909120e243443f8b0916ae22ac39e8383071e007a06cc07b03c2069c2c480b701ab239c0fe84eb0b9204ec3a88195114a21d41e040ad808e030c0568a5114660944524894f0512280c4f78dc30e5a1a3449088e511d623b458e8b0116562a7c455828107062d8c00f8a570d8a2364277844103fe0c4417f8823119102b60238003018602b406a8a4113f2096449d8a0b13ca1a3439588e511d6238c54f8afb055a07f42c084eb1752002a06ac0c3008e000c056872d11d6238c54f8afb01aa09fc12d823111ce1a340cd81c30e5903560618047000602b4086872c815b097c5148a2b140e2784346872b11d6238c54f8afb028628b44718afb02da07f2023c0c3008e2dd40a78121015a001400780b6817b104c005400f8c820b340f081a70b12072c352827b09d202f4484890d03de21fc40888ab05a60b544928037001d02f61aa80d9017a091445240ad83c2069c2c480b702421a9403d821905a20e2400484d911f623f414f890703e6231c06a880b11ce219c0d480d70c66100c5638d2d076602b2023c0c3008e294451982511492253c1448a030f621cb450a88e511da2c045848b5711561cf4140838316c6007c52b878111b1007e35483f3092a1264302850d0b8a139c275801e830b097c0048a06808f030c0d08355046a1cb447288eb11c62c045848a9f15f6016459d8193148227e412c8a770b6e0bac31081df03fa10b452186c711b206141028445008d07f632080d883bf2c042c08bb1001503661dd80d88327030c0d082350e5a238c57d81c3021a064a0e1c3bb11c62bec35486410386036606080eb0d9a15a4432874d068a022411e40c181d6219435f86bd01820364132835d073207f200fc0eb050e0d241ae82e9003d068606181a10e5a06b40ef89f5021a09aa0efc72d11c6016457d82d100de096c142825f01a61d343348cf2835b281c086815a834327e412c806f1415030e061812101d2000c03d80b703c22dd413d8005028f0794320811f1212068c408854515b61a3c2c680230d9a0f3c060411f8c821d340d6875081d32dd407482a5000903a616686a5016e07840d3807b0012241c4b08be103521b340a340c381d21cb447288eb16122a7c0ef8a5104a229244a78a0313de370c651868d023e295c2778a25088606842b1820b0b1e110c2e780c318f2276407d8122823f238c02c8a2515b6047a0efc72d11c62bec0748003055608dc12c81df032508de07480030e5a0aac471805915f623ac54f82371482286c1568161023d08de39682ab11c62bec0ef826d046e2ffc65742378e5a238c4758a9f056e23945848ca311da22ac471805915f623ac595893f1b22287452589e7032a217436381350d2207e40ff823b031a065c1b288230c1614d40fa8457046d0ade57d82b30d1a050c4a18a1f088607dc2e6831d05050ace4b089e883bf077c08f42ad9482290c0a189e48557238c57d8ddb141a27743a88195102a1a3450281f70781066e0cd826e84131cac47588e3153e2bec0a1416d91c62bec0b641df8b921904402874d035b2b2c1d886cd180a020c1048a5f16e60ba41cc837a8327096c1428c8b04dd05b640285c90afa065434f40e98d4a0b340748a0313f232bc3668bff028f190408d40e9859a1a94074825104b60a1439688eb11c62d6457d8c8b0e9a09bc3668c430e1e108c26a824d051e1a2c22c40e981d2033415283bb067a0b34352804f0326092416281ad03be05b40ab82ab0caa10cc2188d050192051c1be42ab8d4a148c48e82f917ea1962066c2e307761a945bc8d5502ae08ac0728bf5019a19640a3843301910a96352864118862de46aa84330192051c2b440e980de03a4151ca0d0d162812074c2cd0d4a1cac47288eb11c6002454f8afb141a282c50a88e70336283c3208c4316f2355421981570192) (ReplayFast.packedGroup 6 0x6c02e80210036007c03780010e5a23944718059005e00a40b0892f03be285a017c06f011e1cb44728b09162a23b45a488e300b22bec4758a9f06aa02c448f8071077e023c0df878d0c82047c01780831771000600d806f0042007c031872d11ca0004014c93f03be28aa000c06f005202b40004063803601bc010801f001a02c41aa872d11ca23ac47188ed16122a7c57d805916922c5448f806300e301c450e8a4b028a1102038c0d10286175c0b840638c821b9408f809f180a1af42e28c4f08e6018a006c78d012e0a941668d05001a16bc0e283bd00e1003604b806d04060032038c2cd0d4a025c3c6801700e2138438985ba81631e34150408389c62aec0418568815b1904372809f042e1af204fc6e5002e0f3416380c4805308d42c084eb0e5a0d4c47280290c19022e58e838b071a0fca03ec33f01c101c635280c90c822ada010c02100f6006c09081a3034e002444480b702c22dd202fc06f04a101764fd805f13e5008e3958b1d11d6238c1c68a9f15f6172c0ae40218036008450189fb004627ca010c02100ba01be12d824d00bf1a2c572816080bb01bc02bca0d140a008e0b08bf901490086528807104a1006e00f80230042006c011801f00ae001200dc023003e006c010c02100fa01741df82e3026d01763c68697087201740e2805e80fb1e3434b863f038e017403e83630c6e050203ec15106ee08a414a8abb011501763c686970872017402fc70b0e1a138c54b405d8f1a0dac1cc81290231008619c81588037006c05882508037008c00f801b13e21a5c31f805713fa00844e2813913b627cc02f819e804309ac493809f13ea073439686c705d623944718b0116122bec02c86210a7a203c20782c11a15006e00f80230bfa015c02e827502b609bc03e825f0516093400d8263015a036c1688c090d22239447188ed17522d54466805916921a6428c8af7022d006e02e805702b601f412f824d051609bc34b863f020608c45fb88e516022d544298d03003615dc0e3878d02520cfc3c581830041006e5f88bf30852006a010c33f038e1e3409480210c562a943f887050e46022c15440ad820608c203ec09f04c6093434b863f0272067c118805f841633b453a405d961a017402b85fd16022c244628009030a2cec2db8a0f1b421b14363872d00be086c0f388e311da216c3fa807d0dae2bec5a4895d0e9e0ec414e813913ba02b44e38b2f16720302056c1390f1a1a5c44f819f059619c202ecb0d0012017204fc3610f1a1a5c0b9837712a1017650283610d2e04e44ee819f12ae082c10989c70f4a29d202bc69702fa2a0c0e84023803e015c011800505c61904075809f06ea098400b838510ca050404481a48047015c011801f00ba28cc52885fd017a295c056863313de1a343c0872f11d6238c54f805909de2b0c5128aa907260664445405d80ae007c02e872d11d6238c54f8afb017727ec1aa80bd13fa02b40a189da80bb015c1aa8023003e17f405e80ad00ba24fc12d8a4b13ce28ac27482eb0e5a239447588e311da23bc5848b2b15f601645a485b70d8e203c0ff81f9081e1fcc3f481b7027e255c50e8691167218f44e881f501b203ec08a80bb04a90306559842b0c721ae202ec01f00ae02f405680230002093402e8af516a500064ab835501821cb447288eb11c62c0454f8afb00b22cec068868d0286287c2748443096618840eb80fb01b200044e940d987761e340e3833f02461e2c09383f9044e05fc07c40d1893e0c22060c9e1145a1a3410440bd8c8203ac04f83cd018221943728089034a0d8c068814080af015c1288b750163280c0378a1480af008c00f805700f602c400240778f1a1a94166807681631904090878d034e002448380b10e9e1b3412781bc81631e3401881e50d4a0b3419e807783ba089202bc023003e015c135825b04be0934145815b051e1a2c39788e511d6238c5808b5516b22a7c57d80590926349c02e8aa9087e17840ad82750b9601dc12982311a0607fa02bc5fd0e5a239447588e316022c2441d8b59153e2bec02c8057124e27d44fd89f1039a27cc29e85cb05d6110c223880f11161a2c11682530472079c0eb87ef10f20e2c03c84dd08b209dc212814b06d9015e39688e300b223ac54f88e516aa2c042fe80a70012061457186411b4222d45068a0511e210fc44585e10d16110c35280fb03ae02f419f8001038e038402b80cf0e32059418040778f1a1a941668c83044a1b340df874f0762067202ec25b049a09f434e826e808f1a3424f4023803e0d8419c878d0046017403d81a702422dd405b81a30012110c43088b9008e07943478995035201dc06c864103ca068c1b0833901962f6c21185250cbe208447481b107a9017600f802306c217f4058827504a209ac12d824d02b60a3c345872f11ca23ac4718b5516b22a7c4ca826f00ba08c44ab8d030426098c025831d166e2f6c23085df09220cdc26e4071944a2854345807080470d8401180ad023902c600f83610bfa02c44ab872d11d6238c5ac8afb023a044450189fb13e227cc4ed85cb09da110c34581f70439044639688e50012285408880a6823b255c3c6813506c20ce40d28017058e070410983bb05c61e3409d84e3086603d408e8524827734140368257057d04d61b0833906e20aa41ac806282231e341b083390bfa)))) (q (q (ReplayFast.packedGroup 6 0x176000878d066a01a40e2836b154204a4552404f800218bc19a82db067226041b084af086622cc25481490a4900ee0008335015e011c4ab821500ba063c027806300ca00ec03383a3189601241a480e68077000401d84ae80c700040768062809f013c3954063800212bc16d83450d7a31b4372405d808e1cac478804f809e0434038405780020cd4480803301da12bc32c842f0259013e5148773195d0136044856a808f000419a82db06722604257843307a20972022c047143a1a444f3403b80d619041a28c4a801b0024006402980120a8c39588e516022c240228a0705d600a401d8aae80530a8c3958045140e0bac0008a0711ca2c24580853d035a282c4718059005209cc0a088b50b8a037a022ca0d11c62bec27688eb153e2d64595804500ae00042fe82a3141a0ce41b08a050626110c0fb89c700022834057802513b9011600080af055500c6000877f009100a6000892b11c62bec4758a9f141a02bc1f9814313b900863728710801b15f4040400985da0002001c3b504650006000800d0011000600080050012040c061400180120004081804d013200040048103009a074c194800313e2058c09e8d310dd2088c115844b0e7100260108b19001100860008009108e0264010804d0009008600083290ef20f1c16685b307fa05ec00789750ec5003e166877911ae0f2c54585f480130004194800f0042048400480cb06560794166878d0051002601080010652003c42c8957008a02dc0d18b75000a053c274844300020ca442c81eb0f1a071c3c5809b02420024444890701a614cc00e85c501f602f4070807b192200c43a786cd0d7a0d7400b8aa5035d00260e581a70012077c05e807a808b1e340e3878b0a7601cc0af8131002e03bc27084c709f1008600780010652011450189fb009e074c166878d00ee025c35281d510aa008402e8ac707620ff41fb81c516fa091a02ec0010652074c03b81d51212151434e89f2809f042c0228a0304d627ec493800f0bfa000442c809b0d1a013c0e689f50e52076c22388e511d6238c5808b0910762d6454f8afb00b214f405d880f13e2172c129824100ba27cc2218bbf096601fc0ff836700f208bc1c582d90c320da202ec045153a27ea027c00110b2026c346878d021627cc01785c50bae0d840b94045801e0004197804d10b227444ec8001065e013442c878d059a0ca403b809703aa1b3c010829711721a744e4402187761032007c001008a069c0908b75016e078401080cb06560794074814f01b616245f887a910f601ec57d800f12c206a2010c04504f6078405b8b75024200040d180210136000c347804f0352035c204404f80f6069c0a3814f0b122aa43ce80d4804302dc0028443021607840d38021029e13a42c481b9001e29b422382f701ba01ec1da83b3054e303a022c001065201144938a0313f227ec138805d03a6271416686a5009e27cc12484430d1602940fb8c790416362447588e301fa2a7c57d80590cea0654183405d93f209c4501810b00ba27ca022c001065e01144e789d913a217344e4805d8d1600ba022c001009a0cbc022806f00ba09445288a49144a28cc3c08a5704021a2c319882e80bb01341978063046a01c402e828504b60934137828b135101c61578a411436290c21684430c6621a202ec2010b12017449f8a1d1b22292c19983b703de114c5f086ab12f1017603888e5120e017439440718b122c04584873d05ee2fc2037c001065201341978045042a01bc32086a5059a0eec08d86e5020a06ec1a1812f047e196a037c001065e01340f68045819a0084031825114a2289450a80450149018e031825b049a1a2c0254063814e1ca415782a30012222445389071016017450e8d9114962f840ca86d504961f6440b8455171605a4305405d8d16258450f4021819a1a9416686411886355432d80b3086608ac072820302ae03243e5826905ce1b94226802080970a1412d802f049900d60b08a1a805f07dc14140298d4a01dc08740218dca1c3a00fc57d145100060008847000a000404c8021108e00d400f815b05a22c640e484f104b6211c137863311262224148402194fe000200fc0011632000404c8847006a072439688e516aa00245718a0b141e006e2e3816e8003007c000800d8f1a00341e281bf02721a5c0cf82230226343a006c6970c7e10e45ec8739002e112c69b870a8003000405b8b750242072c0d3802106aa006c00f85d709e200340a785810346110c55481b90a72222444680db084a224454f80cb0aaa1cd423281e50d1e028c0eb81a9015619040c381ce801b006c00084f116ea175c05b8021003e17f40d184430162032c0b08889111a22445958b59153e00340c3808f077e0794347804b01462f6c01281a9084612b417186410cbe15740998242801b068c5ba80b7016205844468b590196110c00681e50d1e028c5ed81a908460b8c1dd8641013e197c05a82428003008400d801f0bfa1e340008a51140613c40148187011e27bc3468a2512ae110c39788eb11c62cac5ac8a9f00b22b4c44580fb004a276415080d8805313c41288a51144a1a2c39788e511d6238c5808b2b16b22a7c02c8ad311162eac07d85d9005228cc2c086bb14f2033c0e3873500f900a65288a25088617f4058800d13b227bc012c0250096083c14c86768003) (ReplayFast.packedGroup 6 0xc194804911ae01142bf85e700a20c3200dc001001e004c001832901e22984000815701e2299c04a80330046006c1158433004e1284210867d044e0244227400f8002004c01680131632003a011c00105b612bc03384a28027000416d801300060ca4017878d0c5e00c431f86970076008c03688f90e1608a4374804f087100be0098003020600bc01a80490002142424583a0805f00040098103000600c4024802f008213c42e4876d00720ec41e288050872242439c8811171900e6000869712021e6406384190f65002e005800d145100c600082db0026000c1948981091612ba009c0010006004c0188263066202bc11840318002004c12d800306520934345825105b600c43c6805b038e18bc015825f0f160a2c0b080a3111209bc5808025004612bc035803d188622cc01c826902aa1c0c0f8403d8002108c2178511019e0384530822a8073000445980768063004c12d824d0d16042c0258250802700f40128003006200d4022872911c6016400984f100860cc42eb82e0802701cc00940318002004c31782db007a00943c680030652042c02d81c709e21e2c02281eb004612bc0358487008629444a78a1513de28945198581008e129c47c88b30cbe09a4026870302aa295c319805300620c2c07086c70071014e43d8b010792213a01cc633088603ec11584b30a561a0c2008889041e083416c803903c50136000805b1466071c317878d03ba08846d8830b0d9a1b940708a5701f61a7460a84b2808f110c31585c5155214e444484231122351425440438e5223944718b0100b22dc40ed8a2b02c2285a01ec001004a004c00183290c5e01740158035008a1ca44718afb00e6005c2578db106c61b345918228802f0004015805d05b61e3416382cb007a05040368267029a0fbc00b8359017e0a52015c0010c5e1e340e3878b007a18ac1b1814107420b2c015403d86e2060a01ac9ef06622762009c00300260094022872911c6016401a8a2514a22b6c5244035808a1ca44718059007a00d4520403d968a014c00683311245004e00080030652009401e8a5113de0cc434689d90e52239402381eb0f020a345198957042a018c0098882807b000401280030652011c022872911c62bec021802f00ca013401e83310566279a026c04d0001010e0128047008a1ca410a895700060ca408581eb00c601c401ec5cd11c62bec01e874d0b121dca017c9e50662273a012c0af0001000e0128a7f00050096012825100ae0004012824d000617c411886910e5e238c02c835715d9009e00085250a42195c218845e804b00040018697120200bc0018697008629fc31f86630e5a23945808057003e009401340578082000a017c78d02ee06fc0008335005e221a020c0410001013e0d582bc805f000434b863f0cb20e845cb842f07e21ba401784388093040c4ab8697042a015a021c0010006122c1d08697007601b40798048804f28cc0138a28803f160400f403b800218fc583402f80860af2012c4eb1321006e000834b05b600cc280400380062c6400d825b0006093412c868b039216f4397401b80062c640128003108e0724017868d127e292c00d8a40805f00040578003108e07244f2892313d2006e00d872c804b000c58c80250006211c525893f0392290400d872a804b000c58c8025000600043bc80af108e0b6c19a83c7012a087c10583a70e5e30fc47586cd153e184a012c0031632000c000834b015e072404a88d70b8a15fc39782270bce23944718a6107c22c0402c80cf09e225046ec40038006017c00080030052009412d862f00ba0934257828b00750096000825b015e08c434681fb11c60164142828b17560932001c001009e000c0348a3309d6160452880af13de1a3450a894f005e17f45128c390d762d4c221842511ca23ac4718b2b16b22a7c02c81d715a6326425985d90152009404240698002000c52880af13de1a34027807314921cac2e384f1144a189c471404f8002000c05789ef142a2944014802f0c5e01743c08a25095e00ee5a9836311c62074114402f800228cc19a82db0d1a253c146872b163a239447588e307060e341c58b0100920c343fc80cf03e6144c1a98499080e1c5c0fc83f300ea0d7a014c04f008d000e014803b00de01cc000806f0f1a02bc16d83350c5e008c0228002804700040348067038a0e8c084400380021cac4718afb11ca2c04037862f066a0b6c3c684af0006129c11485c50e9a1b34385865716860c3406781071282042c515802f142d000e00084af0e5623945808b7111c62bec001805900de18bc05788b300f206cc03e85770046081a03ec8e315f6239444884f1045212a42e284650e9a15542c0877280f3121c35480770aee022a03bc0010c5e0cd411484a908ee132c55283dd011a010c383407380021e3416d83350c5e260425784330b56123c4598525095222bc043846f0cbe2a9418583f907ee06fc108406f800202bc39688e511c62d145808afb00b22514632874b00e60114037407389e211ec6ec86a1001901be000872d11c62bec63289450e9623b45a488e511220b6c19a8981095e121c219848f04ba15dc58e838306b614242ac891f096e0c5201dc001015e0114000872b11c62bec01d878d0c5e013c02e84af06c608a42e2837106ee1d3455280170d9a0b1c0c880f50575)) (q (ReplayFast.packedGroup 4 0x1d541d88022800f002c00185d70b0213ac36c86db0346007434784431112223429c8891153e109424681d7000d0036001800916ea02dc0398003001600c42eb84f1034607840068baa8013000c002800300522dd405b80150062002c001814f03c209ec2c4800910222aa40d1400d9022003200ac0150056007c3c6802d029a005c01040318006072a005c1a70007000c008800b002a2cd2017c64700220152000c109000100b607f8000804f03dc0004023836a0002004c0090525007e3178000803700241a04015866a0002009c2dd000100461ca8000801f0d2c000400b8002000c01f80010016000c45d825f0696018416e8395061e0624071842f019e0d3c3d98045001e1974049400b80020d2c001806105ba0e54187818901c610bc067834f1176042c3d98045001e197439488e5168a2c0400589411265003e0008003072a0b741a58061061e0624071842f0f6600040c4808906960b741ca830f00c201ac186809d01c610bc1cf8421024a04ac227400b83b6002c519400380262c64009800f0006006c1948001012a1de410f801100ca29fc1134011800202541e382db130212bc24584330022005200dc001001e004c0e4801b0462299c05c80fb04b224c443888ed049a1a440fd401b8002003c00980b90392006c00f809505b6) (q (ReplayFast.packedGroup 2 0x3144050862d001e05e2000c78d171e190400880130d7a3014013859d079a0f941f184e108e60002005c003001600c4008814f0b0213ac009835516ea07842e4801910f623d44528037155e181c0b3801a800f000c0048b750bae00940f2800d029e13ac03d80b7000e068c00e868f0886204459489090416) (ReplayFast.packedGroup 1 0xc0008697007600140be86df020200bc4874001800605ac0018005000e0044006801300122e3c005878d00021b9437181bf1576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457713 : (runProg 6 (evenMask 217) (s2457713,get4 s2457713 0) p2457713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h43 h44 h54 h58 h59 h61 h64 h91 h96 h100 h107 h114 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457713 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z880 114),Z4061,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1640,Z2439⟩,⟨⟨(R u71 Z301 71),Z3712,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u54 (R u6 Z1077 6) 54),Z1895,(R Z2642 u123 123)⟩,⟨⟨(R Z495 u27 27),Z3879,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1293 u58 58),(R u121 Z2107 121),(R u120 Z2890 120)⟩,⟨⟨(R u70 Z677 70),Z3970,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),Z2335,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,(R Z4110 u100 100),Z937,Z937⟩,Z1687,Z2474⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3756,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1127 7),(R u70 Z1940 70),Z2682⟩,⟨⟨Z563,Z3904,Z563,Z563⟩,(R (R u91 Z1371 91) u123 123),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z721 71),(R Z3992 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1518 96),Z2360,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z4141,Z984,Z984⟩,Z1752,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u65 Z402 65),Z3795,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u120 Z1193 120),(R u71 Z1988 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z607,Z3928,Z607,Z607⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2270 u100 100) u107 107),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u96 Z777 96),Z4014,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1564 96),Z2380,Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3653,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1041,(R Z1824 u44 44),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z443,Z3854,Z443,Z443⟩,(R u121 Z1252 121),(R u120 Z2045 120),(R u120 Z2834 120)⟩,⟨⟨(R u6 Z641 6),Z3946,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1440,Z2304,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4037,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1617 96),(R u43 Z2401 43),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z4081,Z892,Z892⟩,(R u1 Z1650 1),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z309 71),Z3718,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1095 70),(R u6 Z1909 6),Z2647⟩,⟨⟨(R Z522 u107 107),Z3883,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1307,Z2124,(R u120 Z2904 120)⟩,⟨⟨(R u7 Z688 7),Z3976,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2341,(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3564,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z4115,Z951,Z951⟩,Z1704,Z2484⟩,⟨⟨(R u1 Z370 1),Z3760,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R Z1952 u118 118),Z2700⟩,⟨⟨Z575,Z3908,Z575,Z575⟩,Z1375,(R u43 Z2181 43),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3998,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1523 96),Z2365,Z3337⟩⟩,⟨⟨⟨Z141,Z3611,Z141,Z141⟩,⟨Z1002,Z4146,Z1002,Z1002⟩,Z1769,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z411 65),Z3813,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1200 96),(R u71 Z1997 71),(R (R u54 (R Z2775 u50 50) 54) u56 56)⟩,⟨⟨Z613,Z3934,Z613,Z613⟩,(R u96 Z1412 96),(R (R Z2274 u100 100) u107 107),Z3211⟩,⟨⟨Z787,(R Z4020 u100 100),Z787,Z787⟩,(R u96 Z1569 96),Z2385,Z3390⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3661,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),Z1869,Z2606⟩,⟨⟨Z454,Z3861,Z454,Z454⟩,(R u121 Z1260 121),(R u57 (R u43 Z2067 43) 57),(R u120 Z2838 120)⟩,⟨⟨(R u6 Z648 6),Z3952,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),Z2317,Z3291⟩,⟨⟨(R u65 Z832 65),Z4043,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1624 96),Z2412,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z4087,Z911,Z911⟩,(R u1 Z1659 1),Z2463⟩,⟨⟨(R u71 Z313 71),Z3733,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,(R u6 Z1918 6),Z2667⟩,⟨⟨Z533,Z3895,Z533,Z533⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R u120 (R Z2909 u118 118) 120)⟩,⟨⟨(R u7 Z697 7),Z3980,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2346,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3570,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z4121,Z972,Z972⟩,(R u114 Z1727 114),Z2488⟩,⟨⟨(R u1 Z379 1),Z3769,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u7 Z1967 7),(R u54 Z2706 54)⟩,⟨⟨Z579,(R Z3916 u100 100),Z579,Z579⟩,Z1395,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z739,Z4004,Z739,Z739⟩,Z1534,Z2369,Z3353⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3629,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1022,Z4157,Z1022,Z1022⟩,Z1800,(R u114 Z2570 114)⟩,⟨⟨Z424,Z3824,Z424,Z424⟩,(R u57 Z1223 57),(R u71 Z2003 71),Z2818⟩,⟨⟨Z622,Z3938,Z622,Z622⟩,(R u96 Z1418 96),Z2283,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4026,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1573 91),Z2390,Z3415⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3680,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1056 u69 69),Z1880,(R Z2615 u59 59)⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,Z1272,(R u57 (R u43 Z2076 43) 57),Z2843⟩,⟨⟨(R u70 Z661 70),Z3958,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,(R Z2326 u125 125),(R u120 Z3295 120)⟩,⟨⟨Z840,Z4049,Z840,Z840⟩,(R u96 Z1628 96),Z2424,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z926 91),(R Z4104 u100 100),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1675 65),Z2467⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3742,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1120 7),(R u54 (R u6 Z1924 6) 54),(R u114 Z2675 114)⟩,⟨⟨(R Z552 u44 44),Z3900,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1356 91),Z2156,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z704 7),Z3984,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1510 96),Z2356,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z4135,Z976,Z976⟩,Z1747,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z386 1),Z3786,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),(R u7 Z1976 7),(R Z2726 u61 61)⟩,⟨⟨Z599,Z3922,Z599,Z599⟩,(R u91 Z1404 91),Z2261,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u96 Z768 96),Z4010,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1559 u27 27) u32 32),Z2376,Z3376⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3639,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1034,Z4165,Z1034,Z1034⟩,(R Z1820 u44 44),(R (R (R u114 Z2588 114) u118 118) u122 122)⟩,⟨⟨Z434,Z3835,Z434,Z434⟩,(R u57 Z1235 57),Z2022,Z2823⟩,⟨⟨(R Z630 u69 69),Z3942,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1430,(R Z2300 u61 61),Z3246⟩,⟨⟨(R u1 Z808 1),Z4031,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u91 Z1579 91),(R u43 Z2395 43),Z3425⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3696,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),Z1886,(R Z2620 u59 59)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,Z1286,(R u57 Z2083 57),Z2847⟩,⟨⟨(R u70 Z670 70),Z3964,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),Z2330,(R u120 (R u96 Z3299 96) 120)⟩,⟨⟨(R Z868 u50 50),Z4055,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u96 Z1636 96),(R Z2433 u107 107),Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z884 114),Z4062,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u1 Z1644 1),Z2450⟩,⟨⟨(R u71 Z302 71),Z3713,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1086 70),(R Z1900 u69 69),(R Z2644 u123 123)⟩,⟨⟨(R u91 Z503 91),Z3880,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1294 u58 58),(R u121 Z2109 121),(R u120 Z2892 120)⟩,⟨⟨(R u70 Z679 70),Z3973,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2337,(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z939 91),(R Z4111 u100 100),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1693,Z2476⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3757,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1129 7),(R u70 Z1944 70),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z566,Z3905,Z566,Z566⟩,(R (R u91 Z1372 91) u123 123),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z723 71),Z3993,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1519 96),Z2361,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4142,Z998,Z998⟩,(R u43 Z1754 43),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u65 Z403 65),Z3799,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u96 Z1194 96),(R u71 Z1991 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,(R u91 Z1409 91),(R (R Z2271 u100 100) u107 107),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z778,Z4015,Z778,Z778⟩,(R u96 (R u91 Z1565 91) 96),Z2381,Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3654,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1043,(R Z1825 u44 44),Z2594⟩,⟨⟨Z450,Z3858,Z450,Z450⟩,(R u121 (R u91 Z1255 91) 121),(R u120 Z2051 120),(R u120 Z2835 120)⟩,⟨⟨(R u6 Z642 6),Z3947,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1442,Z2306,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z826 65),Z4039,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1618 96),Z2406,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4082,Z898,Z898⟩,(R u1 Z1653 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3719,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1097 70),(R u6 Z1912 6),Z2655⟩,⟨⟨Z527,Z3884,Z527,Z527⟩,Z1312,Z2135,(R u120 (R Z2906 u118 118) 120)⟩,⟨⟨(R u7 Z691 7),Z3977,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2342,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3566,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z4117,Z953,Z953⟩,(R Z1716 u50 50),Z2485⟩,⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),Z1958,(R u54 Z2701 54)⟩,⟨⟨Z576,Z3911,Z576,Z576⟩,Z1389,(R u43 Z2185 43),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3999,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2366,Z3339⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z1003,Z4153,Z1003,Z1003⟩,Z1784,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z412 65),Z3816,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u120 (R u96 Z1204 96) 120),(R u71 Z1999 71),(R (R u54 (R Z2776 u50 50) 54) u56 56)⟩,⟨⟨Z616,Z3935,Z616,Z616⟩,(R u96 Z1413 96),Z2276,Z3231⟩,⟨⟨Z792,Z4021,Z792,Z792⟩,(R u96 Z1570 96),(R u43 Z2387 43),Z3410⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3663,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),(R Z1874 u5 5),Z2607⟩,⟨⟨Z457,Z3862,Z457,Z457⟩,(R u121 Z1261 121),(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨⟨(R u6 Z650 6),(R Z3955 u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2320,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z834 65),Z4045,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1625 96),Z2416,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z919 u27 27),Z4088,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1661,Z2464⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3735,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1113 7),(R u6 Z1920 6),(R (R Z2668 u50 50) u56 56)⟩,⟨⟨Z538,Z3896,Z538,Z538⟩,(R Z1320 u122 122),(R (R Z2143 u44 44) u58 58),(R u120 Z2910 120)⟩,⟨⟨(R u7 Z700 7),Z3981,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1502 u32 32),Z2348,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3582,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z973,Z4122,Z973,Z973⟩,(R u114 Z1736 114),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z382 1),Z3771,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),(R u7 Z1968 7),(R u54 Z2707 54)⟩,⟨⟨Z580,Z3917,Z580,Z580⟩,(R (R Z1400 u27 27) u32 32),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3098⟩,⟨⟨Z746,Z4005,Z746,Z746⟩,Z1549,Z2371,Z3372⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3632,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z4159,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1802,(R u114 Z2571 114)⟩,⟨⟨Z425,Z3825,Z425,Z425⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z2819⟩,⟨⟨Z625,Z3939,Z625,Z625⟩,(R u96 Z1419 96),Z2289,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4027,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1575,Z2392,Z3417⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3689,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1057,Z1881,(R Z2616 u59 59)⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,Z1274,(R u57 (R u43 Z2078 43) 57),Z2844⟩,⟨⟨(R u70 Z664 70),Z3961,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,(R Z2327 u125 125),Z3296⟩,⟨⟨Z845,(R Z4051 u100 100),Z845,Z845⟩,(R u96 Z1631 96),(R Z2429 u107 107),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z929 91),(R Z4105 u100 100),(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1676 65),Z2469⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3743,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1122 7),(R u54 (R u6 Z1925 6) 54),(R u114 Z2677 114)⟩,⟨⟨(R Z553 u44 44),Z3901,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1359 91),Z2158,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z706 7),Z3987,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1511 96),Z2357,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z4137,Z977,Z977⟩,(R u43 Z1748 43),(R u57 Z2506 57)⟩,⟨⟨Z391,Z3787,Z391,Z391⟩,Z1158,(R u7 Z1977 7),Z2745⟩,⟨⟨(R Z601 u5 5),Z3923,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1405 91),Z2262,Z3158⟩,⟨⟨(R u96 Z771 96),Z4011,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 (R u91 Z1561 91) 96),Z2377,Z3378⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3641,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1035,Z4166,Z1035,Z1035⟩,(R Z1821 u44 44),(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨Z437,Z3837,Z437,Z437⟩,(R u121 (R u91 Z1246 91) 121),(R Z2034 u56 56),Z2824⟩,⟨⟨Z633,Z3943,Z633,Z633⟩,Z1431,(R Z2301 u61 61),Z3247⟩,⟨⟨(R u1 Z811 1),Z4032,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1614 96),Z2396,Z3427⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3707,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),Z1889,Z2627⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,Z1290,(R u121 Z2096 121),Z2849⟩,⟨⟨(R u70 Z673 70),Z3967,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),Z2331,(R u96 Z3300 96)⟩,⟨⟨(R Z870 u50 50),Z4057,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u96 Z1637 96),(R Z2434 u107 107),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z886 114),(R Z4078 u100 100),(R u114 Z886 114),(R u114 Z886 114)⟩,(R u1 Z1647 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z303 71),Z3715,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),(R Z1901 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u91 Z506 91),Z3881,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1295 u58 58),(R Z2112 u107 107),(R u120 Z2895 120)⟩,⟨⟨Z682,Z3974,Z682,Z682⟩,Z1486,Z2339,(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z35,Z3550,Z35,Z35⟩,⟨(R u91 Z942 91),(R Z4112 u100 100),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1695,Z2482⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3758,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1946 70),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z569,Z3906,Z569,Z569⟩,(R (R u91 Z1373 91) u123 123),(R Z2168 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3994,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1520 96),Z2362,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3606,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4144,Z999,Z999⟩,(R u43 Z1760 43),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u65 Z405 65),Z3803,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1196 120),(R u71 Z1993 71),(R u54 Z2761 54)⟩,⟨⟨Z610,Z3930,Z610,Z610⟩,(R u91 Z1410 91),(R Z2272 u107 107),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u96 Z781 96),Z4016,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 (R u91 Z1566 91) 96),Z2382,Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3656,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,Z1852,Z2595⟩,⟨⟨Z451,Z3859,Z451,Z451⟩,(R u121 (R u91 Z1257 91) 121),(R Z2059 u100 100),(R u120 Z2836 120)⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1445,Z2311,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z828 65),Z4040,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1621 96),Z2410,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3509,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z4084,Z902,Z902⟩,(R u1 Z1655 1),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3721,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),(R u6 Z1914 6),Z2656⟩,⟨⟨Z528,Z3885,Z528,Z528⟩,(R Z1317 u122 122),(R (R Z2138 u44 44) u58 58),(R u120 (R Z2907 u118 118) 120)⟩,⟨⟨(R u7 Z694 7),Z3978,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2343,(R u120 (R u96 Z3310 96) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3568,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z958,Z4118,Z958,Z958⟩,(R Z1718 u50 50),Z2486⟩,⟨⟨(R u1 Z376 1),Z3763,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R u7 Z1962 7),(R u54 Z2703 54)⟩,⟨⟨Z577,Z3912,Z577,Z577⟩,Z1390,(R u43 Z2188 43),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4000,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2367,Z3341⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨Z1004,Z4155,Z1004,Z1004⟩,(R (R Z1794 u100 100) u107 107),(R u121 Z2531 121)⟩,⟨⟨Z417,Z3817,Z417,Z417⟩,(R u120 (R u96 Z1207 96) 120),(R u71 Z2000 71),Z2806⟩,⟨⟨Z618,Z3936,Z618,Z618⟩,(R u96 Z1414 96),Z2278,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1571 91),(R u43 Z2388 43),Z3412⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3666,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1054 u69 69),(R Z1875 u5 5),Z2610⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,Z1269,(R u57 Z2072 57),(R u120 Z2840 120)⟩,⟨⟨(R u6 Z651 6),(R Z3956 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),(R Z2323 u125 125),Z3293⟩,⟨⟨(R u65 Z835 65),Z4046,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1626 96),Z2418,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z922 u27 27),Z4089,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u65 Z1670 65),Z2465⟩,⟨⟨Z315,Z3737,Z315,Z315⟩,(R u7 Z1116 7),(R u54 (R u6 Z1921 6) 54),(R (R Z2673 u50 50) u56 56)⟩,⟨⟨(R Z550 u44 44),Z3897,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1321 u122 122),Z2148,(R u120 (R Z2911 u118 118) 120)⟩,⟨⟨(R u7 Z701 7),Z3982,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1508 96),Z2351,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3583,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z974,Z4132,Z974,Z974⟩,(R Z1741 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z383 1),Z3773,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u7 Z1971 7),(R u54 Z2710 54)⟩,⟨⟨Z590,Z3918,Z590,Z590⟩,(R u96 (R u91 Z1402 91) 96),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z760 u32 32),Z4006,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1550,Z2372,Z3373⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3633,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z4160,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1805,(R u114 Z2577 114)⟩,⟨⟨Z431,Z3830,Z431,Z431⟩,(R u57 Z1226 57),Z2011,Z2820⟩,⟨⟨(R Z627 u69 69),Z3940,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,(R Z2297 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4029,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,(R u43 Z2393 43),Z3422⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3690,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1063 6),Z1883,(R Z2618 u59 59)⟩,⟨⟨Z468,Z3873,Z468,Z468⟩,Z1275,(R u57 (R u43 Z2080 43) 57),Z2845⟩,⟨⟨(R u70 Z667 70),Z3962,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,(R Z2328 u125 125),(R u96 Z3297 96)⟩,⟨⟨Z847,Z4052,Z847,Z847⟩,(R u96 Z1634 96),(R Z2430 u107 107),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z933 91),(R Z4107 u100 100),(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3746,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1124 7),(R u70 Z1935 70),(R u120 Z2678 120)⟩,⟨⟨Z554,Z3902,Z554,Z554⟩,(R u91 Z1369 91),Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z714 71),Z3988,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2358,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,Z4138,Z978,Z978⟩,Z1749,(R Z2511 u50 50)⟩,⟨⟨(R u65 Z396 65),Z3789,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u7 Z1978 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3924,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 (R u91 Z1406 91) 96),Z2265,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z772,Z4012,Z772,Z772⟩,(R u96 Z1562 96),Z2378,Z3380⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3642,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z4167,Z1037,Z1037⟩,Z1822,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,(R u121 Z1249 121),(R Z2035 u56 56),(R Z2829 u56 56)⟩,⟨⟨(R u6 Z635 6),Z3944,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1434,(R Z2302 u61 61),Z3257⟩,⟨⟨Z814,Z4034,Z814,Z814⟩,(R u96 Z1615 96),Z2398,Z3428⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3708,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u54 (R u6 Z1073 6) 54),Z1890,Z2630⟩,⟨⟨(R u43 Z478 43),Z3877,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1291 u58 58),(R u121 Z2098 121),Z2850⟩,⟨⟨(R u70 Z674 70),Z3968,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2332,(R u120 Z3301 120)⟩,⟨⟨(R u114 Z875 114),Z4058,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u96 Z1638 96),Z2435,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u114 Z889 114),Z4079,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u1 Z1649 1),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z308 71),Z3716,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),Z1905,(R Z2646 u123 123)⟩,⟨⟨(R u91 Z512 91),Z3882,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1306,Z2117,(R u120 Z2903 120)⟩,⟨⟨Z686,Z3975,Z686,Z686⟩,Z1487,Z2340,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3563,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z4114,Z947,Z947⟩,Z1698,Z2483⟩,⟨⟨Z368,Z3759,Z368,Z368⟩,(R u71 Z1139 71),(R u70 Z1949 70),(R u114 Z2688 114)⟩,⟨⟨Z574,Z3907,Z574,Z574⟩,(R (R u91 Z1374 91) u123 123),(R Z2169 u122 122),Z3052⟩,⟨⟨(R u71 Z727 71),Z3997,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1522 96),Z2363,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z4145,Z1000,Z1000⟩,(R u43 Z1763 43),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z409 65),Z3806,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u120 (R u96 Z1198 96) 120),(R u71 Z1994 71),(R u54 Z2762 54)⟩,⟨⟨Z612,Z3933,Z612,Z612⟩,(R u91 Z1411 91),(R (R Z2273 u100 100) u107 107),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u96 Z784 96),Z4018,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 (R u91 Z1567 91) 96),(R u43 Z2383 43),Z3388⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3658,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,Z1860,Z2600⟩,⟨⟨Z453,Z3860,Z453,Z453⟩,(R u121 (R u91 Z1258 91) 121),Z2064,(R u120 Z2837 120)⟩,⟨⟨(R u6 Z647 6),Z3951,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),Z2315,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4042,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1622 96),Z2411,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3510,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4085,Z905,Z905⟩,(R u1 Z1656 1),Z2462⟩,⟨⟨(R u71 Z312 71),Z3722,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1105 u118 118),(R u54 (R u6 Z1915 6) 54),Z2657⟩,⟨⟨Z532,Z3886,Z532,Z532⟩,(R Z1318 u122 122),(R (R Z2140 u44 44) u58 58),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨(R u7 Z695 7),Z3979,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2345,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3569,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z959,Z4120,Z959,Z959⟩,(R u114 Z1725 114),Z2487⟩,⟨⟨(R u1 Z377 1),Z3767,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u7 Z1965 7),(R u54 Z2704 54)⟩,⟨⟨Z578,(R Z3915 u100 100),Z578,Z578⟩,Z1391,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z735,Z4003,Z735,Z735⟩,Z1532,Z2368,Z3351⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3625,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1019,Z4156,Z1019,Z1019⟩,(R (R Z1797 u100 100) u107 107),(R u121 Z2532 121)⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,Z1216,(R u71 Z2002 71),Z2817⟩,⟨⟨Z619,Z3937,Z619,Z619⟩,Z1415,Z2280,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4024,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1572 91),(R u43 Z2389 43),Z3413⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3670,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1055 u69 69),Z1879,Z2613⟩,⟨⟨Z460,Z3864,Z460,Z460⟩,Z1270,(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨⟨(R u6 Z653 6),Z3957,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),(R Z2325 u125 125),(R u96 Z3294 96)⟩,⟨⟨(R u65 Z837 65),Z4047,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1627 96),Z2422,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z924 u27 27),(R Z4102 u100 100),(R Z924 u27 27),(R Z924 u27 27)⟩,(R u65 Z1673 65),Z2466⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3739,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1118 7),(R u6 Z1923 6),(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R Z551 u44 44),Z3899,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1350 91),Z2154,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z703 7),Z3983,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1509 96),Z2354,Z3321⟩⟩,⟨⟨⟨Z88,Z3585,Z88,Z88⟩,⟨Z975,Z4134,Z975,Z975⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z385 1),Z3784,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),(R u7 Z1974 7),Z2712⟩,⟨⟨Z596,Z3921,Z596,Z596⟩,(R u91 Z1403 91),(R (R u43 Z2196 43) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z763 u32 32),Z4009,(R Z763 u32 32),(R Z763 u32 32)⟩,(R (R Z1555 u27 27) u32 32),Z2374,Z3375⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3635,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4161,Z1032,Z1032⟩,Z1806,(R u114 Z2583 114)⟩,⟨⟨Z433,Z3833,Z433,Z433⟩,(R u57 Z1234 57),Z2016,Z2821⟩,⟨⟨(R Z628 u69 69),Z3941,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1429,(R Z2299 u61 61),Z3245⟩,⟨⟨(R u1 Z806 1),Z4030,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1578 91),(R u43 Z2394 43),Z3424⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3694,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u54 (R u6 Z1067 6) 54),Z1884,(R Z2619 u59 59)⟩,⟨⟨Z469,Z3874,Z469,Z469⟩,Z1281,(R u57 Z2081 57),Z2846⟩,⟨⟨(R u70 Z668 70),Z3963,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2329,(R u120 Z3298 120)⟩,⟨⟨Z856,Z4054,Z856,Z856⟩,(R u96 Z1635 96),(R Z2431 u107 107),Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z935 91),(R Z4108 u100 100),(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1684 65),Z2473⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3749,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1126 7),(R u70 Z1938 70),(R u120 Z2680 120)⟩,⟨⟨Z557,Z3903,Z557,Z557⟩,(R (R u91 Z1370 91) u123 123),(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z717 71),(R Z3991 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2359,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3595,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,Z4139,Z980,Z980⟩,(R u43 Z1751 43),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z399 65),Z3791,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1187 u32 32) u56 56),Z1979,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R Z604 u5 5),Z3927,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u96 (R u91 Z1407 91) 96),Z2268,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u96 Z775 96),Z4013,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1563 96),Z2379,Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3652,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1039,(R Z1823 u44 44),(R (R (R u114 Z2592 114) u118 118) u122 122)⟩,⟨⟨Z442,Z3840,Z442,Z442⟩,(R u121 Z1251 121),Z2039,(R u120 Z2833 120)⟩,⟨⟨(R u6 Z638 6),Z3945,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1436,Z2303,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),(R Z4036 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1616 96),(R u43 Z2399 43),Z3432⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3710,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u54 (R u6 Z1076 6) 54),Z1892,(R Z2641 u123 123)⟩,⟨⟨(R u43 Z481 43),Z3878,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1292 u58 58),(R u121 Z2100 121),Z2858⟩,⟨⟨(R u70 Z676 70),Z3969,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),Z2333,(R u96 Z3303 96)⟩,⟨⟨(R u114 Z878 114),Z4060,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u96 Z1639 96),Z2437,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457713 ok2457713)
