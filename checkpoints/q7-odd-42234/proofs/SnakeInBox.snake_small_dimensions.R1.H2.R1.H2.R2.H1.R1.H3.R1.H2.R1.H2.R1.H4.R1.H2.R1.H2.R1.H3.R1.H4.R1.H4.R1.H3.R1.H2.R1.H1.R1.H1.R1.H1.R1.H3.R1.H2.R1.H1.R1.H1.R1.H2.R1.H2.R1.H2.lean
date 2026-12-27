import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 127005338427555) (lf 128106595147973) (lf 1941613)) (node (node (lf 1695879) (lf 15301910628) (lf 1695879) (lf 1695879)) (lf 1499317) (lf 1712209) (lf 3080313)) (node (node (lf 6715326495144419672198) (lf 16643981329) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094124085) (lf 6376087635) (lf 3227925)) (node (node (lf 86441664369572614550798358) (lf 126458065109076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 13356277955) (lf 106993846205060452603936802) (lf 3547567))) (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (lf 58827831861283) (lf 58829979639883) (lf 130307900350637)) (node (node (lf 5570207763) (lf 12080021511) (lf 5570207763) (lf 5570207763)) (lf 1387141674136010772) (lf 6107586579) (lf 1720444884026638398)) (node (node (lf 119309428007061) (lf 136349643374616) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021021) (lf 696397) (lf 3277083)) (node (node (lf 2214830105) (lf 138553095848026) (lf 2214830105) (lf 2214830105)) (lf 125907571876035) (lf 129757943210148) (lf 3539273))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 7315497035) (lf 7449927759)) (node (node (lf 83417800140907063963435012) (lf 15435874311) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12416639143) (lf 52232641470535) (lf 3195139)) (node (node (lf 120407060603027) (lf 109963377180726) (lf 120407060603027) (lf 120407060603027)) (lf 8523341871) (lf 52232909938767) (lf 3309867)) (node (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (lf 47834058006599) (lf 130857454854342) (lf 3490135))) (node (node (node (lf 1417373) (lf 10201636888) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 5302214727) (lf 1076488969238724782)) (node (node (lf 47830433718291) (lf 12482723857) (lf 47830433718291) (lf 47830433718291)) (lf 11584834534455803985946) (lf 119311441764553) (lf 3178765)) (node (node (lf 10805813403) (lf 128655343566906) (lf 10805813403) (lf 10805813403)) (lf 4228358177) (lf 1144036915530023070) (lf 3391803)) (node (lf 125906229502117) (lf 118211393151171) (lf 61030211084331) (lf 3424613)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583015338118) (lf 128106595147913) (lf 7315742765)) (node (node (lf 927837191354318982) (lf 15704563818) (lf 927837191354318982) (lf 927837191354318982)) (lf 1532087) (lf 663625) (lf 136904835801273)) (node (node (lf 1253401) (lf 17046683665) (lf 1253401) (lf 1253401)) (lf 33539064504365) (lf 6107586587) (lf 3211543)) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (lf 1613893) (lf 55531981545509) (lf 3195205))) (node (node (node (lf 1122437) (lf 3473785) (lf 1122437) (lf 1122437)) (lf 102816082665643) (lf 120410282221763) (lf 139104127590573)) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (lf 12685058213) (lf 5704933397) (lf 17114587327)) (node (node (lf 7969822190145161576584) (lf 102266661453876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1135011022429913260) (lf 1024029) (lf 3178789)) (node (node (lf 88521290514576) (lf 136354743648356) (lf 88521290514576) (lf 88521290514576)) (lf 117111747322053) (lf 1892455) (lf 3162451))) (node (node (node (lf 684626317392527492) (lf 3473791) (lf 684626317392527492) (lf 684626317392527492)) (lf 7315365933) (lf 7315497029) (lf 69826438324327)) (node (node (lf 117108525670547) (lf 16643981319) (lf 117108525670547) (lf 117108525670547)) (lf 12819292311) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 120409073868947) (lf 125356540198966) (lf 120409073868947) (lf 120409073868947)) (lf 69823216672799) (lf 69825364418639) (lf 3391797)) (node (lf 3557072931) (lf 56630151012419) (lf 130857387475110) (lf 3342685))) (node (node (node (lf 253969) (lf 12214902838) (lf 253969) (lf 253969)) (lf 11142328850567594852390) (lf 7449862223) (lf 202317522370640)) (node (node (lf 30238650327059) (lf 14227767313) (lf 30238650327059) (lf 30238650327059)) (lf 1414164371814563866) (lf 119311441666201) (lf 3293453)) (node (node (lf 12684894365) (lf 116561655005256) (lf 12684894365) (lf 12684894365)) (lf 175926021685280) (lf 6376005665) (lf 3277117)) (node (lf 1368103) (lf 7896134315035445444742) (lf 109411845445267746617638954) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (lf 19864535076) (lf 8560262142083443769540) (lf 8389501029)) (node (node (lf 663569) (lf 16912523388) (lf 663569) (lf 663569)) (lf 1532051) (lf 5839167571) (lf 208915598770236)) (node (node (lf 1261021641035644936) (lf 102264782405656) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094074909) (lf 14899962010) (lf 3408153)) (node (node (lf 12819095703) (lf 128657222615126) (lf 12819095703) (lf 12819095703)) (lf 46734412161093) (lf 1603336999258325028) (lf 3211591))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 129207314800843) (lf 1135037413930401964)) (node (node (lf 1237139) (lf 14227767303) (lf 1237139) (lf 1237139)) (lf 846777897163456660) (lf 119311307415701) (lf 17047716088)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 1564735) (lf 6376087631) (lf 3424553)) (node (node (lf 2885984291) (lf 136354877866086) (lf 2885984291) (lf 2885984291)) (lf 7822338331541218279556) (lf 61029808136231) (lf 3424597))) (node (node (node (lf 630801) (lf 1105925) (lf 630801) (lf 630801)) (lf 15906218155) (lf 15906480331) (lf 110621361574202983892762670)) (node (node (lf 117110136316053) (lf 17046683655) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297269) (lf 122610110881991) (lf 3449251)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 122610245099679) (lf 3522869)) (node (lf 55528894275619) (lf 98531217785703672605851654) (lf 136904835899593) (lf 3440993))) (node (node (node (lf 385055) (lf 13422862408) (lf 385055) (lf 385055)) (lf 12819226795) (lf 16040730831) (lf 24696946768)) (node (node (lf 84022336846697872777953286) (lf 14630469649) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685107355) (lf 136903762026649) (lf 3244303)) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (lf 4765294659) (lf 7181475939) (lf 3326271)) (node (lf 6912598055) (lf 1646665) (lf 131407546245323) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 8560262142083443769480) (lf 68726792429613)) (node (node (lf 1712273) (lf 1105937) (lf 1712273) (lf 1712273)) (lf 169328817643556) (lf 6107619411) (lf 69826438225983)) (node (node (lf 119307280507029) (lf 119856968712216) (lf 119307280507029) (lf 119307280507029)) (lf 68723570810925) (lf 745557) (lf 3522841)) (node (node (lf 1318945) (lf 125358956118106) (lf 1318945) (lf 1318945)) (lf 97926090784102505085681668) (lf 130307766132901) (lf 3408201))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 1053962173398221003) (lf 8523735147)) (node (node (lf 46732801122323) (lf 14630469639) (lf 46732801122323) (lf 46732801122323)) (lf 170428463505446) (lf 118761551593620) (lf 2081016)) (node (node (lf 10404368998033204142098) (lf 136351522422836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341883) (lf 8523604055) (lf 3162411)) (node (node (lf 10699552938607316860963) (lf 138554169589866) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 8412670172896167501956) (lf 1612349146650951718) (lf 3359063))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 1062963875027697860) (lf 140203773485263)) (node (node (lf 7822230218758660702340) (lf 12080021521) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136351858475188) (lf 122060287959190) (lf 3383707)) (node (node (lf 270365) (lf 117660227125306) (lf 270365) (lf 270365)) (lf 1144019321196298414) (lf 140202699579551) (lf 3473719)) (node (lf 55528894341157) (lf 127007083520195) (lf 136355080093896) (lf 3539297))) (node (node (node (lf 1433745) (lf 14362386518) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 14966972615) (lf 3080313)) (node (node (lf 118208171548823) (lf 15435874321) (lf 118208171548823) (lf 118208171548823)) (lf 105015911211163) (lf 1117012018962530456) (lf 3424531)) (node (node (lf 6375596059) (lf 139651399532616) (lf 6375596059) (lf 6375596059)) (lf 5033746499) (lf 6913024067) (lf 3440961)) (node (lf 56628540137507) (lf 1477220814650114056) (lf 130857723322538) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 110514274869385) (lf 7315742821)) (node (node (lf 1433759) (lf 15435874309) (lf 1433759) (lf 1433759)) (lf 1532085) (lf 5436465225) (lf 16712016089)) (node (node (lf 7895918115861830975622) (lf 16644186232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094124077) (lf 6376087627) (lf 3277077)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (lf 13624713411) (lf 1876069) (lf 3424579))) (node (node (node (lf 172037) (lf 3408249) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 139104127639757)) (node (node (lf 1812127763) (lf 12080701492) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 102157552558725185994768402) (lf 1720444884026638398)) (node (node (lf 6789122479188201341064) (lf 138548666662936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100905971885) (lf 1024085) (lf 3522847)) (node (node (lf 2214830105) (lf 139652607492186) (lf 2214830105) (lf 2214830105)) (lf 117111747289283) (lf 127558718357668) (lf 3162443))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 663629) (lf 7449927727)) (node (node (lf 83418980732527781374738436) (lf 15436144742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416639127) (lf 52232641470487) (lf 3219847)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 8523341855) (lf 69825364451415) (lf 3457325)) (node (lf 1368227) (lf 56630151028807) (lf 130857454854310) (lf 3539287))) (node (node (node (lf 1679517) (lf 12080021509) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 7449731147) (lf 1144045712696787118)) (node (node (lf 30238650343447) (lf 12483436602) (lf 30238650343447) (lf 30238650343447)) (lf 1414164371881812010) (lf 136903762043093) (lf 3195149)) (node (node (lf 10537361557) (lf 136351925076026) (lf 10537361557) (lf 10537361557)) (lf 175926021685280) (lf 1144036915261587614) (lf 3440955)) (node (lf 810742502000967812) (lf 127007486173379) (lf 61030076801067) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 1035927981061849222) (lf 128107132035269) (lf 68726792478821)) (node (node (lf 1187857) (lf 16643981317) (lf 1187857) (lf 1187857)) (lf 1499299) (lf 114912791199888) (lf 136904768684216)) (node (node (lf 18143619768341) (lf 17046839422) (lf 18143619768341) (lf 18143619768341)) (lf 33539064504349) (lf 12765570287405265141786) (lf 3227927)) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (lf 46734143692867) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 1220741) (lf 3506553) (lf 1220741) (lf 1220741)) (lf 129204361732267) (lf 129207314784459) (lf 1135037413930598604)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 46734814781461) (lf 140203773386943)) (node (node (lf 7969822190145161560200) (lf 109963242962996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1135011022429913244) (lf 12839492371139302883356) (lf 3227943)) (node (node (lf 88521290481808) (lf 138553766936676) (lf 88521290481808) (lf 88521290481808)) (lf 125907840344261) (lf 61029808365639) (lf 3342675))) (node (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (lf 11068532865973856059428) (lf 893005) (lf 61030076833839)) (node (node (lf 117110136283283) (lf 16644104312) (lf 117110136283283) (lf 117110136283283)) (lf 105015642742935) (lf 1540282755446358038) (lf 3326211)) (node (node (lf 837756402579759250) (lf 126456051843126) (lf 837756402579759250) (lf 837756402579759250)) (lf 96114251522628260181950494) (lf 69825364418591) (lf 3424565)) (node (lf 6778298403) (lf 56630687883331) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 385041) (lf 12482723845) (lf 385041) (lf 385041)) (lf 11879702695) (lf 14027448523) (lf 24696963180)) (node (node (lf 47830836371475) (lf 14228267092) (lf 47830836371475) (lf 47830836371475)) (lf 12819341499) (lf 136903762043033) (lf 3326221)) (node (node (lf 12684861589) (lf 117661166649416) (lf 12684861589) (lf 12684861589)) (lf 21475344416) (lf 663585) (lf 3162431)) (node (lf 3691307043) (lf 8486430125394151096454) (lf 13355938164705535279146) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (lf 162730271342600) (lf 7969930299079227113608) (lf 7315693645)) (node (node (lf 1187977) (lf 17046683653) (lf 1187977) (lf 1187977)) (lf 837769598329962642) (lf 6107603027) (lf 16980484285)) (node (node (lf 1261025489527685128) (lf 109961363914776) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8389107765) (lf 122060489179290) (lf 3424537)) (node (node (lf 14966579351) (lf 136353804124246) (lf 14966579351) (lf 14966579351)) (lf 55530505183301) (lf 13134568224772871192612) (lf 3227975))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 129207314768067) (lf 1135037413527748780)) (node (node (lf 1269907) (lf 14228185172) (lf 1269907) (lf 1269907)) (lf 1499191) (lf 14497259716) (lf 17047716088)) (node (node (lf 50031738740763) (lf 125356405981236) (lf 50031738740763) (lf 50031738740763)) (lf 4228341815) (lf 8523604059) (lf 3457321)) (node (node (lf 6644080675) (lf 138553901154406) (lf 6644080675) (lf 6644080675)) (lf 8412634141899923931268) (lf 1612349146651181126) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 1089543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 14027432133) (lf 140203773485287)) (node (node (lf 117110136348821) (lf 17046757502) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297241) (lf 119311441649815) (lf 3482023)) (node (node (lf 1946378261) (lf 139650191573046) (lf 1946378261) (lf 1946378261)) (lf 140200551833775) (lf 140202699612367) (lf 3359031)) (node (lf 3557138469) (lf 98531217821735768159698950) (lf 1117020816129425608) (lf 3473761))) (node (node (node (lf 647215) (lf 14227767301) (lf 647215) (lf 647215)) (lf 16040452267) (lf 13893198023) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 14630920282) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916399583387) (lf 136903761928345) (lf 3260687)) (node (node (lf 4228128799) (lf 128656283091016) (lf 4228128799) (lf 4228128799)) (lf 5033730115) (lf 6778806339) (lf 3350935)) (node (lf 6912663591) (lf 44535120453701) (lf 131407546245291) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (lf 58826892337187) (lf 8560262142083443753096) (lf 110016824868412175078228012)) (node (node (lf 1204243) (lf 1187975) (lf 1204243) (lf 1204243)) (lf 169328817643540) (lf 5839151171) (lf 210015244632158)) (node (node (lf 101715094462601) (lf 125354526933016) (lf 101715094462601) (lf 101715094462601)) (lf 95509714816837451367415836) (lf 745549) (lf 3162395)) (node (node (lf 2214846489) (lf 126458467762266) (lf 2214846489) (lf 2214846489)) (lf 97926681079912863791333380) (lf 128108474179749) (lf 3424585))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 1053962173398212802) (lf 7449960527)) (node (node (lf 29139004497941) (lf 14630838362) (lf 29139004497941) (lf 29139004497941)) (lf 170428463505430) (lf 14295793812) (lf 2064632)) (node (node (lf 10404369013426501156891) (lf 138550545711156) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228309039) (lf 6376054815) (lf 3195179)) (node (node (lf 11208532131) (lf 139653681234026) (lf 11208532131) (lf 11208532131)) (lf 1630279) (lf 131407277777095) (lf 3408215))) (node (node (node (lf 1286277) (lf 1089553) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 1695823) (lf 140203773485231)) (node (node (lf 7822230220957683957892) (lf 12080783412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136351858475160) (lf 118761685827734) (lf 3178761)) (node (node (lf 4093878293) (lf 119859250413626) (lf 4093878293) (lf 4093878293)) (lf 1144019321196298398) (lf 1144036915530088654) (lf 3506487)) (node (lf 88255274414894044026257412) (lf 118211393167559) (lf 136355080077512) (lf 3309923))) (node (node (node (lf 1695889) (lf 14630469637) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 16040714439) (lf 3080313)) (node (node (lf 118209782161559) (lf 15436226662) (lf 118209782161559) (lf 118209782161559)) (lf 12550758555) (lf 1117012018962432152) (lf 3490067)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (lf 6644359235) (lf 6913024035) (lf 3473729)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 1071986469458493610) (lf 3457387))))) (node (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 128107132035271) (lf 8389501035)) (node (node (lf 1695903) (lf 15436128358) (lf 1695903) (lf 1695903)) (lf 1482915) (lf 663631) (lf 16712016057)) (node (node (lf 7896026202252887867526) (lf 16912449553) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094124061) (lf 6376087579) (lf 3326229)) (node (node (lf 10805829783) (lf 136353669906516) (lf 10805829783) (lf 10805829783)) (lf 13624729795) (lf 59930162520133) (lf 3490115))) (node (node (node (lf 303109) (lf 3424633) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 12175328519692063703115) (lf 139104127639725)) (node (node (lf 5570224147) (lf 12214255623) (lf 5570224147) (lf 5570224147)) (lf 12416622757) (lf 1744981) (lf 17114718431)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971869) (lf 696349) (lf 3391779)) (node (node (lf 270365) (lf 126459138850916) (lf 270365) (lf 270365)) (lf 125907840311491) (lf 129757741613220) (lf 3244363))) (node (node (node (lf 4899151881) (lf 3408255) (lf 4899151881) (lf 4899151881)) (lf 4094009381) (lf 7315529805) (lf 8523735119)) (node (node (lf 83418980840616371454885892) (lf 15704342535) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015777091735) (lf 47834326425623) (lf 3227907)) (node (node (lf 120407194820755) (lf 117659958689846) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705591) (lf 52232909938719) (lf 3440943)) (node (lf 1400995) (lf 56630687899719) (lf 127558852591782) (lf 3391835))) (node (node (node (lf 1679533) (lf 12080685108) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 6375989319) (lf 1144045712428351662)) (node (node (lf 47830836387863) (lf 13422362641) (lf 47830836387863) (lf 47830836387863)) (lf 1414164371881811994) (lf 119311441764505) (lf 3244301)) (node (node (lf 12684861595) (lf 138550948364346) (lf 12684861595) (lf 12684861595)) (lf 21475344444) (lf 778321) (lf 3522875)) (node (lf 1026915284114751620) (lf 127008023044291) (lf 13355938164705535475786) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 2617548809) (lf 128107668906181) (lf 59930565189709)) (node (node (lf 139273) (lf 16644087928) (lf 139273) (lf 139273)) (lf 1499283) (lf 114912791167120) (lf 2072701)) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860085) (lf 122610245001371) (lf 3277079)) (node (node (lf 12819095707) (lf 125358687682646) (lf 12819095707) (lf 12819095707)) (lf 55530236715075) (lf 1603340847750594628) (lf 3342661))) (node (node (node (lf 1351813) (lf 3539321) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 120410416439491) (lf 1135037413930598572)) (node (node (lf 1220755) (lf 13422362631) (lf 1220755) (lf 1220755)) (lf 12148056213) (lf 5704818709) (lf 140203706269886)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (lf 1135011022429847708) (lf 1826911) (lf 3375401)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 125908377215173) (lf 61029808365607) (lf 3375445))) (node (node (node (lf 237585) (lf 3539327) (lf 237585) (lf 237585)) (lf 11611234469) (lf 14027432139) (lf 69826438291535)) (node (node (lf 99516339658901) (lf 16912449543) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 1540278906820018198) (lf 3350935)) (node (node (lf 981886983818403986) (lf 128655075131446) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551866551) (lf 122610245099727) (lf 3473717)) (node (lf 29140078338083) (lf 56630687948871) (lf 128108608659657) (lf 3375457))) (node (node (node (lf 647185) (lf 12483338298) (lf 647185) (lf 647185)) (lf 16040468655) (lf 14027448519) (lf 202317522370640)) (node (node (lf 47832446984211) (lf 14362001425) (lf 47832446984211) (lf 47832446984211)) (lf 105016045559963) (lf 136903762026697) (lf 3162383)) (node (node (lf 846764701413228692) (lf 119860189937736) (lf 846764701413228692) (lf 846764701413228692)) (lf 21475328032) (lf 193520355377184) (lf 3277119)) (node (lf 6912532515) (lf 8486466157489772093574) (lf 13355929156955920744490) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (lf 19864535048) (lf 8560226109437932765320) (lf 7315693613)) (node (node (lf 1319057) (lf 17046741118) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 5704933443) (lf 16980476092)) (node (node (lf 1261025489527668744) (lf 116558433779736) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8389107757) (lf 14698496154) (lf 3473689)) (node (node (lf 14966841503) (lf 138552827412566) (lf 14966841503) (lf 14966841503)) (lf 55531042054213) (lf 1603340847750348836) (lf 3342663))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 981897982156300482) (lf 1957999)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 118761551593620) (lf 17047716088)) (node (node (lf 50031738707987) (lf 126455917625396) (lf 50031738707987) (lf 50031738707987)) (lf 4228341807) (lf 6376087583) (lf 3506473)) (node (node (lf 2886000675) (lf 139653412798566) (lf 2886000675) (lf 2886000675)) (lf 8412670170696942895236) (lf 1612349146651181094) (lf 3490133))) (node (node (node (lf 1286289) (lf 1106053) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 15906513101) (lf 131407411994831)) (node (node (lf 6641530511650192507012) (lf 10200743953) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614280857) (lf 122609976533143) (lf 3514795)) (node (node (lf 4093878299) (lf 109963645616186) (lf 4093878299) (lf 4093878299)) (lf 140200551833759) (lf 140202699612319) (lf 3408183)) (node (lf 6778363941) (lf 113812943986883) (lf 136355080093924) (lf 3490145))) (node (node (node (lf 9961593105864873607174) (lf 14228168788) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 14966972619) (lf 24831082578)) (node (node (lf 118207768879251) (lf 15301640209) (lf 118207768879251) (lf 118207768879251)) (lf 12819325099) (lf 1117012018962530504) (lf 3293455)) (node (node (lf 6375612447) (lf 136352864600136) (lf 6375612447) (lf 6375612447)) (lf 5570601027) (lf 6778806307) (lf 3375425)) (node (lf 30239724199971) (lf 40136939708425) (lf 130307900137643) (lf 3359083)))) (node (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 1663051) (lf 139104127639781)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 169328347742228) (lf 5839151123) (lf 210015244632126)) (node (node (lf 119309428007063) (lf 126454038577176) (lf 119309428007063) (lf 119309428007063)) (lf 139100906021045) (lf 1024091) (lf 3195163)) (node (node (lf 2214846489) (lf 128657491050586) (lf 2214846489) (lf 2214846489)) (lf 97926681115943859833552900) (lf 130307497435301) (lf 3457353))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (lf 1053944578930204834) (lf 1679437) (lf 7449960495)) (node (node (lf 46732801155093) (lf 15301640199) (lf 46732801155093) (lf 46732801155093)) (lf 170427993604118) (lf 118761551593620) (lf 3162371)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 4228309023) (lf 8523604047) (lf 3244331)) (node (node (lf 11476967587) (lf 138555109113976) (lf 11476967587) (lf 11476967587)) (lf 47833655337027) (lf 131407277777063) (lf 3424599))) (node (node (node (lf 1417349) (lf 1187973) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 5436465223) (lf 140203773452495)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 136351858458776) (lf 999917878962077846) (lf 3211529)) (node (node (lf 237589) (lf 125356808634426) (lf 237589) (lf 237589)) (lf 1144019321196232862) (lf 1004422578034032798) (lf 3522871)) (node (lf 125905692565667) (lf 127007486189767) (lf 1925227) (lf 3375461))) (node (node (node (lf 1302663) (lf 14630821978) (lf 1302663) (lf 1302663)) (lf 11879694480) (lf 16040845519) (lf 3080313)) (node (node (lf 118209782145171) (lf 15704342545) (lf 118209782145171) (lf 118209782145171)) (lf 855787295844155546) (lf 1117012018828214424) (lf 3178773)) (node (node (lf 6375596055) (lf 119860995244116) (lf 6375596055) (lf 6375596055)) (lf 6644392003) (lf 7181459523) (lf 3506497)) (node (lf 88859811120685952352403462) (lf 1477224663142137864) (lf 129758144315562) (lf 3309933))))) (node (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (lf 819750800901554310) (lf 128107668906183) (lf 7315742797)) (node (node (lf 1695919) (lf 15704342533) (lf 1695919) (lf 1695919)) (lf 1482899) (lf 663629) (lf 16711884985)) (node (node (lf 7896026205551422750854) (lf 16912621692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8389107771) (lf 6107586635) (lf 3162391)) (node (node (lf 12819112095) (lf 138552693194836) (lf 12819112095) (lf 12819112095)) (lf 111063963566275) (lf 59930162520101) (lf 3178821))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (lf 10994736881380318609451) (lf 120410416455883) (lf 139104127590605)) (node (node (lf 10109185061857406386195) (lf 12214919222) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 12416622741) (lf 5704933445) (lf 17114718399)) (node (node (lf 7969822186296669536392) (lf 100067638165556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 851282596235411612) (lf 1024077) (lf 3522851)) (node (node (lf 270361) (lf 128658162139236) (lf 270361) (lf 270361)) (lf 125908377182403) (lf 1062977070777794724) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 630853) (lf 8523735087)) (node (node (lf 117108257235091) (lf 15704580202) (lf 117108257235091) (lf 117108257235091)) (lf 101717107859607) (lf 1540282755446358086) (lf 3260675)) (node (node (lf 120409073901723) (lf 119858981978166) (lf 120409073901723) (lf 120409073901723)) (lf 69823216705583) (lf 69825364451359) (lf 3375413)) (node (lf 1351717) (lf 47834057990211) (lf 1071984270166769830) (lf 3178845))) (node (node (node (lf 918828892453732484) (lf 12214255621) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 7449731143) (lf 7449976913)) (node (node (lf 47832447000599) (lf 13422960712) (lf 47832447000599) (lf 47832447000599)) (lf 1414163272302936090) (lf 136903762043081) (lf 3260685)) (node (node (lf 10805813397) (lf 139650460008506) (lf 10805813397) (lf 10805813397)) (lf 175926021685280) (lf 778273) (lf 3195197)) (node (lf 1026919682161262724) (lf 127008023109831) (lf 13355938164705535475754) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (lf 162730271342600) (lf 128106595131529) (lf 59930565189677)) (node (node (lf 270353) (lf 16912449541) (lf 270353) (lf 270353)) (lf 1532067) (lf 114912656949392) (lf 8389500989)) (node (node (lf 1261025489527685140) (lf 100065759117336) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094074925) (lf 14899962058) (lf 3375385)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 55531042021443) (lf 1603340847750594596) (lf 3162439))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 129206509461699) (lf 1067481769849749676)) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 1531270608053633044) (lf 17114833145)) (node (node (lf 32437673631771) (lf 117659824472116) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022027194524) (lf 6376087639) (lf 3408169)) (node (node (lf 2617548835) (lf 128658296356966) (lf 2617548835) (lf 2617548835)) (lf 125908377247941) (lf 56631493189671) (lf 3391829))) (node (node (node (lf 368657) (lf 57349) (lf 368657) (lf 368657)) (lf 12684992683) (lf 13758980293) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 16912539772) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974297) (lf 1540282755446259734) (lf 3416479)) (node (node (lf 981886983952621714) (lf 136351656640566) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866543) (lf 140202699612375) (lf 3506485)) (node (lf 55528357404707) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3408225))) (node (node (node (lf 647175) (lf 13422362629) (lf 647175) (lf 647175)) (lf 11745452199) (lf 14966989007) (lf 24696963152)) (node (node (lf 47832447049751) (lf 14362484822) (lf 47832447049751) (lf 47832447049751)) (lf 12685107371) (lf 119311307448473) (lf 3211535)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 6913040483) (lf 3309887)) (node (lf 3691372583) (lf 8486466157489704943750) (lf 13355938164155175485482) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 19864518664) (lf 8560262138234951729288) (lf 8389500973)) (node (node (lf 1450129) (lf 1187847) (lf 1450129) (lf 1450129)) (lf 33538661720085) (lf 5704933395) (lf 2089087)) (node (node (lf 101715094462613) (lf 117657945423896) (lf 101715094462613) (lf 101715094462613)) (lf 8389107741) (lf 122060489179290) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 139652339056726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042086981) (lf 130307766132933) (lf 3375433))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 1053955576194228418) (lf 7449960551)) (node (node (lf 29138736029715) (lf 14362402902) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973036613654) (lf 14497259668) (lf 2081020)) (node (node (lf 10404224882845128286226) (lf 128654940913716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341791) (lf 6376054863) (lf 3522857)) (node (node (lf 6644129827) (lf 136355146301546) (lf 6644129827) (lf 6644129827)) (lf 8412670172895966150788) (lf 1612345298024710182) (lf 3539285))) (node (node (node (lf 1417361) (lf 139269) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 15906480325) (lf 131407411994799)) (node (node (lf 7822122132367603810436) (lf 10201735192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717040857240) (lf 122060287959238) (lf 3547567)) (node (node (lf 2214830101) (lf 116560715481146) (lf 2214830101) (lf 2214830101)) (lf 860289795624386718) (lf 140202699579599) (lf 3424567)) (node (lf 6778429477) (lf 118210990497987) (lf 128108541542600) (lf 3514795))) (node (node (node (lf 1302673) (lf 14362001413) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 16040714443) (lf 2039929)) (node (node (lf 100615985504407) (lf 15302008932) (lf 100615985504407) (lf 100615985504407)) (lf 12819325083) (lf 977398781112287384) (lf 3326223)) (node (node (lf 2080595991) (lf 138551887888456) (lf 2080595991) (lf 2080595991)) (lf 6644342851) (lf 7181492323) (lf 3408193)) (node (lf 56628003266595) (lf 1477224663142154308) (lf 130857723322570) (lf 3391851)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 58827831894059) (lf 58829979623499) (lf 130307900350669)) (node (node (lf 1812111379) (lf 10201653272) (lf 1812111379) (lf 1812111379)) (lf 1387141674136010772) (lf 6107586627) (lf 210015244501054)) (node (node (lf 101715094446217) (lf 128653061865496) (lf 101715094446217) (lf 101715094446217)) (lf 139100906021037) (lf 745501) (lf 3244315)) (node (node (lf 270367) (lf 136354072559706) (lf 270367) (lf 270367)) (lf 117111478853827) (lf 129757943210180) (lf 3490121))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (lf 1053944579064422562) (lf 5167996997) (lf 8523735143)) (node (node (lf 46732801187861) (lf 15301927012) (lf 46732801187861) (lf 46732801187861)) (lf 12819308727) (lf 1761367) (lf 3187075)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 8523341879) (lf 8523603999) (lf 3260715)) (node (node (lf 1351843) (lf 139654620758136) (lf 1351843) (lf 1351843)) (lf 56629748359235) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 1679493) (lf 10200743941) (lf 1679493) (lf 1679493)) (lf 3154468903) (lf 7449747535) (lf 140203773452463)) (node (node (lf 30238247673875) (lf 12215001142) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 122060220711062) (lf 3227913)) (node (node (lf 499741) (lf 126456320278586) (lf 499741) (lf 499741)) (lf 1144019320927797406) (lf 1144036915530088606) (lf 3359035)) (node (lf 125906229436579) (lf 127008023060679) (lf 61030211084387) (lf 3391845))) (node (node (node (lf 1433735) (lf 15301640197) (lf 1433735) (lf 1433735)) (lf 11879678096) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 118209782210711) (lf 15704662122) (lf 118209782210711) (lf 118209782210711)) (lf 1548349) (lf 1794139) (lf 3195157)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (lf 97322144410151951708749891) (lf 7181459491) (lf 3522881)) (node (lf 100617059360931) (lf 119310502125765) (lf 130857655943338) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x940108a508f731b643dc84c68f6b29a4419473189d61a2a336c6010cd9083e4458afd0e62218c37b885f004a008c10784f109e621cc4378aaf1502148c3da86cf111e1b543e786af0e9e224c1508489140214e41b0856c841f1cc443180250046083c4398aaf0f6a1b543a7829c841f083c433873110c6009401188570d5e224c144829d10d61d1c19c86d910822b8a42bc0250046223c18982a10e961b4441c89d9096621fc1d38856841f1cc4431802500460a743a387490db21b3c420872f0eee2c0c1078892959720dc397420f804a008410782b50d5e2b2c1b24b038a722c5257ec88b0e62218c37b885f10ee13ac5818a810d9e1e6401380210d162c6c57e4a81804a008c5404b1b804a008c2e885cf10fe220c5788b198fc61b4c3a6829c962f29c41504b038dee217c275873110c60374012802305a6219c14e87470db2210426c852d162a224c357854f1606223a58ac33f0d3d2c4e1e28539160f2b8c56aca45098d1ef641387bc9577210c3dc47318e622c1c3418b150dee217c16a80dd10b221440128021003e085c39786cf0f5e2abc43980d1024e012c2e78abb15a92c1e37b885f05aa2c4c44986af111e1a2c2788b0696271bdc42f82d516261a2c500c4f110e62abc5008ae296270cfc58a473190ee1bdc42f873111261abc5898b07111d1cc63988b158502219a398c02500420cfc10b872d0e621b6436888410ef21a7c2b3836a95ef28dc3ee4ad58ba2173c57b8ad4961b2c344414b1389d62c4606884b6961f1a5c35b4af791062bdc43f4b0d95e221fa3b6c6f310021db23b3c8310ecd2c2e2bb8b09878a16ca565c313111d1cae012802315091bde3958acb11151b3603a86cd0ded2bfe18682e495b712242b647338fd2210c3cb472b95fe039c07281a70042008c08a87150da61ccc38986d10fa21c3c36c884110ce0094140886315b60c4c44786af112614e434f856d0d360d04242863f0e56083a568cad107f92c161c083ea95ff21dc06e8aff11261abc4478b0514622c1e2918872960b153c581c51d10f52bfe57f8339067e21ac14488669603193434d4aff804600840d381150e261b443bc836a95fb21bc24483fc95f70b443454af9834e045257bcae115e11cde36b873695eb209c3984af394d21f72578c027004a2962577c3ad0b3d2bb64e5874a95d718fc574c56f0b652b9e2b785b695cb15bc31f85b495c714e434f4ae1959e1cba565c1a715952b7e1ef85c09597008c0108aca95bb29a43e64adb804a008c010811505422b4c3884ad984ea0222500ca0110812b5e569877695ab0094010821295a720dc3a44ad18f322b3e41b87de959b27ac3964acb8cfa0454564c82b158f1f5c38b4ac5946e1f32561c3a909652b063a988430ee92afe36888248e3720bc38d4abd904a209c3bc4abb83e6220a55cc69f08d21a7238ec8310e392ade3088a32956b10cc28a4a6b8cfa29ac34f4ab38c8a1a6a558c2af0b492abe013802315552ab641487ef0b692aae24884ae95531b4c3994aa78cea1d1c4218812954b0e8c2594aa38c52019a550c823153f20dc41a4a9d89c61a2a54dc9eb0e8d2a6636787ea952f14cc34f4a958a5a1362549ca490425295e52b87329523154426f49e793ce1d4a547ca1705311d4636b8750951b1ebc545c6cf1513208c33e4a8794d619f2542c67f10462a0e41b8a818e920a7253fc6d50f6929f61dd84da94f712bc53cc7e3101a1eca53bc7b50fae1d3a53ac8370f5d29ce2c88a71940e1d32537c63f14db1a0434e8a6b904229a6421884094cf28dc4104a658b22298e50c867e94c3209452fc827101129762a784de94b70f0c2d94a598ade164252bc80d1051215e428801f109f0a34145801c8e57215c001884f03fb01d40fe86f1103e1caa3afc6d90ebd295601280230539294e1ef8a4094a3085c524ca490e65293e1dd8a40949b0eb420d4a4b8e6a1e7e36a879e94931b4c4148680948f0f3426384690b6529163de8827108d1e4e40f879294870f141fc4541893215041e684c69483138426d4a3f8b9a171250bc67f142e1d2251ec3df09ce136a39fc72110021cfa51dc30d053128e60f9829d0b6e1d1c51bc8430fd128d61ca8590946715bc2c74a3189c61362085c841108e1b6436887470eea1d5c14d836702160aea517c5a30b42115c1d84a2388f6288a516c65f08f60222515c2370bfd28a62b886030bcd289e2b8860b0bc9289641987f590861fd2511c279011128861088a1f8fd2210c3964a1d85e2144250dc22905f928663ef8a17906e208a50ac0ef01da2742509c7590fdf20343f74a118532283e0e385a4941b0d442ac86ac941702d414e4a0982921442503c6d30fc5281607382ba940707cc15c4a018db21eb24ffc1e30b4927c600481d913e127f619089e08ddf17e42ff825908a2019a371c6ef0d87014c36186e293f718dc2da49f98d7e02e44fbc6bd001127d621985fc93e700244f8c0530d7a20bc37049ef8cfe0ae44f6c82113d7210c3a949e98f72279e36c89e5904219e24f1c7e90b652786312862300cd277e21889dd8aa6143a4edc3450d39276630889d786261a424eac3df09ad0f561ea89d3885a0e1a4e8c1f903f6273e00480750d8220c437749cd8dde01d24e5c6d1107127261c185f6938f03ec26d49c581a212e24e1c02b0156058c0a5807700cd) (q (ReplayFast.packedGroup 6 0x210c4024bdd8cca17da5edc0d102551f3e54f87ce97b3025404980fb17af0b4c0944bd58c6e15dc2d94a7d81ba29f25e8c0b517a12f4e07d8b2697a30e2425c4bcf83ae28ca5e6c38908252f2e543869a9793172c3324bc78c02163236cc8210db2210458a4bc58132024c5e1c3df0b9e139c20c4bc189ce1a2a5dfc67b12052ef605e829c977707cc2da4a9983e619d42da8a9910292ee619f8b15176f0ae45dac8470eaf209c3ab4bb3908e2ec641387ec975f18e42fb88fe975b0c041724bab80ae21740df81e297531f043eb875a974f1eec41b8814974b172c47d8b9983e608525c6cabb10412dee18088e28fc7039c26547df8d5e241a3d9c6390d351b4e47f81a30ae2180c5c686d28e930bc40a546d391fe180c5bd8ba48da3068c47f8571016a1b4446b874911d61f7c27584f311de239c2488395095e1ecc36987e30c06164a5b7ca6314691f7e48188ff03461b3e2b8867910461b3c3ef86030b1d1d2605a8b6f120e15c427880d11206236c33c88230d9e1d243ef858f0c020a845c8c2ff0d292dbe2b8860b0a4623ac2788b6e8da3068c5cc86d11722240c5d2c8ff0ae2068c483858f0fbe1b3c403852311d613b45d1c7af11cd2e863578902973f080c2e44b9d834e2b6a5b7cb6312051b46368858316dd2e6e2b8858e97331b4447f86010c162e5e34a8906972b10dc28b4a9786722a5a368c8ff0c061b425c9c33906c51b46368890303462e4647f857116c7298c2c746d1821202d40d188ff0ae201ec02c805510ba1b4447784e316c623ac06b8019015610dc5c885930fc61b4c3d984af092614544794b918c0623fa368c8ff0c061b423bfc84d06ce1b5e36b877e971f10dc28a46d185fe1b440d188ff0ae22dec5c6c8410db22e2e3ee858e970319242d94b7b8d5e242c5a9c6390f591b460d188ff0ae2241c3058b7710721b443f0858e8f5b14e434d41a391fe068c36787110eaa1ddc3ce890316a6075c46d82830f590d8e0d383628f5b15c40eb88db11c62dec05a8b8b11de2e0446b84f109e623ac4738491072a12bc3d688138db2204c33a4b8191c62dec05a8b8b170223ba5c5c4e709d6239c46b8b89834e2cb25bdc1c7012a024c158828105fe237c19982bb01ba048c1b181a711ad2d4e3ce868712052a2e07388d69397272c3f049ed891219a23d7c4890ce11e7654581a28ea70f142db47178c9216d236ac77916b91af617f831d11c60b6e19983648347068c48182db13da19fc41486d30f3a208436c87530f5e075c46d881511fe15c435e88d701a20b3c27788df11ce0a0c33a88e306660aec15c84c5041a2dec1fc46bd8346240c16d867f10561b5438b88210db21d4c3d784a503ae236c0e5881511fe15c444b8859050219d446f849b093a039c15e800914be08345a986bc970f0e4c2c64b85893627da5c1c52d0a1d297e0d3810e93db1ebc0d1890305b612fc0eb88db038e27b446b867f104220ac36c86d50ea61c5c52f82b1050202d446f80e7057a08340884b818502237c5bfc0e716fb0ccc15d4a5f83ae236c16d84bf0f5e27b446b81a3104a240a4f6c095012601dc44d80d102460a1c14081068f5f0b6c40a88ff11d615c452f42db8fbe23fc2b888ef05b6180c4f646e18a46241a1c6c6e10a4a014a16dc1a303ae23bc1c687af05b52dee1c484ba96f3180434a4b778c161a423d7c28111b51afe0f985b6871b068c48181d711b6072c0ea87df11fe15c444b885901161ebc483860b0b1a0e244f688d716e21384473804507260e34294868100a620ac37086d509761afc38b80b505021af408888df01be00225b8c52311d527b627484e511ce2cec47547af8346240c0eb88db039607543ef87af038e23fc44b885901162dc446b84e909ca239c47583950c1a27b405a84af16eb14945b9c495092e27ca4f6c0950126048c15880dd01f60c7446f88e3066619fc4f682ba96e3068c4818583104a2dbe02c80570c5e1a52412c2ff10492db61428b6b850e0072306c5710c1a0e5c2c64825834e1a0441286d10ef20db20d1c7df11fe15c40d18b5e96d31d4c421870e8347205447f857116c623bc0d188e709da23ac52fc4910ce9068e1ca88eb09e2235c022838d07262d8c2c581d711b6072c0ea881511fe15c4244867509e2235c477889710b2022c24e80090d7a1afc37080530346235c4778a5f16cf0a0446f4b65901219c252fc0e7022619c452f871296c7139c27188e7072a23aa5b0c57116bf180c2c646c190621b025aec1a706d92d6e0d286e38dc601d25acc24506c92d5e07384cc96ab09141b64b5382261afc0d086fd01892d4607382bc969f1ccc1fb49e3878a122433488051086278a5a6c19f067a0daa5a5c0bb05352aae05e8aaa9693069c2b64b4786020d9a5a2c0dd09bd2d0e0d3811296830c0414c4b3f8dc2014a59ec01b086d2a86550867c96770e542c64b398d9e20d44eb49f78d7e27da59bc3c5098d2cd605e829a96670ce435047a3905e1e8a195c383089e0eda194c32b00c20ca2598c0b102012cbe10085c2965b011408a4b2b932e138c4c44b2987ba1702565cacb0e912c9e27284da964b2afc33c4b23901a1e72590c6010b3d2c7e0f485c8951b2a345574b1d8776172258dc1e905712bf61a28ae29487009c0108a42950329d4411485790ae083a528c33f0d3928061d684b890af) (ReplayFast.packedGroup 6 0x1e0201dc029007500c642980308ee7007c3b9404b8052012a024c0290091011e0468033008d022642a8088802b0054044401380260222008c0110111007645b801c903322cc00e4817914e007240ac8cf00392036465801c9003234c00e47db918e00723ebc8af00391f2e451801c8f8b227c00e47c1918600723d5c8bf00391ea6455801c8f0b22ec00e4783913600723c0c899003901fe03f801c80fb01f400e40418082007201fc03f003900ee01d801c806300c400e477390a20072040c081003900f601e801c80a71dcc02940098ee600223b8c7730ee11c163b9870480eb1f2c03a46c98f961b22373c8010dcd1b2e40086ca8d8f200436346c5903e1b12385c81f0e151c0640f87008dbf207c36f473b90621cea37fc8310dfd128e41784a28ed720bc3b54739905e1ce2383c82f0e0d1c8e413872286ff209c1bf40a7904e029a3b2c837102906e641b81b88ec320dc3e24745906e1d82379c7810de506063c081808e871e043b247198f021c6237ac7d70de91bae3eb86ea8e4f1f5c3e0424b901a092a33ac81d0ce91c9640d86748e47205c33a46fb903219d22c0c7db0b01128e3d484a28df31eac251437f8f060dfa37ac78506fd09a63a2826884971d0c12541b98e4a06e2379c727037106063918180814f1be405346eb8df6029a03ac6f500e91b9e379807480a71bac02946e58dca014a365c6e700a5002636580088d931b2400446c78d8e0022362c6c500112bde2b78af6942b00d450a49d1806e2742635c56f18d52c2e31b8b0a945b010451640f3806a03ca061c0230185031601180c483b700940ed40f1806a03c21e7c039079d0f4e01c83d287a300e41e8439b804e0e6a1ccc0270731011e01080468183008c0604bd98ba22f02598c4eb17b12c160208b04891f00f4598448d813212321f7c04107dd0fa602083e887db01041f643eb80820faa1dac02f0769012e01d804a89170264247427d8132122a06ac02b01a9036601580d881af00ac06b40db8056036a04bc09704f909fe04b827e835702540d5404980760122511c0411445040601e8100820700f40814105807a0412103c03f040d041e01e8106876300bc1d841a9812a06a2105c03f0415082601f8208876f00bc1db43b3805e0eca1dcc02f0771079601681e483cf00b40f341e3805a078a64bc02b192d31462278c50865700bc1954cc78862143a662c3e70b91330e420869c998310c42fb43f387e619a265fc5c503d232f615c8cbb976a1a7265cc4310caa17da65bc43108fd1fee40687fa996b07a41dd85c48e97209c3a547f7906e1fda659c61f0bee113c2cf48358cfa20d441146ed8dda01d21cec3fb07fa0dc41ce4cb184ce099415c4caf869214fc34f4cad82ba0a6a374c0530f961ba2655c543195312642634ca7964a2022652c6050d21328e28e897c99430e241fb480b8ada202c40687d2993f039c15e8ba9099d31ee63d8668993b15bc4bf476d8eda01d2360c6c10011326e02983990dca1e2e40f878a8f1320c43c44c998c06260a64bc0ab02c6036a64ac3bb0b81324e420866a992329143f147b58f6a1a4241ac837106a1a42647c6350d5932360fc857b0b69322e324869a991318144c14c8787ae135a642c54f0d5931fe0cc856c94cf299c33c484398fe16ca3f4c8430fd1320e2178386990312644be4c7f8ce6133263ec66b18f71a4463cca9f100d18b603a86ed0db518ae31580650c591e3e417878e98ef163c2ca8573073131d603180610c5d0d6e0c8819514610d661ad808306b131ce1e28679171a133a617cbdf13b51fb661787ec88bb14dc2b6845d098d31c60318065064d31be09484098812136a636c4890c6e18143344c6b8cf6299c2db4c69860e2582517ca2f18cf00bc2d14c6586660ae240ac8150ce9310e0f98c430b652b6601f8ad898c700ac01784b898c3138c25b4c5f83ae314c5e74c5d9196022262dc19109bd316600c8c5780360a4a62ac56f0ae226ba376c82f0dd9314e538829898a30e0c21b4c4f933e13b44b64af78b662bdc2c64ba78cea2e9c2634c4d805600bc25d4c4b83a6312618782988e1b01d407886f310021c32623c3310d593116357890a9887284c15c4c418c0219c261fc56f0c2216323cdc8270f3630f602283fa981713b460547b1904e1ec261dc28911c51f8641387e08e27209c3894c3985ae1a2a61bc8270f3530d627089d4986715dc3248bba98631d5c15d475d8f021d72617c827108e1a72616c6770d7530ae19f890a985301dc02a8c278166052a612c6370b65213e42e889b109d308e03b805505123086146814a983f15bc3088b3a983b18d43344b6d90ba226c5b64c1b8c6e23fa60cc3c5182f131c2d98c158fde1efa609cc050ef530465758bb30d3d2ebe31a8bae981f180c3d74c0d8b96170a605c5d1149b02640498a4c98132124603c66f180b20344054c03878a300624483f697ff1abc3314bfd8bb2167a5b5c85d11362daa5fdc3390d392fe63018b9a97ef18fc1e28bf595aa1a6a5f9c0e70fc60cfc5d482ba8f3b23fc301879d17352fc615a85b897df0aec50a82b88de31bc403a47d58fae1f52512ca250bcd2fb605a829a97d7025404982d509e22f6a545ca8b05752fa606e84ca97cf2aec3e64be580f601dc2b14be38ade1afa5f0c0771136045c054810097bf19a4420c8411087))) (q (ReplayFast.packedGroup 6 0x213436b8e63867239861808364833b15b428d819d0dc5397e236827c9cbb12246ca4e5b99d2145272cc52d0a21395e668812a9cab13b46fc4e5398c238b42884e519c6a143a727c68d0d69393638080c29c971694724c8310bf9391e41885a09c8b26dc2b889a89c87213436b8e41867238fe18083629c7b122471dc1590ad938e617f8b789ae30fec6b88d949c6f38b428a4e35831e1452719c4430ad938c610285c89c5f0e246ca4e2d82c602ac06a4e2b82c612ea714c7450eed389e5698dd09c4b01141fd8d7107f934a601c80331a5222b2711c5cd15bd388630e86949c3f0c2c6564e1d8c3a16925a5c30b1695386e19c8daa9c3308642fc4e17860e0d8a70ac8db0022005400987ca9947148c6514e1382ee028c09c4e1182fe14dc4e64e0f942e0a6a706c74d1c172c8c1fb4e0980262032703c74505c9381633e88c89c0734ac0614e01899e131c05280f09bff272c3484dfd813a127426546f7890615b2011c02300421bdc0884dfb928624546b1897a9bf30eb42594df785320c246fac1c913e537ce24e80a3099537c61d384b297db2b4c5f684b69ac713ac6b14def8fde1bea6f6c467098d2c062a48ad5160137ae31f89349bd318e449b4de7834e24326f2c3bb07ed378e1818dbc9bc307546de4ddf8aea15cc3604ddd8a7236926edc495092e1b026ecc74f158e1d3459180bd008a0e54596856b07f9375e69c83e5145d37560e082389ba71b140bb871f027137463aa884505761a7c54ac0dd1529373e39782109b570c046d54dcd8b9620bc4da4dcb8922265a6e4c33312a52e2e4098b8a9b8f13a41ef84da9b8b080c1f38d989b87023410b4dc184ca08426dfc3770ec936f66be89cc8e170aec658870b01e536ee1c485a49b7302e42574db791be235c59888ee9b6b0e542ca473f82721cfc11248899102187431c88889b6718e44d34db18ae226426d7c4e7083536b624a857d0e4536ae05e83631b532b5c14d4da7845a17e26d2c4910995368e1808da1833e0d9a6cfc4910e4536761858d9b817e0a6a6ccc015002200fa220c5e7088217ba6a9c5a30b3e06ec6a94d978e3a1cec11282e7013e04e26cac04507f9364e30984870cd136460eb8a8e9b1f2b3c6c6c1d70b29362e0298d898f9214aa6c3c0c30e021bc26c2c47518a1360e0f98bb89b0315ec4e74d7f8e8621326bec5250a421b0a255c673095616426bdc1c903a62dca6bcc495092e27da6bbc52d01ba28c26bac6010f5d35ce25086c49ae30dc41e94d6f891218e43344d6d91f223043714d6b83ae359a6b4cb5d05b6249416989529acf2b3c569859117a20a726b2c4e51ac703ec26c4d618afa357e24f87649abb07c40f689ce9ab71bb43c34d5989ca12ca6abc1c7168135562d1859f1aa7095c0f143098612074c14c4d518f1e1e1a6a7c48912e535162448d449a9b0e240e385a29a9712445fb4d498dae21326a3c577183135162e585d112e1350e1a282ba9a8315dc3248d3f8eca211434d4d3d8dfa030a69dc47b07d134e62e585c09a6f1ebc4bc44bd819e12f269ac3a7070d34ce30486c29a6315c43b24d2f81861b1c381424b83aa0c0c10e824a9a5b04d44f94d2b8e021b92694c48907f5349e048808f0ad923ce47980150022004c3c24d25873600243c64d238ade15c44c08653130534862b785711336194c4ce4d1f8d8a1c7a125c60f049534762b785751a2d1c2e38586f084130a2c1044d1b99ba34663b288449a2f00e423083d11a2b00243ca4d138a422cfa3d2c6c50f493446498852f125d343e24c84ca9a1b0c044464d0b9a1614cc29c898a9a17265c29789a29a1312e41c084da9a0f155c2ac801488df11bc23c84189a0b121c24286e29a07258419982e49a03039c2674cff8a3a268a67ec2010b9133ee043847519f317fc128823899ef01f4040855c99eb010401e84da99e711bc2464cf188f20fba38bc5770e2d33be28e899c99c7338c676c3390d3d339e67389bb0c1626b2675c6370bc933a60c7814a99cf26ec66f89ac8da31b4447b4ce598aa182c2c64ce3962a24fa670c7db0f56337e2b8858c98cf00b46334cdd868a1a7a61ec48918792f8e4d689b517c6254a66dc55b08fa158404181930cca16ec26d4cd988fa19942afc0830ac5156e2af80850ab5335e040807d0ac533560c9810299a7064c08341e585620a140f24cd18126012a667c6050c22269a666c14b0a29270e1d38433097617dc12885150c3e270a665c51d1331332648c80e7128d2bb600d81c5086a17fa469c51d0f09233e1c183a3115d232e2e185c9080e176a451c30d0c22228c463caed0d21230e149803d007e0b3245fc063029522ee016802b056122de020803f0b9122ce26282bc915f17dc128863291571694418c1bd1061229e48682d3124d228e0eb8a3a913f2524169891a913710cc21583b30965226627688918b9e1a2a446c1d7053121f64a0828b051a1f5a42ec3a710ab10cc1c3485189da20de2e8868a84a317dc12885fe906309340f1482f8666209e0f9881f85722b041b2481d83e608543f1804690370754519401d90f2007240cc8751031205e4348816902b224440a480d911a2032400c89510011f6e44487da8faf21c43eb47cb90ca1f2a3e2c8610f891f0644287c08f5722043d547a990da1ea23c2c87d0f09022642e80888f0721743c1478190b6) (q (ReplayFast.packedGroup 6 0x75c77c4f018e0e163277fc0ad051e010277ec66b1d7f2b3c40343178ae23afc5fc41a1862e06841b64efb85763ba419e86ec9df31d2c14c4ef799262cca77ac43f07313bc675f858c9ae315d439149f183a227c260fc5750ec90fce308856f0c7e0fcc77785b28983202433543f38c7e307c34d856f0c2200e41f984651ae220243f08bb1146616345788ae506e23bc43c883cf09821c8a778c447035e1e243608399092e1c8a0bfc03902fd35c631f8c1f0d3618442b28668983f18fc4248c051ae10fce31f856f0c22307c34d884710921f8460283f30b19307e1e283bb0c7e14b47788ebb11da20243f08abf183e23a433c89011de7138c26b4ef18c7e184433580390c7e15bc3088809100e20143f08a9f14d228cc2c68af10d221a74122839302be3bc40bfc6c302fd3bc631f861104c62b94777c7e90cd53bb62ab865d0d593bae0c5810082ff11940bf89cc9dd30aec13182bc9dcf02dc14d49fb8aee27ea772c3a91d053b8e009801500793b8624d86c09dbf136c23c8b049dbb11ec5824edb853a29c452c4ed9812202341fe88e49daf0e247424ed5817a383a769c1b1048608925fac64507822fd2768c1130e321f0a767c6110ce11d0e3a1883e9d9b19ec52b82149d9704d409880c29d9315c43914ec788020e041d94ec5870a11cc1f44ec397621ef47544bf983ae2fe253bca77095d3b0634d87b30c7e26ba579cb6115e61eca75fca070df53af60eb82129d7702443374347868e191c34e4aa38c4e2a8a75ccdc303ae23d21c8c39107ed3ade57589809d6b00e401a84cc9d671bb4758c6db008d3abe2bb87649d5b27e459f4eab872e184c6c64ea9878a3a9e2d98673098d36866d089cc9d4b2f5c4534ea38a52149c59f4e958c2e1a426b8c6110cd5229e025893d05be24ec35c83391d2a14b4299853f0a7a14e4498892f114e24ac2448d711d43302434e4d71891224bc46c88a1127a18d432386390c7e1b3449b87950a1e10c42198d71121a358c275835909b202c407c87cb1c2a07140e1827b0bf2094c13f4d719d3601143bc8c371ae1229e27384d707760f7c49a863f0d3a211c4268bb10dae2bac2dc8e9b126607cc48688a7106d3a5619c869f109a1b5c4248c0511b22284431836506d60c14181819f1d2a12243d7866f0c0218d432386390c7e191449b8935139a17e436188310c2624cc2e585a09d2b0ce434f884d0dae0dac0cf836506060c1474d890d109230144238af511b22284431892b1d2a19bc2438d050d861b74023821503de07c4453889112693a5646c88a110c6191c3228e95139a39ac4998e9f8d863a7630986709d37069c1b54e998c2a19aa74bc57b03da16d274ac6350c7218fc49b89350c3a1734723ce470bf13a361c1844f076539762888dcd9c5a12ea6b4c5cd15dd012e0258bd78d1a1ada500c4ed1401012e0bc890911a2224c4e086b90602012c6e689ad03ae34343a68ad3180a2aa43bb821704220b6c5ae836d1ad20d94021826312a624940cc81a50ad22f5c33889970c2618543618e109b9b012c1808dcd15a61ddc63f4dcd86020a640e3829b016a0c24025890911a2224c72e89891b3a2cd405c892518fe1de43ba8c371d2a3a344dd861d0b421a146e685d112a6334407d84eb024d3a3614d80b91b3a0c247464e959126242446889971d1a26ec30e85a10b4a17442e5838912f2300c4da4e6d878a0fda63fc56706d9012e180804b135a075c686874d0e8e2b4c5038aa915761ddc10b821105b62d741b68d6906ca010c0f48953124a06641988bd7059a265c06e8da50996262433984f10b221c1e1c484b280970c04736898900961d343a38ad3180a2aec3bb82db16ba0db46b48953124a066441b8cd112f21224337863517ae265c24884c707760f1469c89b480970c0414c81c7053602d47368989166a249438389bb0c3a168434186850ba2012c66889790efa04ac24487d518fd1c1e180829b09520c0414c81c9053602e405a8b35124a3674184890911a2224c2908e8d167e37dc3ba857d05b60db40258765033e13cc27587bb12f21c1c4cb404b92162d741b68d69124a0664095883700953a4e0d380c29cdb0c04749874715a62aec3bb82db16ba0db46b48953124a066427888370d1633444bc85cb025226d406e80fb1cda265a749c301053602d472e4e918dae1f62747ce6907ed397625d84b709e224945ae8779186e3972224c487089219a26ddc1c71b753a362548e8d0afe204a746c52109521b94409857d0d893a2e05a84b69d1302d47074e01877a39ba383c70713ee0ef47004e87875a3a0a742c0b509753a0e27084b29d0302740794e5d87120eb472e89789cff071c5054e7d89ca12da73dcddf0b1d20de27988369cf3112c3344e7780ce39d622785149ce716842d285d1076139c636b8e169cdf126c2634e6d878a133a735c0911a0939a655d87969ccf172c3454e6585a61cc26cbc491098d0e2e022838a87a7173c56f417987a60ce418083650ef21ddc3ba874b0e8a29a414d829906120b9434f869d1572054c0e481790a66191c31c88b911e2365c4e643d39cca0f4a5ebc0fb09d604a2448c4f311211cfe07d84eb17ad0f4e27f8ced0a7e0ce4180869d06ca191c31c87790eee1d2c3a2830905360a6417282e3013e054c0e4873e871736541fd838b07a5275627389d49ccb) (ReplayFast.packedGroup 6 0x17633d805b90262082014c1f3003f2ab433d400f8a5a1ab2006c3371b45002e442882315a6002c007800d0052205c144886d05021f2c62688751b3a318c02e805b064e2de4442882d0dae20a4602882315a6002c007800d0052205c144886d05021f2c429801f1cc20c243388335066e39aa051ccb10cdd00be0af802d82b20d9a014c02f001e00340058885104227ac01682bb01ba0ae40148853003e028c24487d703de0e2c73580ef01c6007443086d989d213621c5c02d001e00340058885105a1b5c0d28367060a0c4479540a3805a221441686d710523014631867100bf38e41b2402f805a221441686d701460d92016c00d0016003c19f889500520cc419987a905061f2c19e833b0d5a18d44428829180a208c5698acf104200bc0168c4d10ea0e2c242805f11021694300866a87170cfc44a802906621ab431a88850547301c414405f90b6214c4e686ed0dd6216c429801f00be377c30a861310262cfc6ed80bf0113074414e405f8dd6214c00f8ddf1026163c0e88dda805300a444a852d0db22212014c00f001a002c017802d011218042d288810c0600a43ed402b85de08e2014cb1905fe0acc007800d0016016c015802900be1a9479285f90bee0bbc23a843510da0a4c2aa854f06660a8c083838b0246218258cc69518c50226007800d001602242928b18811322144148c05105a1b5c0448671014621e62b5836c8147003c006800b06060c3c7954089801e003400580a3189a1e1443a854f0112124443c4edb996219aa051c00f001a002c28c8b188113003c006800b014620344428821157614b442d8853003e15542a9854f011221e412e84cb098e03bc6828f0508ce27346268d7d10e9318e005800f001a3cda5fac54917e921c618386908dd7003c006800b01462034340882315a61bac40b82810f960a24436802f00560c0414d80b90976206241ac30d10691bae007800d00161bac07680df003a2184438881909ca318a438c00f001a002c37580df10c203b400e809d014a0374017805f005a3b6c4428895104629d425785190a461e1440a854f09b2137c28784e908e610dc43883951c3a2202793c0b905351bae6268875092e003c006800b110a20844f582bb157620ac76d88951e4e132c00e85190f0a153c288812d06661bac3d480b91e7d3c9e442882113d60aec62688751db62254198852d0d5a18d4007800d0016028c40685190a4615943c288151e0a180434a8333143a1ea276dc69701461ae2624c1d91891397e13282470dc5389e40b833905121ea2657c2350bf12c66626881891770cfc15c4889895a0a72442c00f001a002c051867d101921a60eb8b6290cb06540c782fc8e1703740cc81228717003c006800b014620340d3834786ce0cb6592877881472224432828110d22c6445d828300b6017419686af112a21b419982ff1e5e3c9c43a84bf10b6214c1b2882f0ef21ddc3ba88850eae30dc3a28a6905760b944ed8ab9195e0d1c06e80a30e161bc451e879310e212241c54c678f3e1df258cc6870d0a3cbc793887518ce22044448865050221a4141886d0666003c006800b05aa1f1472f88711d36122402283950ef2229e61b83fc91133cbc444886109d62c643428e5f114e21c258cc05b005600a4095812701f206a2453cf2f1e4e21d4005800d001e3cd440a848907e2222443084eb0d5e225425f885b10a6319c345888105a621a40eb833f114e02e405f8e2705320c3c58c87dd0fce2b3c4f586d7100e0aec1b5866f02e219143854b1983ae216c429801f1d563d2c51a4a958ae615d44fb48a783ae2c647a948899e5e3c9c43a8edb1112139c341887118ce0e5444048898016003400788890fae397c7978f2710ea02f4005800d001e3cd440a86af052a17442e788810f82075c14e88a70e9a1ea45548289042207cc43448899db6002c006800f1e6a20547978f2710ea069c05e86af112a017c01683950912220454a8e73101e180444486689db7002c006800f1e6a20547978f2710ea069c05e86af112a00bc02f802d1db621c42448f55110239cc2d1860111121a0c3348a95101d3d567978f2710ea02f476d88711bb3075c6ec829c952b2b1c3ea810f152a15b276dc00f001a002c2738e5f0ba2173c44087c103ae3b6a7a9c8711ea3075c1ca8a35053a19cc53b4f4f83e608427a6c6111e113cd67978f271e693d2e2b9857513e53d26189829a9e8f30143d748c7918e0a6a7a2c8390d213d0e0eb8f419df21de41b24e5f805e00a402f84171cbe106a79fc28310c93cf635788149e77173c1f44f39872e0e3c4f94f2f801600340078f2f1e6f20546268f358a4621d2797c6af112a21e462688751e5e21a4248853917e6218402d802b0052003c006800b0a321e147988f3502461a1c0924f3599a6041c799c18b0a213cc60d481831e4a1442797c6af112a003c006800b05020a243e5817910d93cb623a85149e572194794c2830f513c9e2718c629e4b06240d44f238a72338a5cdc1d917353c86310861f00cd3c7e2668f1d982a16da78dc73307f53c660f983c5008a2d5c3df8aa9042939a61e2804516ae39a41fd4f1787960f344e74f1586460c940334f138eba19d2788c32100cd3c3e0a185149e1b0e041f74f0b8a6e3402784c31318bd3c1e183882e9e0b329c334425f84be06d41114f038626)))) (q (q (ReplayFast.packedGroup 6 0x111c6c580e702a2205c14080d49e23002c61287ab0d421804020803b0f0612dc259838908ae0ecc78889e10fb6351c20c8f29101a3ed65318b609e53002c67a801d00fa00f401d86af0d0a06a440081291f5e14e477b8f2901a93c4635084b3184a0e2425b87ab0c02033c06987c50f9636343f38a070dae20a433c880d0d5e20047da8e9a9a8f002c040827c984b002c350803f0082020430e86270fb610dc788880d142e395400e87d7184a12cc7de85970a1e17143c287c1093214bc31b8d46984b002c788880d1caa1f5c50b801d0d4218743ed8783154600fc02084891f7612ec1c485970b8a1f045a7c577078a2d3c6124fbb8962034c7d8c6831aa93c4600580810d42187431384370f062a8c01e80411e223ef47d88a41075a3eec25d4fbd80160204350861d0c4e10dc3c18aa319ea12dc7ddc1630a2a33da7d8c00b0fae1a8430e87db0c0200fc0208679105230147d884bb0b2e17143e08fb38c6e27b27d8c00b0d4219e441587d50cee1e0c55180cf1f6213ea788c00b0d42189c040861d086e1f6c3c18aa3007e00f402084df0a1e00743c284991e221f5c33c88290fde2c2c3e085c50b2e3eca788c00b008200ec04083ad04fa105433c85cd10463abc3e04d8f801600f402084df003a1a8430080810f06160c6c784990f0a14442878451086e27840b184bb096e0ecc5318b189b1f002c2c186a10f06363c33c88231e22278431183b31f6712ec259800b007a010426f8677019e13ea7b0c5430d353c4669887da9b1f363c3ed8e778ae2017272dc4ef01a9363e350860110ea1f2c72d84b3071219f46c788229cb71a8443a87cb0c0219e44118acf15a62c6425d80b51f492c66005803f00820e24206858d0b8a2c6250bc00b1f751a86005803d00821a5472d8785142e1abc4008fbd1f5e3ed426f85330d420074423884b09321ef43ea8f110fae39dc2634f11801620043c184ed096e12cc0b582ab0752019c3e5831f02f21ea273bc00b007e00f4020803b078a12243e0856d0b8a06640d386830d0a04a43e24a178016203434a867910462b4c17f8783159e285c25d838900fe00ac0408e5b1f7217f43ed8b610f563ecc3e5829910561f547d8801d0f0a1264410881303660a6c1d687d7157600c43c087731f1214bc2638e771c7a146c1de82411ec139de0058695101a285c25d867910462b3c1c4807f0056020472d8fb90bfa1f6c5b087ab075e1e0c7888e769f73113c21a4e779cb61e143d4880d0d2a19e44118a1710561f547d8801d0a5e126428f88211576131c7c48ad309760bfc3c180310f021dcc7d983ad0f961f5c28d83bd053602746fb402b849e00aa50bca171f7d396e005807d0d2a3ee43c18fbd0d5e1a94354880d116e19e44118ad31f7e12ec25b8e771f863c54192844f1cb539de005831f05e20c8473b4fc38016203433c882315a60bfc3e58299038e31c446182dd09de0ecc7e0c5d90b413efe17f80b505560a6c3e54fbd801601f404086b90ac63eee2718cf49f73144450e8fb782ca052a7dac33f1c4d2a1e543880c9f67002c34a8f1505560ebc25d4fb1801600f402084df164e290429687c5173a1f5a126c24d04713ebe0058fae9f5b194c2e44875801621d4406861d0f56188c300828305021ea440b8fad10020d1433d882114d21a747d7c6350c7e22dc3e04fad80160a0440b82830f5201f403f808100621e043b98357066619ec4118821159e27ac55d82b91eea18d467c88b70d5a10d43e0852d0a9e15bc32085b1003a1634263837517dd21d635788010502205c43a82a705aa1f14005868719ea12dc00e88191cf714e42488bf290eb002c4008281102e0cfc312878313c20c9430e87ab0c0200c43c0877303ca02d406687c5034e3a6c3bc877b0eea1f843898757180a29a408781151db621d415c8ab901be27341068e7a9f57152c1a186a293e30e5c1c789f09f53291c1e584250de911962668465099537060f88dc10b693e9e0ea81cb13e53e960eb829c9f47039c0874a81950212ba7a8c49114f702f453d44ab950612ac3b24caf8cae32ba30cc619062a1a4253dc39514f63d427d0c63503d2170a7cfc3c51f3b126429784c68edb1db41a5418182660cdc0c04f9b83aa08427ccc30118bd3e5e3de8ddc9f2312647c84f958c921a727c9c48108293e462a184ca9f1f0e546ca4f8d86820d0c3714f8b8a861a7a7c4c4990a5e132a7c3c4910ec93e1624884cc9f07143c23e85f69f0319642a986ac9eff069c05e810e9efb1fa43374f7b8c6e3de61898c7c9eef2a7c3bb4f758d023dce4148f71980a19aa7b7c5a51edb18047b5c6811e8e20a27b4c6370cd53d9e13183649ecb06bc14c4f63892e1d927b0c09d13e53d7e34381229bb303746ec4f5d83de0ae27adc30f06c932b61888cac9eb30c440d283469eaf19f44168f558dae0d927a9c4e509713cfe06e8f3785b2048a79ac4890cdd0d7e13c835e9e5f0cfc42686d71e570c4c1b24e95867a03bc15d4df583a637d26cdc3111b35376e2a483c1098d37660cc8124968f0ccc5a34c638c721a72626c185020d2c662b787c0955b14bc3f14a9b817a376244ac3c5193d22164f587cc9103081c2e4431986323a5243ac34901c60aea436c67d171a13323b4c6cb0ed1218615d8a9b0535216e1b9842290a71d7415e46eb81de132a1c5c9eb0579) (q (ReplayFast.packedGroup 6 0x213a5c1cbaf121607a403c807700f601648288de10eb61d74393882d0cf6240c5e285cf11de170c2e28f890ca60eec1ec88f31a0210dc5c15051975e242c0f480e711de0f7c5e285c9120618d4329867b11fe20a47b8c6031ee12f362e4865311fe1e745e68fb49fdb0e2420d4de1975e242c0f48ee905763fb419888eb20a2240c829867b105220846028abb1bc223bc1ef85c90c6a194c47f90558c0619aa6f0c897011621642488da508ca14ec6f0505191d62ebc4858bc50b9e23bc2e185c50922194c1dd88ff099a15c43b287ba9fdb2ebc48582bb06623fb4481867b10422aec828867b10462b3c47f879d0e0e3ed27f6cbaf1216026404984ed0b9e106c2e186af0712194c48388ff0c2215c42c68ebf1fd9414e5d7890b0cf6208455d86cf11fe414632986ad0b9214b41dd83df1a0223ba827c0dd01ce294c477504d80320352825cbb30d45412620c8381076d411e02281a7091215b43e887d315ea30dc60282171b2a162c3d7504586862b8a820c24906d91bde29e86f6a07f14fc1a1869ea07b1b0c80fc6dd008d2cc6598807900ee015403d8289051a0a044718e1501aa0ce46d58c6111d540462b785b497d314cc34d4baf975e1a5c14482811d4a238a5d7c8df17d231dc47d8baf120619ec4108a692021330e30a8b3e98ef0cfc2b781f30fda16d25d7cbe911be0cfc5d7877b0eea3014534866f0d46122429c88e7178a23ba5d7cbe9175e237c19f836505fe1a543008cc297d318fc47d8baf11be407c4238abf0cf6240c42686d7109230143de87e1067e225c04588590c8a191c02f8e9b005e0dac1b286710f5e235c0cf84870ad239ac47386ed048a0c3c5e284f30f0e31dc46d8be911dd407e46f807900ee01ec81c88f3207a15c458a88ff0a5a407a81ec63f11f6237c31a903f0c7223fc81e8baf00f21a5c03b807b1c2a3a940eb88e32082410e2fc82ef0d29410603c86010b1e3fbc56785c3100e173c5d1503f9206237c5d7807900ee01ec81e8e1503ae21a471c8a8ea07b01dc03c807b207240f44794baf920e184446f833f175e23fc72cc63919852ebe03b807900f6237c483851d11e640fc19f8cc30c6a2ebc2fc84332076410472c8b14a08321244268c050dae19c42b5836a9987330c335503f8b06015c02c8632a07b2c542969022a07701dc02a903b002e08dc0a5503b80f2015c3c18149047140e62998b14a06f0e141f5503584ca2732467c3a7119d210e1e28842a06719942fc4f2f9e5e2c52818c0950126015409581290152036a817c2d30d152fa6248809501260b545f4812884130824166502d81ba0492815c6010bed40a602c86350c7223fc5d785f9086620c4739454b81ca152c2654ded88d237b2813c045042d40961c48b20a04714441418c288427071c109502188662db280fc5110a1e10cc80ec0b31852406e1478782a0330cfc50250178866143a80ac2390bfd404e2ed85c0a023294446f500f817a235a806c2ff06d1402e30a8d7ca01302bc28850078912239a533ca671615401653385b2a00723bc03c807700f6153c7fe50018a3223ca7ffc52d0a5e3f8a7fec51d11e53fee17f82a09ff30f1461e4ff79eee0d9a7fac6af0dc13fce0a485149fe312241ca86691d7e16327f7c1c3040d3fb631a86530cd6181447f4feb83d622ea559ca6915653fa61f485c09fcf32542634fe5825604a405481069fc7143c4794fe18c0617927efc93f12ce30cc4b04fdd86660b6c7edce2905c53f6611b85fc9faf1b344014fd5851e0a4440b4ea7946e2aec7534fd385aa01227e8c14302d93f3e3018b3a9f9b25241f9894a9f9715447e4c1450a213f1e27184b29ae7127c6b94fc587b217127e1c8df0026004400a88169f7f064c0804fbd92ca31944a84027804e00942ca45878b0e0a62796cf2d0a213eee46b8013002a00443e24fb382d60352794c637126d3c8673089589e2b3bfc15c82bb03e6039c48e4f11926a249c41789289dff280c4c74ee397220d9a737c3711cdd37161c484a51d0a0dc4340882b158e069c44b8859021e045407083f5088e0e643c381cb13ed36661c484bb016a045474183f511cd363e3008d478d2a0bfc1b6400b80163c5267bc00b1dc52a8e0058aa299eb002c7904cd780163bfa64dc00b1b8930960058d9880ff002c03f4b198016335a03ec00b00f900f6005803c9187002c46140818016020201fc00b007d2b160058cf48083002c02048b7801622da4ffc00b13fd019e00580668ddf002c37749e1801627824fec00b13f91a863b2852906ea149c2918c9a8ba7002c61287ab0082174c7888ac509da20343508601007619e44118acf1632105422a8d46958b002c01f80410ba617143e08f11184a1eac3eb8cf7101a285c27886af003a1f1440083c50912069c29c8aeb158a15b267bc00b0d42309460e84bb007e01042e985c50f821eac300867910462b3c67b80d3179e1f2a67bc00b007e01042e985c50f8219e44148c050fae1a84300878313c23ecc3ed45d39e221a0c2e94c1d88ae0eca2e9c00b101a30943508601007e00f402086791052301467b801d14821f5c2e98489183a172267bc00b1e22203461287ab0d42363c33c882d0dae20ac5638823159e180434684a50f021dcc25f8cf719ae13fc35288b70f82174c2b78a3309de10342c687c50976069c05a8b55021e) (ReplayFast.packedGroup 6 0x20d470a4b83822223dc346805700b22e8c5c1884f0516308c14083a70a2a078c21986310b492e8e34681a112062ebc4858ba3022223dc02b80590c6a194c3188d69200e3c125d1c079022223dc7f781a1120619ec4148c050b8617345d148db91c630a418685152042236a5d7c1a10d2e393a429c8530fe51e760f9804515ea08520d0c11111ee302c473879d11ae011404588590912069c3388809101e204457a8c370faa1b5c10a82171b2a0fec2b6836d06d606841318245088e05fa59ccc371c5e3f1a3cec07b00f201dc5f58e15022223dc60588e709a712243388b39100d0b3e602867082231e7408882ab059e180434a8611120d0b3e269879d0506238c46f8baf12160b3c3578907060e21c47bb82da96f70e1467c41118222235c167879d05aa0a1c2698095012601dc091812b09d6041a3cecbaf12160b3c35789070c2201ec03c8077171a3852269c07900ee01ec1408e1520a21d2c41c82cf175e242c35789d9120d0b3e26988df059e240c33c88211576208c567811111ae0254049807900ee01ec5bd81230256037407d879d11de3e24479884f18462ad25bdc90300f601e403b8de11c2a134c46f867910462b4c05a828916f60a6a6f0cb6709a7378419988e309a60a0c46d44d3975e242c6f0833311c6240c15982cf0cf220a4554882315a62b3c08888d7012a024c03b81d717f2084414e88ff03d207cc05a88fb024604ac32985c90522134c0834de18d76240c33c882d0dae0d9417f836b1052301434a86010ad619c2682c31d0d290b3e48186bb0cf220844f5882315a6378447182cf11be0ccc15c88df105a1b5c4148c05112e022c42c82db03de0bfc1818305169a1a546828c40859f044446b807900ee01ec1678d0d1c2937866f0828911bd378616f8903175e1aec33c882d0dae20a45548c050b06044444b808b00ae01646f088db063a1a54300862f0ce219ac3d785dd08be121c5a68f451d0a1bb40f986db008e08527a2c6bb105a1b5c4148aa90d1a022c42c833b03de0d940178f9b0ed31da418d4de185660a5416c43c9879216ca6e2ce6b0ce1366627784b6979b034425d4bbf846e17e25d0c0dd14b92e361898f031e892cee5c68f88822304445038829175e242c59d86af177d2cee0888a07107601e403b807b120e184459d89d91c292e0e03c807700f63ff259dc1a705060a0447188df060e0ccc7fb86908da70fbc2094111822223ec3698907156e075c46d82810506237c78388e28da72ebc4858ba10da6044447d8679105a1b5c4158ac710521fbc2b781a71b1e28cc2c68389167616dc25d80b5041a045259dc1a71b8a366447746d38cf21b4c31a882d0dae3dd4300869505fe2d72369c8eb022223ec33b85830ade026404986d3179a2e0c2c6838916752f3633c88291646239c2448f8e9707044433b85830132024c300860311fe17dc1958b3b8baa1052369c8eb022223ec33c8821157620a43f78baf121615bc03c807700f601641dd85b30c6e23fc27c86d307ae1b4470a8b3b0c0217e42fb84350a9e40ea59dc111179e23ea369c8fb0ade01ec473903720562cea368c3d716d913e64778491077601e403b807b11de0fbc0d1c4c7070a3ffa088c1a311ce2e0c46d86d3120613e433d8823159e1b445e686d31206068c47384f90cf620844f5811107be16fc4778de116a2237a5e6c5c900f20a047f746d18b7a16ec5e644f98da6240c36881a311ce2ebc48581090b06026404984f90ca623fc33d8823159e1e747f68b608da7068c47386d1175e242c7fa86530da53fd60d188e71706236c2e785c107b22db25c1cbaf12162e0c48186d11fea23aa80ec7e70e6e08425c1c11103ae19ec41489e79552084227cc099012601642e08adf07b213e41db841a8da7160c04c809300b22f142e788ef0da6412420d46d18346239c03c807700f62e0c481901d11fe279c6f082030da238545b5ca6317f11b462c18b6b073e1b424f3cb831206068c473811113cd40765d7890b0ca6068c473810900f2015480e801900360e7c1ec84bb0b9203541408206a03b2e0c48181a311ce044442789e791be413c4f382bc9707068c4738583175e242c04c809300f2015c02c85cf09da106c20c86af073e18cc5c186530bf2170c6ea8cd7096d2e0e5d7890b0346239c2e784ed0d5e241c04c809308360e7c03c807700f6314428e88f3203a14520d1c11103451b4625986d10975068e0d38489011621640229047042a1cd45548af5158e1e7c3bd8809022a36541fd8b5d1d3619c4337815b07260924133817e822307a408885c31706160c0d185daa07740ec2884fd78aea06bc2c74e85912e022c3cdcfd70ca1068e0d1880917062e8c5d7890b0c221f7a0d1cb8311ce12240f481110b920eec3cd4111975e242c0d188df1706239c31a865311fe12243018669101201142b884890fc21c4c61b8abf1f9e365433d88eb0712240c7e388ef01ce3a1408841a39706239c5d7890b034e011482986350ca623fc24485710cde20243f0871315ea3f3c08a821711d602d40d184b6a0a72e0c4739053120601145d7890b03d217241dd848907f630dc35788091d9e241a829c68110462b4c828c07900ee01ec14082891c2a34344714b8383d22e0c46f8de1a0a2240c33d8823159e37845e6cbaf121602640498bcca0a3173c2e28de187b2))) (q (q (ReplayFast.packedGroup 6 0x24c248867d10422aec3a484150776393c2634749822223dc02c874911cd238e37089030502237c08888f700b2239c35ec5cd0d0223ec414882d180a1b5c09186bd0d291e0e14088df0dc2240c33e882d0dae2e8c14188e283430684300805911ce044447b859f0a460eb447546e18502044447b805911ce302c475878311de2dc441b88d716da1b825b8c8ef05aa235c08888f700b2239c2e88b6d120e068430082a50b412db608888f700b2239c60588eb11be236e73d8c448f07044447b805911ce174404c809309ce106c3a4c3a116d9048e3008c23183619aa051cb910531016608888f7024601641d380a311b6015c02a87490d2a1ae45b885cb0b422db40df832705221e0a5b8c0a3121623ec31f807b07e2048c582811111ee236c3a480590d721a541d3848907122e9447784e316e231825d2c539078a0fdc753879696e3015c02a84db16da02a480d83268e93028c35b4059824601641f883b10706006447588db00f201dc03d851911e62dc447f8e2f120e1a5403b80550e9214525b8c07700f201ec09188eb11b601641f883b107061464479801b00ae17f411c82fb0a29028e05189030d5e241c5b8811111ee048c1d388db0146240c357890717fe23fc64a88fb00f60fc45828489071201e403b8b6d109e385446f8313174a33e473688ee99f301ec02c84e318c2135c056854f0f061a945764ba5822223dc3cc87a115a61cdc14c829b038e02d42d084b709e22e92051c11111ee048c6d183a719f2015c02a8b6d01460a3c1934da391b62ffc47f8cf902460fc403c80590762006c1c1802b0bf933e646d8bff11fe325433b83f1022223dc67c81bf1f8133e646d80a311d61a5437040a38246044447b83a70f06026c46d8bff11fe325447d807b07e2048c58284890712225c045807900ee015c42c805916da213c14880b11c2a237c47182390cfa0ccc2fe85f91052208441684350c6a301459187ef13d61b5c52e80a307ee32346d18f1711dd3256091807900ae194c4e48de10bf12ffe46d8e2f120e1a5471789070d5e240c7b586070c12122417f8897011621643408829105a301436b866f06da18f431d8b5b833e2d6a46dc48902460e2408888f71846165c47f88db120619e44148cf9164618d431b83f7192a23ea46dcc2311fe015c02c86310c02122409183f1022223dc03c807b0d5e198c5ff805700b2308c31886af1216044447b8123074e308c47f85970c02213c46f88db162a35be4248c051add2ffe1d8838117fd38be30281a09bc307143c1829104712ffe69c8bff11f533e630081a389123c12091c123022223dc2cf860103463dac48141a3822223dc091859f0912015c02c8c230c6223fc30081a311f61abc5ffc5770c6e01e403b807b121619a440388050fee29a42f287b3083a14b42998fe28347048c0d1805700b2044447b859f184618c42d1807900f635540dd8bff0b85068e08888f70246167c30085a3038e068c47787af10122bd481388d717bf13ac5d5c2d50d15068e091811111ee015c02c859f0c02308c47f86310912068c3578bde8347044447b81230b3e12245d588fb07e233e40d14bdf921618e45ef8b5299f3044447b85a309760ab40df8d548347240c30084bf00f201dc03d88eb092219e44148821180a2aec33486350b820eec0d183e89757048c08888f71c5e167a592c4891bc1048e08888f7164a23bc09189030b9623ec1e28bab1c5e16940ef8e4f19f2131c24888eb1b6f0ab425d4cf980f2015c3df8abb0fde33e46db4e4f80f201dc03d852d0a5e408c4794e2f8912180461188ff1bc32c2c5d88b649757048c4818b2511de044447b85cb11f630b4485805700b22eac2d28c230d5e18c26dbc489100a2c2c47f8a8b0bf130b61e284890a7218fc5f5cea7100a19ba091cb2517d6048c6164cf9850608e2091c48907e2015c03d812303c619f400d81bb10520fa460285c9151718d4337412391de025404980770cf220844f5828111be0a0c14382ad054a238c083812306662a2a616c1111ede23da611c11111ee180430e8c2297d719dc1f885d897132eac2d24b679cfe12ea592c11111ee015c2448b251206172c47d8b890ef220245b386710cde180431a863713fe169447f81bd0bf12d9e47d8b671f8e23ac2448beb11ae225c0458859034e19c43378b4d20821904614c6431b792fae08888f7012a024c16a84eb025619c430082ad0b492e265928903022223dc2e58fc717121d5c57a8b67022223dc5f58ba591ae01145d24beb822223dc2e588fb03e6025404982d509d604a406e82bc97131d5c38988eb11f612fc1f880950126015403d8b8903e61e7415e88d701ba13ac09280db09b600641f54b8980f601e403b8e151b6e02f45c44b25964a2faa611c1a1120d2fae5f08601022223dc61686950b4a071c17f807900ee01ec1548a8f1c292f8640487ae975f20a4554808b10b219c43d78217088640f20d0c1a116e12e8e18382da97070c3434848db8a5a14e44778c6109c61a2c5f08a309167091410841a18342240c5c188fb1746237c33d882113d620a43f78823153e07cc03c807700f61a4428e88f305720cc446d88ff0aee1c5c75785b50b6e242c459863520061ab246dc8db022223dc02b8291051e0a0c3c181e3074e21742d184b3080e17625d1c07900ee01ec144828111c6) (ReplayFast.packedGroup 6 0x1704717c277040d37be74784cc9bc32414466888f03e6378414189649bc315bc5a68365005e0ae41818759180a1fbc2db85b508ce190c7358e9f1399375e31f904b15c9375619f86a29b6f17f42fb82730471368e02a8013002200543d44d7b86662fba6b6c6ff0e11357613882389a3b1fbc424863f0f59345e29c8bf6982b0f145858c15099d33ee2398385086933e632f86ac9703062c5c04cf7832a3252672c5cd0b8532560c68510988b0f6c26b4b0789222c1a02dc57100b530ee24286688f4b08843d24c2b8aee1792612c14518470a2c03e4c1b9d4a24a2605c491092624bc2a789309803067c7354bff89ce02625f2c64918ed2f166768928975f25747a6895e9737075c4ae4b9792520c1c7884b898c2225725c0c0af02952dc6493890d12522db61998e1696cf25c4598c39518012ca602a801119ed2b662918980949b15bc2c649f19e5224d2485c839186e0fda235c50f089b11ac226827c920f0cac28749039bde2f52197c16b065d23fe2488ba70cea0f341e5875d17dd23ee24883c5072a12247478b3691ef039c05e81a7140a2da408748ef80aa004c00a8011102923ae20b841908a60eda473cf4d1319238e13b805691bf03fc26c405780aa015a35ec5cb0d79236e2ee8ce491af183c5cd489780aa058c03348598d2e3a92427c61118f91f7e0128fa68e9300944f846e180723c5a369c0371ab91af67118dd689f3220c6b6437d8ae23f821bcc3791a2d0b161be8d1c849b11f467d41bd8aee2e02091c5711f9d04461b98ef4814709bc6ea409988e640da015c1c5005502560de824c811702bc775407b80aa004c00880150f8101e6594807780aa004400a8013116d016602a8ad880af004c612405580b2239c08888f7011617442e6890311f619ec4148c051552048c02a88df03e608440e385a507120eb42068b6c80ab044447b805911ce022c2e889030b9a23ec03d807900ee1af470a867b10523014091882d0dae015446b8b5d05fe0c4c5cb4055822223dc02c88e70116174448185cd11f61af433d8829180a048c02b805511d60eb436980938b4a006c0f14055822223dc02c88e70116174448185cd11f61af433d8829180a048c02a840d1711015602a88ef094a044447b805911ce022c2e889030146242c35e867b10422aec4148c05012a024c8188099016a049406e82c51b4a003c31a81a18aca19ba04cc8ef0922044447b805911ce174448185cd0cf6208455d882314ea026404984af071213e42094055822223dc02c88e70116174448185cd11f61af433d8829180a048c41180950126015c02a86e101f613a44758125016a036c3a48017071227fa051c11111ee0164473808b0ba21a5c35c408b8116216448188e311ae068448580a3166223ba051c8970145068642c890303421f7a051c11111ee016447388591206302c475807b00f201dc35e8e150116238c46b80bd01461d1c42782a0912f12fc08888f70342241c42c890300f601e403b86bd00b2239c60588eb00ae015453486af12162f945a988ff0a3238844798a1d064d2166051808b00f601e403b86bd1c2a19f44118ad3168230ea427c08b00f601e403b86bd1c2a0c0461d40a3822223dc0e385a300b2239c04583a1109d022e0d0890700f601e403b86bd1c2a0164473811111ee025404988db1206293433e8823104220b453a8ad315761b5c5b388eb16e2042427488ef0922022c1c484af016a028c2d0860110b20a5c1b685671e7e369242cc07b00f201dc35e8e150cfa208c5698d9b1052301414c830f175d028e03d807900ee1af470a811111ee071c2ce80a2811701ec03c80770d7a385446f88db1206293433e882113d601644738b6711d62dc427488ef1d2a12444118ad3105a1b5c55d811111ee225c04c8093011621642d18415038e0eec14c84c7061e35f429b8567139a2ef619d836a96cf01ec03c80770d7a385446d89030cfa208c569805911ce044447b83ad16ce168a5b8c6bd11b6235c03d807900ee3854481867d10462b4c08888f7017a2ef40e385a307121d22526c8db022223dc02c88e7149a0264049841b07122db603d807900ee1af470a890311d619f441182d90e9240c480748db91be0164473811111ee02640498b6d038e168461188ff11b6235c279841907762dc447d81230fd22f525b8c11111ee237c5b681c70b42308c0d0890700f601e435786631fde170a46dc11111ee237c0d0890700b2239c60588eb16e2236c4774b718212044447b86bd00b2239c16b8bd896db044447b81a1120e01ec03c807700b2239c60588eb0a3223cc5b88847022223dc02c88e718161af45b688fb178a23bc357890b067e14e45a986a311fe308c8144b7180f601e403b86bd1c2a044447b805911ce302c475809501261d2c3ab829d177a02d446b84f3024a03743578c2b05752db60f982110d5e1cb448589eb1175238e02c88e7022223dc3c1c2d3106d1d265698a7500f601e403b86bd1c2a225c0458859095e14842928d7b05391b4e02c88e7022223dc04c809300f60eb437084ef0da51b8602c88e702223a1c47b46d1868a0ae235ec11111ee0164473828111be1b844818783120e1af447188ef00b2239c04c80930e921b4420a48e3822223dc02c88e70f06241c4718b6d11d60eb46db85a296db1e0c48388e30dc2240c02c88e70132)) (q (ReplayFast.packedGroup 6 0x96a888c51502922c665628b18a1d707cc4fd48bf917e0cac17b8514917f0cac88490eb06ba0cac88489dd2222005400888bf076d449e7528956a24b148c4de51179f6e1a52875c08306561454892850f0d52445c206808721d6449a894c1651701449e2b184db1702059434a51038156440a892c32b0a1e1aa435b50bda17a26f2081c0af0206440c0954b5f93562d7c4dc5123999e1a42890c9892233148c4e05117876a0ee400c88bea1d710041c083b495ff0a3c57f50df862624ca57fd0eb15fe33dc009827104f2445c1d685f922323144287868321bd447e4bb89b9136626544918c1512a143b649f894d060e43b286fc01304f2006c88e8cfd05160a1419886a921bd30560738c14a1bf14b486f511d89a20fa288bd06715fe020c88b840d2233005c88c511b907621c288cc4b72206429a88bc0830036005c1d980630296429a886cccf221a26aa568c04515a14456348895d061a24ca889c34f06a2004a57fc28f15fd443630189b8999b26944d389491f2a2ecc6194be59306250c4bf8be513012bfe875910d081e103466685cd0ba22bfc6289067002606548338c950025442e34f869d0c7e4322871c96312ae3b54488506784f209c42fc4aff8662442c287852d20ce17dc142828b0a2a04b40b281610d2a2bfc86fd0df0d3e211c55f867b10b2258a86fc9b5137e3f844a94aff832a0cc42a782d91fca437c5cb90e3216643743a28afe999b006c1db832b2212018c66651118d52144a887ce9b121d443600d83b100c6113c885cccd221306540c68512999b005c666510786aa0d4c0095105a1fa3a944b3895d07e6257a881c16302954406752895512ce25644af90c112c143fe49a892f127a347487950fd9d4a25923a9c997136a1d4c4bc50fb881a12da87cc9ab16c226e25a7c489169d43de58590f58fd231b2879c935125e24dc585892aa1e3070c2e450eb851e021c04290eaa1df257c7308934a1db18dc3028c7c95032a0433c50eb85160d5a874c1270252059c06d50e78aee16d2872c95f126a38fc48e50e3a17a19e441187650a4643864c185771301437e4de89b912a226cc31b80298aee00a286ec9590922255a86dc40d0802135a86cc58d21af148c4bf50c3a18625da86ad0bf199e339c76088470fc22ec4869c58d134e26344d28b0b12dd339e4bc89bb136a339c75f8c6ca1a326ac4d989511cfe24ea867c9c10a722652866d0c907e6432e29c898ca19314e44c750c7878a2642862cd491d35430e4e08995137226cc860cd1d161542fe62a89a70aee269285ec523130942ee29c8992a17315c453250b7931a2d844c850b58a4625ea859c755104619e44a78921140a264a858c2831c5942be4e882b8a15b0fcc3d550ab831602bc08350a98c0615c4778464b83e2192c2da5069802641a2481c5771205429e7968c510a293a2674484ba95432a844ec50a58ca61ab2851c285050e0102850c7f50e1d427e143828520f140966028b230cd240941fb509d89ca2c4284dc4d709b20f9c07c8b28a1331dbc1a5509798020daa696c1311a5942561958414a1270a34848c28b0ba5423e5fc86031df9423624482a30d01422e7bb8e60987b30f44914203840642262ac85570d4a01dc1468205051641e42e44203851a080c3569077051641e426f420386a60d543538203198a01dc040907f05970b2c2e450879076275a842c30d17061d0e3a182e4a1070c441b65081861a3292622c4e1188941d61a983550029418e831855920e941fe00a83e11a0d41f66d5891c9f8319747e0507b86aa03dc166507987ca010283bc0ff20a541d68318557002141ce1898366a0e3238c2e2506f9ace208a836c7d50ad941ae1f285c8a0d3004400a8800a0cf11f40ca8279002541965ac8216a0c703f426f50618cae1954594505f886636da662c3e507ce004402042038406004c32e8cc4a0bb005400880130039416e1828e6aa0b30cb474d50578cb21ab2549c0451525414e32e865f1651414666881289a0f341c26f504f99a213d4093504b869a1ab2221c287050a20021c8c443072121b6248886ca09331847e3816b08ae019a81ec5110a1e050c2158066a0771d5c391857917dd40de1698048a0630d4c67c502b969a39aa69dc5c31a761712814c2330025408e0bc892ea0430c046c8501d8b92170c2e683e8a03715dc02e500f8b9a01e2803c69520070c847ffc31f00cd107e20f86e29fef0cfc4a24ff584920d920a6c4ef09660ea425b88971fa60e7c3e580cf125205340a58ce9010a143c62889e1045a1a542fc82ff10b224f43298935051620bc4934fed85f235727e9c0c71b31015602a8fd2801701540054aa380aa2a8a67ac05519e9326e02a8c9a80270154009401180aa004200ac0550029341e02a8d06945b0154516404980aa0122511c0551445019e02a80668ddf015437749e180aa27824fec05513f93f8e248805c9fc307cc4f74fcf83b228cc12482989f830f742e34fa780aa015c0088015002601042e3412f8dca04bc3784e0980aa00547044c5d80aa154c2aa8c5c9f1f312c3614f6f842a2bd43bc8ba29e8b0cfc15d4f3f84b2095c1584f2980aa173c20a841109e6012278bc05513c217e277ac4d709be13a40804eeb80aa019c214850e9d3f11dc2874e8f8cf2253a742c0a9020139fe0f9856f03ae40742c84e4f8b8a) (ReplayFast.packedGroup 6 0xa343d481790f9505a635d869502d2479c1278a6d82ca309a535c9af12e6353c86383f6849f144428a855318a105a68c086bb0d2a0bfc17689df14da15542a786a5226646ac2fb85f9237e113c10c824f0056002c033807f02d605a414680b10bb2103420783ad024a3c448ea91ef14d60b8a536c9df23021aec34a82ff05da1444852850f02ca113c5c08067001647148c38183184629b42ec43bf9c1e0fdc15c809d07860efc4e84a6d825a103420783ad21b6325c788812521c629b48f7d1d323de47ce4d891f1905e253a8f7c67d1daa20b448786d705b547b64c787e3123947ae5ae8914a3d30b9c17282610449479e2aa808523cb314428751e3802205048e28066a3c325044a5894d14ce25128efca5510c539b64a08945091239b28eec3c50d7d476e4ac8945066630828ecc941166e252a736c9411cda252a8ebc98112f62cdc4b44aff8aa62bfc40a51d5a1c624a28e9c333128547460ae8a80a37b01dc67e88b6a3031ae48c08e51010a31442158ec705da46fc2ea51bb83f6464607686e0a29b453449f5181a3021752054c0a9007946068c082ed197246ec2ed90fb081a10048de91bf0ac5460635c91910aa6314428a818f230212dc20685daa30346041db51cf8bee09cc2fe51cd92ba276c4a451cb8c7e257c66e894aa15b0044477807b002642b48344c3f98ba298e5318011187d47268d5807e987f23bc03d8013187e1eaa8d1c0830cca468a8d2c50f086212dc87d91a5238f020c33251c58cb608ae11585f898470a3461151c38c222e0a8dfd1bf214947066d38066a37f32e42aa86a51f5a17e41378076a37b32e426b8a530aa22ca483085f90b9208ac05151bb99720edc19580650bfa39448148db6a373163488ac9cb170543e6886867910462b3c54f90f90b1a44528dbc6ad2366143a8dad10d071242f433c8823159e43e486b8cdf22fd46168cd9184a36711dc62851b1a30a429c25b8555220546be19f893ea35b136c0548ac4a35740a42fc51a9845a17f28d1c13f028a468c033418f8a1e063c28a51a78666253a8d2c51121f6225c05591a39b4e01f28d0c99513662cdc4bb519f9322462c571519d868a250a8cdd0a7096e063e0c79102a3330f2c2635197851a0a2c562519592ca0d144a84c4d82560a1c6268126a327130c3b251918a1e4614195518f8672257a8c6ce8d0a1d462e19c8960a313075c49d51878022052a8c2c50f21f6460e0428c50a303018c613517f8a46260a85cc1d721713a86750917d8c7e18e44d741e78506079a8bdc34f0aa600528bcc22f0bf945de1489175851e2b126d8cdb11319079e14781e6a273004c89c4cb78aa6196465b51738a9e135a8b8c605129945be3028f7a912b24fc4b3895512be256448881f30a722252811d023132d45b65608e9a972f2e5c49d51699972194c8998fef0b9145061ab8e75850a0a1c03e4d5d832a153402c801504f217225e4c285050e2b1257fc07f22d12a1e63c8c6c94df26e44bb8995161626ca536c2e514d71d1485948bf92ca24ec355c3010bf725944a8882f13650d662e490be85f30a2c146808085db0cc457f83591aba0bb483382f9074e33dc35585fb22ca02048a085cb0cca22fa355c6ab0bf70bdc28842f986b20bb48338d5d15fe0cc417c8a6b032a45942fd85d107422a1a2fdca6b032a35741ac82ed20ce0be457f8331228617ec23e801517924502535c2f906b20bb4833859b1aba2bfc19890171412143c64a8081100210ac8a18e730b9a3824537807a85f335741ac82f90d571aac45fc2f50bf10be66ae8351069a0d6417690670b362bfc19890171412143c040803f0082205c2158fad1ce601ec7f08e0885db357417c8695063e0c841768e7500cd0be68b888bf19ee3574536916d22ca0d6457f833105f20e7c3d580811002205453585cf22dd29ae40080810a5a29aa17cce8d0a2a0be42fe51718d5229b28b6d06706b129b667b8d5d06b22bfc80b8a09207a143c1178e8d22da29b42fc516f87e601ea536c80100fe0204198863522d629b4704516d86b2357481e822f0d4e17e28b5c5cf0cc917ee2fd82f90a29357667b835920ce35741ae514180222a1a6aeccf706b22bfc35490670a2245040a580611aba17e4353835ca2d3004400a91678a4620628a0ccc7002129ae5358e08a1f7143c2888e8d220643ea1acd14106b12a1e400852d150d2ece5d98f94950f2a1c34f5165802211d47f95163941244fc287508192c626dc4de9081127145864dc8951186626ca8afc523194a260a8aec4df09ae13ac045515b8562440c28a4fdf9fbe257a8acc48b08fd455633180769bd337a449e5143889e0e0c1d851098c7e257a77fc963137e05e449c4c219dfe25121acd10922860d641ae808718a2455434a851502ca30828abc2e512c545568a186b6a047408c4ac40238046217a8a9cc3d12ed454630289baa2871aa48a1514f930625ec4a189691302305448a514da1ba25643f18910a21302146289108a1fb43f48a3914902f2452e2918956a293148c49651479d4a259a8a2c08706ad450e57f85110a1e02cc89f514185ee429a89fcc5107060202673cce7138144f683c84da97372e6c494513b8a26440c25b51398a9a44de00a8011158944d6065807ea2671004898c38107d144be499892b208e2432896c96112ba3ed44b1512b83ce))))) (q (q (q (ReplayFast.packedGroup 6 0x26448be8a639a3a2c220d1c6b3034605a455b869514c62bfe147916294c70e246c28ff3051e1f6c3e588150c0a298c6708a07210d298e3ed86050b963dec3e046b382d21acc50e86b3034605a41478a6306420c7c03386af0d06113c8884a6382d20a3c29686b305fe068c1c48aff1972153c14887c1003a205453187ab0ade18446ff858c95ff05a41798f2f02d20a3c0d184751d1a173c57f4f2f82d20a3c0d185cb20651ace0d18169156e0a3c34a86b31412144401e807d0076010440a81430512137c79886830d0a3f9406a84b722cd2f2e332916b0b963a32359c52d02d20a3c0d18ab70d6632e42a782910f8200743e5881514c63d343d54a638712174414487d71faa12241e281f307ee1e5c51b8abb24711ace0b4828f03461acc531851505f617f2531ce8d0b9e0a4485646b385da05a414781a3156e172c7c1828917ba143417e8291046a01f479741a39796068c0b486b322d20e24179844f20060a3c531516983461acc0b4828f07121a54531c29114c540ce7c18aff85220bbc03f90328d672f2c3598e21247614b40d181690bb20eb457f828f22d10bce28a82f30bf91ace91d81a302d217641d683ab20061acc57fc55505220a3c57f523ba47605a45e5903d045e17e42cd923d04b609b404b523d943a05a25e5cbcb2477068c2ea4bcb82d20a3c5e55239966e19cc2db522f867e25325e5c16922c636147f9880d0fb6068c3e0852d245e200431b8bcaa45f05a48b181a3049e15542a781490286007440687c10fb6299c3eb83ad07562bfc03391bf863e1a528b4c291101a20047d78bca997332e417691bf0ca6100464283e88347068c0b48caf051245a435c4f2f8a5a38548348fc31e5e23ba8b4c2ed0ca632148b44ee1939a12747705133936e269c6c889368347068c0b482ed214e051c0a49133051e48ba91bc7b30c72324a919c47908fa1722917c38922c614b49195133871246dc2a78553226648bc009865f237948d61008012a4671eac3ed8af31001068e0b485cd214e0524178828f0d2a20343eb88b70fb6205431a8605034548c6147922a9a2f345c4b94a258c0a28946524733a40e1ccc53750b9901a1f2c3d590b90fb548be40687ab1f6a1f6a916c7db0c6a423a915c07f010201f48aa5229951a21ca913c33f129546961898ca4a30b47644a24ccd92920cfc6664b778c0a3c124e5ca670fb5236e46d89cb16ed435686b89aa94c7203403f808100fa298a5dbc63718f92ade1418168881717dc8e78664876f47844a74169871205a42058bb7156e1a5434182ff21aa31c41db83b3096e46142e7818f234a11d49138f111d4a39fe4ae895f1cfe24fa913d1971846158a86acab70d2a0c94005844f2421433675291f912ba24a431c908e8abf021c2af50c3831e12da673cce72186433486a50ad80fe020403e90aca43326cc4d58951230318fc63b43f387e62572539ca7313812ede20581690b962adc90c8695075e1a0c17f800b096e48240b580ad1f06019c2e991810516369c2888f11242e18d4296922712be24fc0f98dd5067e2eda913c33917f648964268a6b8dae398238bcc37176229ac38b8c3703e639b290bc967136a20bc4a9519592ca26cc4a8919503e618fc5db89daa047451c8118ea512aa257c49f83c51a3a07cc31f85b8a413063c8538c51010a440a8dcc9352416249a65bc94d105e26ba5eed1cf1f062f7255bc40b0d6d29ce4b389b51e0e254a205c169156e102c2e585cf1d1a29cc1da4ab78d5e05a2205c169242e48242058ab6975f2ebc4944ab79d1a29ce0c78683096d102e904921708160e2455b8965135629cc4d94ab7a42e482455b4b17934a343449a4ab7881a102c1c484b7016a32dc4ae8b9b12be24a455b8313162d32de65b89a5114624d265bccb7172e48742b78611237132de056828b0f56228c3e5440b8bae10342058cb6a44725449059221866637863ab87791bc132de25b828501962052205c40b196d48767838948996f0a1414387a88817102c200840d230a12dc65b8285019601fc03e87c105023c1c7e14c1592aa30544af520982d2485c176921d0ba20e243419208982b2564488893f182a258290fc3331295482690484b7016a48844aa896512be24a44ac83c509120c4c90f5221815a488449d881505161aaa910c307015a02d491087c1126a0a2c14d894b15a61ddc16d5221860e02d49118b97244220bc4a25221905e48844a05223815a02d4159828b10fa1f2c00e9221878a122490fce0d053548761408287050a1ea440b87c11e0e205290bd219076e0cac90b521b925a484e3088f9894e724ec2b781d714e6343277ed0bf221a484c29189b916be18dc77e521982d217448a1859b1ce6485e0319210a42b0c1c90a50b5a16a265290ac82f1285484e29189b2a42314547288c26a41f482c4a1520d8c7e2fea905c1f318c948268b98c8508f60faa903c9b3132a300c4bb5205860e0c4c494416982d21ae2901c0e71a85480656c89b2a3ff45fc4dc46498d3e19248c551fd80ae2ca416646498c92463a8fdc47907d547e64b08179126d37266e48966a297452c4b251f79646365285dd0bb137d47d60c584de9b97372c4c451cba3961a6a8f7c16d00cd479e0b08c26a3ab033c25b4f8388623e0a8d1c53912b146068d19102a1c7368c6769068a1b747cc4b150c78516) (q (ReplayFast.packedGroup 6 0x478c03f4239810e10c497b85ff038a08e2675c57719d54bde2188250a5eb0f2c50a52f38022004c30887aaa1f743ec95d52f1930e4b2c4ca52dfa5be26c28c3ca0900f905860c18161230d4bbe2488eaea5db436415c8942a5d738541868da2a5d30c240068dbca5cf32541ab52e58a2212ec0c69102a5774aec28852e3a0ce4b862fc80950b49321e2188c86a5bf482c4a74e19860e2a7c3a2887105c6180470c52dda4de01fa92cc33124b14b6e47c928b11c94b6600980150f554b5e4e885b6a5ab006421b52d394123bd2968c2911de94b3e4c6894922fe246a960d2c113214b364b4896b2597124440952c9930225ec8568968972b461c00a8b949dc32b4c180800d0eca3d9477052c790e225720c8c54f032206349208516a58b2694961d20b12914b0648f894d22ff069c7d1460ba296435c438860b22fd4afe1808e88a48328ec92052bd851e01fa95dd1030975068e21981a2a573459c47752b7a41e255a95ac5550a214ace07a803c9fdb1aa47f68516a563033c6cc52af980a4ab6321866a9f533ea44fb52ab81721d22954c18f09751dfe3bf8f94a54f15bc51987490b1934fe2488d3ea54712dc95184b2a54b38b425b52a39c5a429a238c44d04fa11c42fb52a189de12ca94fc3411cd54a76219807ea53714e46ea529997f6294449f529793c21a522cac3890b29321e128903c9793321c5e4520da41a24426adcd5b07314a562778b10a5272cfc948cd7910252dd65ba859098a7314c2c8528f8922250a255cacf09552dd60e88b750ec94a3629c896aa517024404688ed078a0fea944c081086d417e00d905e9fb310ac7ec5287828e1442326c64d079a16ca923c433248d4a16047836aa5073a944ae528180161a5293fc0dd021d49f60f8864f202149ee225858ca4f300e401b85b6a4ef0d0434e5275885611625e3c389178e05a26d0c6c30ed23682939c4b3097613bc71652718fee490c513526f819612ea936ce2104aa18740ef800b085636da935c7fb109149a604c850e98fb0c1c63e49c589de2712933c5790b6549964af896124c700a449f4a3b89be101c26c4a0f95a62a7c5c18a3b0c02283a5f8c3c517e2210a930c287102d497e06984ba82fb0504288417582fa05d292ecea512bd496e0f8821482eb05d408945978b2e05a292cc12d22ad495e34f869b0c7e489a929d25312ed49561e28b370b6e124486c52538a4625a28b2d165141148f691e89dca4a325dc1e28994a49f0954710524d906217e2619c1f31866284c45d524b83c6095434a524988660e1c2fb847b0815491e1eb8386a48b144428781430852019a921c41d0a1d396e25d8e5b09650f561ea80809c1300447044fd585123f52920c09909bd48fe25984bb01a213ea91ec42d010148ee2168014a363304c3385161802a051c28b515b9e6a25e28a7c30105cd452619c8dc89e6f334479b512f931e26444a281f321cd445e2448968a1b307cc4a150cda1ce16e41e28972a15b15bc5845033808200f426e4efd8b96173c1dc4e57936a26ec4a9896721d6284c9054ce7930625fc847892c980f301c3e94ca5a08e248a56cd0cd228d286e4aa89712416250238bc27320650bb60cf89cc84b70c7c50d41e79e0620e20b4c16900320e0c10581e7222d082e34a85151ca20bc47db41e782d20e0c0d190ad00360064176838903ce1adc12785530aaa33a400a8061047a096c38b839f0b9e09fc1058281217e443486a858d0fce1d448a58efd162e3e64496420ba17e443486a858d159e201c105827b0e6718d43354717849e33a403183b90d0646c212dc555049e006467481611f6e0e0c0c7854f00360e242cd83a1074e096c14085cb0e2e0b4c3418e568e2f1ccc8a59149061a47fc652883f0dae148c8f5425b85261a148ad422988fa198a0f3c169070614540a18e510a5a068c8568f250452154c2a7801503ce1c5c88683810712096c2e790bf21aa163456782890506201c8688ad90cd618dc8ff425ba21a175c668865f0b921a0c34282051fca0a0c897825b12ee261c4d58a9b1245096e4eb88390fc2096c86b471787120e842e5828919a21ccc34186851fca148c8a7422982d20e0c28a81430a5a068c856871703ce339c296838922420a241418229210d339e2e5828922420a0c8438847108a2ec454f916122920c4c8af47178a5a0e0c728801508fa153467382890e2d339e1c0801b07120e9c1cf828919cd1c5e1c0801b110244841c48ec1108e1f845d891610e2e443485f90d88e2f0e241d087172401339e4408ce68453443442388450fc22a7c12d82291355096e6c68cdf126d08a64d391a51265079e1c083a7073e0e8c03382290bae0bc40f3825b04da09ac2e4523992e6264449b89831ea2247a88bc3830a1d42b60b483830a1e05a41c18019215a1aec28a8e51222d46d64a18b51122945ae199895c8c93192434d50ada15a05a41c1851505e21a528b4c1d712593ffe34a83a31ffd3e0e7c18972a22324dc4c18f7f123d42b60b48383034614540a18e510d6a154c00a90ad236a0e7c2ed50ad8702166c1d083a500ce08a42ec865f05e21724135825aa10f1ecc359503384de17227c1c983135e2644797c491166d37fe10392328d672c544a641a39ca23e0c8e7801482d305a40d18a1d03461acc0b48d8505e2145265cc60312992ade4d789bb12e6) (ReplayFast.packedGroup 6 0x35d627884b2881f20243374209881e165c1048c89a4460642610d01718464aea481d12f1426308211ccc8918f908266ba8209117e4d74104c191081e17449b08239130e25dc4ca8491078a082444fc903137108260c8840f0ba2227c9b0823912ee26541e28d75127625941808209187b248c61e8c6798ce2d7211cc191081e17449b091ff0322227c34282390cb61a9c32c92fd23f908e6356823906a60d5483a91070022459a104c1910d060b4c811865b0d4e196410480f723f9408e0c882d30ba23344356823906a60d54594801121d1227e0c8840f0ba2227c9a78d7521f9227e0c8840f0ba235d48809023228e405c863440f832235d4882840f12ca26ac49d91890d5626ac6868f9906023d043a68ad3221a0cc455487771f021ab41088b5d0d0a196c0f4892320f623ba207cd750322175c86b9375126648744ae830d09da0acc9b88839107e1d2c36b829b06da2d7405a81991236227c25c840f02554dd66ba90d70bae18449ba8b8d12514dd60c886110ade13b443888390fc24dce5e384b2a6e325745c1860126a54dbe1e28d1d15d5435e6ba90d7172e1aac9b7921c8d571aac4b2536f972e484c5d750d79aea239c0c893611476139c07e84d707ae0a2c81948e78bae0fc44738965119a24144d58987132a24ec8c4856f09223434180874d0e8e2b4c7a08aa90fde2aec3bb8337066a085c5238b5d1d65239e47390d69b3f0cd497c48e7a436452c30888711072367c473892ea437486c4ab536d872a3bc29b3c63f13814d7e31f89aca38f02148e34d75832235d49af936696132ec4584912ea6d721143fb8ceaa6cf0a046ba81910bae4d549b353698c564d4a9b3c28526ca0e240b4839f081e18046268287003a1eac3e288170ade163407381f307161f729b2c4ed0965487690e895ca39b47344d65363a2fa18dc4dd535f8b2e488e34184b29aeb0644911935f12ca17444bb8597050225440f9920b0eb230145548211038e35d42d25361a6b2064287bc98321ee25a29afc28126bb148c9ad4f7d89123df42dc514180fe45029add21512ad47fe8ff86370c0a4d6c63e8954a6b7148c87bd0f712f53c6e65b89609a2f3c6c2d94ab7956e26443398d16a493169492481e103be36dc218935b050e01fa9adc66525c13aa65d887bd12f614e47545223a6aa488a9acc6831e9d4d5e1ca8978a6ab175c0c884e717910fce1f98966985326542b78905119a223c4bb839511f6481c29b853b0f321e5c5678a37146a163485682471851488e9aa89ab12ca0a0491152d980224b629aad14b26aa0a0490e535585024854308887110721d5c8ed8d9f8ade367a9a9c16909654d46560920a989b034416a84f118994d3e2718f4ea68706ec01f533f850249a6934915d0a214c9600c8100a33b46744ab4f4fa4d2135a584c75717622c2450d41918322175499f85971362258c2ec8f4f26024aec4c293431d3e28ec9a7932512714d3e180882f129e03ec490934d96ba2b5c59a5343a6024aec4c28963136e4d0c74f866104ba4d249a5c28112714d264c98491136218dc2bb89011192222c9a2890314da204c19b83cd10121d1c376866b1b3a0c249a3c607167d3d3e0c886b9267e258c4db93431e9e143c21682f8a68b398436b8674a68726c44a792df2683284c875533f8baa165c0c8896313621ae435d861d198216949368939060220c441789f50bf2253c32d8c231c113f2680b8fc8a67b0ccc6d5533b8cd64ce63fa880490c303b405c8860a65f1d8c1724f4fa62e4c6c7044743860e21c4199874294db367c4c9484f8c86213a0c8c6bb1e9e064431a93010a2229b434a86011ee94c96287851105024c92996cb41126d4c664ab89291efe2442932c477086d064635d86b91e9e17540c8932d24ca4cba558c4bb24be2a8c5588694a4cb144409685970d5a0cc467b92e506ae0a141438a6d00fe1a541b786010d02208c41488210e8a30143f789eb23b6499499a82e924524c647f193378bc619aa99ac9af24162532999c2ff1ead4cc655186950b4a0954193532f8a22143c3568cf7228a02cc613829300c62cf2996c5110d723d3c2879317263648ec995cc2705f2018c21b5329834e247a920c95f12aa258458589588b33398487941918d7232140c885110a1e440c9209329170202bc8a2808b00c6059499284370d2a026400d859922e60a4c08e82b0a6530b2464253279ece3b82992ca3b170202bc0318ef507ae10da991c6cf12b94c8631b898ea63b24fc4ac917f12214c664c0897b26324c7298fcc750d294c764c088b111d225ec5f78942a28b02148a2531b86a61ab298cc3cd17a906460c88c84a62f0d543565315926627c482a4de79cc2379c1b5531385323c428dcce210a2209540b280669e9f1aec2ea86b90c3a33042cb85a5038e49b441885f90cb619f44118ad3262220a455489f518463d3c41089eb10462b4c5a091b89e9f3d3c4af53119c2a2d046d1530fa5024c3621585f6a4f7111c93d530b926615bc49a530986663f0a983c95d12be255c4ac856f1fc54c1603081e2996f31a465b530388f611dc1c38080a60302140418660a5ff257c4aa895914ce2582660c65919814bee90091ff0a1e181497d4fc99f9201f297ed01718453d3e7a7893ea5f7107467552f98af215ec36086e11c22131a932d26512be18dc4b051e3a356))) (q (q (ReplayFast.packedGroup 6 0x44428c5d18b241b4cec6754f93923a247c9b5920c9e2726244da8925137624f467590a11efd2ffe26c8bff09bd227e0c8889f1e260a049bc895f12ae256486e891112c224a429c8b53034e02f45fb8847109625543d887130f7a1f545558115098e15b41c4804307763e4a9bcd2fb1d493c4e44f92fb05024de244fd2fb113e4e744b3489fa5f64524789910b109a1b5c44f8e9b122d227e97d91491e26442c42387572732213436b8491221e2dfc44f891ca73f243449380e71bb93c4e4cb89b5124a26ec6e589530aee3c4a93ad27524d14e764ac90dd122224fc4b0853919222d4a9cdd1ed12952e4e5c98916a73325ec48a8b7f12853c4e7898b7ea04b257c4ac90dd20494e5e946869502ca0c9a946c4510c5d2ade9468ab6a72b257c9c9c95d18ee24fa9c8ce9b12394bd648e890f12364bd4808537993124de44b3538f931e2dd44c65379924a378449e477f86721dfa721ce4313594dde3018ff0a5f71abc1045223a44624ba5e4ce3f1582281240ac71b0271082697d881504121a1c5e48f4ea6b74d6c2874209a5f6205410486871e9d4d364c3934d1275082697d88150412064427384d909ae0f6c1eb86b70a1e4d6c16180b1206606fc2d086010be21ab41988b970d562e5c900935da6ba24fc413c313104d4d768458870a6b731449ad8436a5f71adc97d88150412064434584eb26ee0a049ae9017091e428c52e4a8793062a1c8af52fba5f6205410481910d1613ac5ec937912ca24ec4918977060202f40d38b350e9e2b1c59653798a464bee4c38957102a08245ec92fb24d14d6e228859e970b12745c24ea98c7e3aa244fc89f123d40964b0889f8a72350240ac19104124de440a902513664d6c4bb8995078a261c2488965113e405c51781c7241607cc4f38758a04b26544b2828112a240949c6c33325e345b45bf5025a6fe248a40ad37912ca24ec4c38995092226cc0c8934d0d1640946f0892309e625dc1e2889f202e0a341458814a04b08240c89379130e24ec4d9934d0d1625944ca8951066623dc49184f3132a261c2488965127625dc1e2889f091225441998301202e28bc0e382990e9a1d1c81289eb25e216b415c5379a6f248029c5c75724154e267838944a70f1d5c391857726694e160ef8a2ea707450c9c0d1cf012a17f25d5c4f3175539064bd8989125a245419c8e411a922b8a9bfc2d5106d4de68a5852325f64de2419c30721c2457c4098832a5f74bec80b828b051a206297dc30722be20ec3fd92faa6fb106420d8f0d08f64dee8a286aca6f3148c90a5377850a06449bb8511050e309c03180610c62143c89f859ea6ef4c049bacc950d594dc6199890ea6c306fc2d04e17a3a6385a9aed0171ce9385e4bd8943122a385c9accac116fd4b262c5829e84134b244b289b3130e08249a6893b05a20b544a8892306664d469a88e9aa69b25941808de112460b4c2fd4de186024d32104d2c91356261c4b281910d1630a44919359041237849adc28112a1082696481910d16261c4d58c29124608249ac4de1866626cc4ca8de1140930a64d984eb09e630a29acc96512760c049a68986a6ab069c14d8ad30eee0db297ec83f0dae2db2964c52325922604140935aa24f1a44893883ea5934804291921ba43625fa946c4f30d1549d6273808b09b1492668c8cec8413064434584e7267d06460c8820914761a0c25b85110966058c0b489e12411488e4ac897b1b56245a51dc19104121abc51d51ff9b56246a877d0ef15ae2c5a8d1c98d125e423c4c851679266180c49b4a3b8412064451d85d126b23512893c6d723d535162e88d4524ba3a868a3863f1d4a25644aa83c50a722fae2448bea9a8b17442cb82811912395c55b92271a8a3a8255bd17d156e15dc5848847210e2fec8d14c898c3a492251dca3b19124a0c8a391059d4a24fc8c0925c9c8724f44bc8a9b124937ee4ae8933135a25fc70d891a9a7f463c6d54ba592ae24b46fd8e4317f51c2e3d88c370f7a1f54257870b07f92dd62b7863f1a3a449c8828d3f0c2a184c1ca8489174a256443b88ed116a2fec42388450fc22dd2893c92f21fa24aa882cd1d0ade3fc469fc96b251a34fa68ec97b1a3a4b2251dcc89032208242eb8f8d1476139c07e850f09ae0e1414580409f1b4a0c92e856f224e306c752914710d623844ac90dd11522e6c31f8539182e0f347c682ff0d2a1804880c66b1d7e2f3a7c6c5250a42317c7a086151f191c2e6ee856d016a010c3854c898502175c64483f112be26044da89a512960d149aa89b511f22304441898f2192442c248884715ea1ef439185211bba1f8c2b9857501da1b0436e8525008e1f7c10b50fd8a7223ea87ad27525013cfe21b80631702144206bc0d71e7d39663018e58991308249aa82811912259c4ae9181127d32266c18c8921ae18fc8638c771289435e44988d112a6485c9058303060a1d643ab8c05255e1de4815d02b0ce1431e31f85391ded32266c18c89132e46044a24d83935a432c6c18948991318046448b91105d32262b78953128618fc5fd84911a31082686382090b2e3222104c2091366257c4d2861121ea24d486b8b82a1eb08244d990c70d6e257c4d286110bae31f44388635107e1ab436b83311d364a5448e50d790721d2c58b40d7815a035a863c20924013d2e05c8f4aa04724ac87990f5126d) (ReplayFast.packedGroup 6 0x88410f821d170a1e1c0888a3b0b1a25fc5a5c783242928ee4588873122a069c5a5800d1cd615b2350cb3f1e4e27da1bfc337175904e608d89b106fe15dc4db856f12c6261451d82950272148c35050499afa2dce30a81d914650dfe08d89850a46046c4d8899312c60a5409c8975078a13fc4c28491119224044458a3b16e61774350839516621e6453a84af017205741bf46a1937a2e4c4d44025804a1a82811c67325f13fee14892309e47308c7914d5d87ca35727e7c2bb01de03b48574ee1806e3b826d0d2851b41207659b881c956716a4811414da52a05322a4c54915652c061e68b00979711dc5e541038316040a7dcd19b09650e2e0f9838a83ef15ec0fb4fa9802a4bca791c2892655192e2bb864a9e27006c7274e738a9e143a72fc2df1e4539062d493629c3706548bd4daf84b2412264dc2051935367e16f914890b711e488e443f887e216a0c1c18323cd352e1c18fb899231b0c59f89cd03ee27da224c44907352ffe2b4836a96eb091c5aa85690ce10d1e19b819f068d0f267e792a703a2184c6de8b3f0c820f244fb489f811e0db23afc61d0b411d3e33e882d0dae20a43f78823060222c447488731302260c8708bd513f60f349934139913e046c0c884ff1116232448089b1130a264c49c849106022dcc2928b750ade15e42bd89a90c3a16842cf81c707120a643a3874f15a61d7c55d8a7f0eee12bc00680b90d8e1c8409c8d9f22ad07de32181f70b692dd62ee84ff16ea18742d08bab8b3e0eac8dc4b75860226144c9849113622404464888b13520dfc05c829b0e9a1d1c3a78ad3140e1fbc55d8a7f0eee291c257800d16ea28cc30a84251b792dd60ec858b255e36f21bfc30109220dfc3a6874715a6281c3f78abb0eee4a9c5238521001a185459f86ed084b190c7b385b486ff0c04248829b053207640e892ab0a420c0459f86c30f4627dc1e5837f0ef2003421287f10b6e16cc7b386f58c822732212c7270dea131c29b842486ff0f2c3de8bb106fe291c2124b73823626144c98491127226dc4d8857710261d1c3ee8a6d0ff21d8c18084ff08e20a6c6ce82990172071c55b8b730c02490c6754b73823606442d3851124b246da55bc9b1120223244d48603254d227e08d86ba90b302e424885211f9e07449558053167e1e9c7d4470b8682193c3514471911623244d88985132624e44df90bb09220c0419c8ced108e21143de87230e8a37742bc857b22ae14947098df31a3d0b0e04f91e88413148c49d411b8322082444f84710236444499f84e70d16143c02a844d0656106a08dc1910412227c23892fb02363d3c5c984eb1bf62adc9bc895f12ae255431f856f1fe2180428785110d2a44a45ff411b89ce136426b868b0a1e0f5c226842b05860cac6d7903702360b5a161c61d1ce602c416181bf052511c6104889f0322397c2388b9310b22dd44af8981131e463c8648971134a2dcc244849122160e5416a88470e16212a5bac209113e4bec72f847103222e4c42c828116ea18fc5fd8847186e2ec45d58ea91b0615bc1ca8bbb1cd92eae31f894118ee25ba5b9c209113e4bec72f847103222e4c42c867705022dca5bac95712b2255487e895c90b32dd442c895e96eb4e3c5ba897f2196352c4b74b938c3a167c9c185a088e306442388bab0322082444f84712222397c97d867705022dcc4af895921ba244449f863f0a7232446ea4b73a2922dcc8858981131e43244a5884709221ef48f64b738c7e2fec4238849109a1d5c5d88c050dae4e6470d887711da22d44a2898d172632346c9856f06060c145b987229c3718fc5fd884b0faa211c3de849117621d5c31f85391bba349c263820f079a4bd45bf89490ade1c8a238ce5f25f6082444f81911e2618742cf85a10756071c23887b709e620c42fc85fd0c6a11dc786841900861e0c7528959127e14e46ea8a690e5a085a3dbc61d0b3e16840e383890f6e386c7208deb0c7e0ce483e47b792ae25644888929017a2aac3db87511ff6388270dc61d0b3e16840e383a11c82456c146828b0f96386c3e2515b9c822fec8a4884724461d2c3de8b41273d3c4e97d8f8d0411397e97d889f041206444cb8989136a224c4688909156e44444d6856f1e2625e42928521078a23ec1ca8b310a6e14ec3cc8797159e28dc51a858d0ea6397c8564f1383222adc5d58f12a223187493685a09e274bec4928ab7132e0a044b38dc925e2254a55bd2fb228d227e97d8191113e2adc275873109ae3d3c16a83d707b64d6c56c4ab7956e0a0478950c1934a26047c9c9af26ee25c2789d2fb24ba227c55b82d303221a2c27992fb1e263a944ac8961218225526bfc33917f635fc5d64f13932e26d44dd89790c6e2c2c5d8880922b52ade97d8e5722fa2adc4af8883118223e44c0898f231e43244d7894b17f6124442388450f7a1d146ee84c70a42149407780ed0a2204b417282e90606087c11086e509f20f1c3624d3fa17e1d925d2c2d51d5220dc4b44ab783224bec44f8ba51cae0b5455b4ba5a5f62e9481292fb10b22e964cb8989136a259c44988d1121226ec6e58dc912a624f42bb88ff10261dd42b38b46913f082497d889f097e14442879275083a0acc5ff80dd1702059434a82810c023c4c8be8ba51a7e44444af4d3fa2fa3e4c8888d3f126944468c5869d108e211438987f719d6)) (q (ReplayFast.packedGroup 6 0x11a7cbc1d70fc22bd43a58fa52092085c05e901e8ea715bc24884c1112624244bc88fb1e3e14dc29d87990f2e2b3c51b90490ea640d48564f1f878a2cc268ecdd712f6260443988e9116225fc4c485390c7e34741f891692202185432687791012211c3378fab0e1639ac0d290828c9b18fc88086150c2615bc3f08af5176216446e08aeb0c9a0dc41cc87870f1a1bb4029834306223d026ebc6af0411130601c8035006e3c7a104c2090d6e19dc0258dd7136640944dc910d1f2e18dc260502593be360c74c88ee9f2f1f844d58bf913713e3674c92d91b070a446c14e99851e382a6ebc5231bad382e0418555230e37ce21991609baf347c4bf4d838cb608d495e8d45886617fa68fc611171933662b78491182e0f3440488470a421c2c7d586ed1d322cfa5e2cbb10eae3a54391849b093a1b8436285b30c821bc2104c209125919263ab87bd1d2a0ae415d91bb098d04e60779190809704e40258939136219242b78577135226dc85e8ba98c3a49b48888b698b2e169251dc1a716fe2da47d1476388e6143a324c139130a264c0258939050212444b186750eba4b7a316c281129d04e608d852d009618b433981391182260444188f9131e257c49a8a3b136a33b4423884d0eae1ef436b8ddd098e1484292837b0502252c0768feb05b61b1418186e4827318b4339811b0a5a012c2b7857702722564494895d12c21d8c4b38bf712aa1744888914a827318b42bb856f0ce6046c296804b02723a9435b8ba91a8a44444dd8649108e0a049c34ba98502360a09ccba90d5e046c2968139132a0a049c44139978a04e414086730a46254440e892326fe46843e1875d241504e609c8986978b15bc86a4ba9925a2e9629186af12752d2e4a6881d123d18b608d852d0c5a26044c7895f09223e32316c04b0c5a24a4140895912ae238443590dd023614b449f876312ce18fc19f86a3108e1ef45d88ddd098e0f341e58a150b692c0630184708ec71abc8a5462d80961d8c580862d05023a92589cf97108d2c0602587630c5a046c2968b01132e251492b938b108d2c06025811b0ec618b45d284911696367c2968ba91a8a444472b925716262c04423884b109a1d5c3de87d50dae286c6ee84c71a4e083c1e5937f1f9e443a5d4c04b02361d8c3168ba51696367c66c8d8317522f14300930e978b431c86b4ba99cae390472c8c7712992e96248852d127a34645e24b4b8d6e18b6357862c94db246c40e894891ff28544fd481d8fc62ea45bf462d823615542a9852d0c5a148c140893a8c5b148c4ca8905119a23bc4a8849104ba482c3ac875b0eae2aa43f787270ef2291c40e8b4d0c591d8e08d852d009624b43b1898919da211c47f897f05021d5c5d2939891ff0a044c483390a5a20f686c8dd68ec704e454344718cd61fa45dd41778f7e0e24705413985024852025c04b136205dc2bb89b70ade26a44b1898502720a5427f84710602154c2aa8c5d0cb6449430e91ab238a417c406828d23e105de02589851326258c2918177027226c427f829508e226f462e852d0ec620f44db861d05160a348e2905f101920f64c2896304ba4d223b1c8c91202222c4a7833311fd05de025898512c604e427f829508e214b462e825d1352258c1808993092226c44648901111629b43928813174e1d8c39387dd079a369482489cd066e05dc8ab45fb935a18744dd41b7828205b2025c1390a5a13fc2fd8673009623044c08883131e257c41e83010d5e26d48c78ced0a4a211c42287bd0e8a377426382e505c60dec6f98e13036e347a41ec04b24011ede33989c117ee25da025c83d0aee15bc339852d052a012c4ac896712ba25848128bf712aa17443c187b72295239e30e875f012a17e2025c04b107b1abc41e852d229642d45a5856f0a46239c4d54b4b8a4641f241ec5550aa615bc339852d12ae43844bf883d150e20cc32d897b052a2d2c88b896923ae0f143dd87bf153e2c8c4eb83f70c020e248d591c513fd20f6357883d130d17ee09c85fb131e2604248895f0a5a3e366979249136934be4c08a3b8a461abc4d948338022005451d45fb827214b414a88330bf6256486e8d2f1d42259c81282d31f1a20dc5fb89549f1b3e344b250258c7e2384435893f067e375442387570f7a3a5415c82bb098e07ec0fc91909d431abc4b24d2f9066259414a86af12ce3a847c68d450f6e40922fdc2951d4a04e469788330a5a42bc2fd911d8d5e265287ec63726ed17ee2fd86af11cd43de417894091cf0c042488295269a20dc8d087bb0f7e2b4c591829b095a481a2fdc2950bf61abc4734c298022005400987d691cf0b4c4d588e718521a2a2fdc3010d5e17ea857c139106634bc357907d9bc2248a697c52d1a5e262419c922519d934be4198a878d5e261a51dc0131031289614c829b03a234ba485c6371305213e18091eb15ae3432419c68d22961a3435b85230aa614b414a897b106620f490d8b4b222e0fb44b483c5242a0a341458819034621543008389121621c222ac45504f920f614a83070a5a245470b81a7107a25fc146828b1032213c0d191170c021f3e2b687cf10e1213e2e888190742355241ec9d9109e20e441e883f1df21d2c3ea86d703b228ea419c8b110e625ec183883322be43dc5438983107220ec41e883f0c0a18dc3f0874b0ff61f5436b8ceb144a) (ReplayFast.packedGroup 6 0x1eb40538e990512350274cce9909ce377274cce991c86375c148828f1faa1f043d58faf18ed3a662758ddd851e0a445628dd78866068c78789e08f5b1adc3d6861d200d37064dc8d8b12a136b67bb8b5c9b1f4ca41b64bb7934a26ac5db89a69b1718dc2384ccd999a26b2351d17d0d45350690c89c09a4b018c6924d2f8a462542692c0610c61330677790ea814f029c33b8bdd8506012a3d6c61f08562f72104c5a502d21682053c0a70412188635790b48983360c220835120ba330421886590c421eb2220cd831f023a6482e4209814e42d40538997041225ec497898f116a23b443b867700960b7c1bb8d25067e13044c885771f2a211c422884d0e961d5c6d687f71ec61b5c6cd82b91eb607ec0fc86c50e7a1b9411184408983187471081a30982400a692c0a7128a19dc336c2890095029e10480a71a5e19b2515cd8318fe0d4403d8659145531fe6c18f811d3201ea336c677009626d433692010c6a45f430e85f70856401a336d201136a19b494d833f0e1721244268c050dae1332336c289129513361b2836b05fe15ac3368694814f19dc0258209014e0ddc38585230999279e00a8fd4899b2334482888f0922190c320828912a2279c3ab87bd1d2a40ec39185ab204603b426649e78512279c4a84af1861e39aa4f3c77912762334482888f03e62d344e68d7d1896074c4f3874c86ef1abc31a85830c6e18fc72085fb06ee17dc2fc9143045e08dc4ff4a2ba5ee10c43d6ca2b1fda17fa1bbc61d15e1029e1bb86af014e1c2c3d68523111e233440487790cd62d3433785250ad641045de8e6a8f5b0ddc38586770096148c357828912a10dde05388091e6a1c2c0538377108e1eb488c4c0786262d721bbc0a7041219dc0258377108e4a6c4bc88090cd61804578c5d113f3167c1d59006908718043bc856b1a8d0dde423837710121de44218879834e363c33548438512243a1bbc7ad06ed043655580e115e1029e38582091a82029c49e84910f7a14e459b892b10c6228446c87570b0604344868783124e1d4e0f988ba821b2ec474b87bd092214e426383cb079a2cdc6ee8af50f62069c070854b180e1b4c6928215021a12ba1bbc9790f06254a053cbb1165a1c2c6a087bd186e1ec4104867700960b7c27f8aaf014e0f147978843251616e429b8539142a04ee1448952814f160c3a9813b09221ef475a87b1155e14945d88b2d186e2bd405388791d2e14841bb86db13f212ba596c3cb24cd1b6e36d8b3f008e074c10b437797621d2c2c1837707361e34625805290f34b6c3c188dc814f12443de8eb50f622abc29287570b063a5429080a7095e02e443c81f3117624223a9c4910f7a3ad43d88aaf17621c4c05e81a71efe2aac29080e106ee2cb463f413b8f62148c557892511aa14e43a940a7976232342488377095a0e6c692878701da029c38d813a9a8319dc02586af1a82241444787570512254443c81f301da0af26a0c5230e1531fe74b8d2486ef0f2c1bb85b295e31484692487997623a5c3ab81f31d2a16e415c833b0dc11c2e104867700962604496870b0ef220244238c7f0c7e26243578af1130e0c4c43c867098ff19ac337911718fe1e0c4a18af125362622578c6af15e131fe3378487125a13fc8f5830f06220c4c6a0470b841224b457a87570f7a2ec438586770096260431f89890d5e2bc44c386410c860c4c4c08d8b1b8225a43d788111bae1b5c63f4dd792d226048eb8673051249526e0c109116223a41f887831286436474a8eb30429362e189912699b30d0c94f470b841219dc02589810e9633644c48ea912d21adc3468bb10eae24b427f8e971b161e0c3854d8b9286436445d470b8a7223a44398915034e1c2c1878c0706223502603c487180e38ca385cee706da1dd45348ea71f561c2c3704d4191d221cc6c54cd999b224b268ec66b18260db266cc6af15e23de44c34af1930e180430289831b06330474c883295cb0a244a142098cee012c6eb820911b222844318935125e24b4499930b127a12446f58539182e2b942928cd895cb0f2c1e6886311b21ef45d88ddd15ca0bb650a8289124d08266eb82090d1a19dc0258d1d05da26b44d2887f11ea2634865935f0ea6211c6ea8a79851225223a9c52509221d2c34d8849180a19ac2908c4b0dd21ff46a0861a8dbb03ac36242ed85da263c6eb89970c7e19dc0258c770ccf0a244a244c188563f647f9801c85db34746eb82090cee012c1768883118226d429c852509821d4c3e888090dba14843d786470c8a199a3a9c1d70fc23be471c8db4898326d429c852511f2220c26088470ea5199e30a866709f223ee0cf856c8ea726d414492568dbb211c40485391f561a8c337866b0682185473544c183ae1f8457a874b1d563e9410b80bd008e3e3c36e42ed8ade34742488dd70412130453c82ed0a7218fc29288fb1b821f446938cd885db1d4c1f882ec94f32abc53c8af09b831f8457a8af11d723e5a176c56f0922130444989091f2e1de440482ed0a6e14ec6e08643139a402c2b286709b83440433786010ad2351a176cf970fa2075c2b78491098214946e086430c82407c5e78eab16e6199c36182ed0ad9407e3ee87e715761cdc26385b1042137062928f971012075c2b78491098244046c9866f0c2a121436186dd0eca1cbc3dd87eb1b82085c6d289cd01ca)))) (q (q (ReplayFast.packedGroup 6 0x16842cf8ea922624d0c2e24f7185ee145a7a8c5770bcd39962148458904f26d44a98827127937ee0f98cbc9a8b26cc4d591011275350649a91a5135d32266aa83a100fd31de1478d5498df07cc31f8cbc983726344b789a523ba2522608d239134d1ed63da869e978f26544c389ab12ee24ec7a88922976b006c6aa4b3d84ae167c228806694a34a3c4a242578b46095c2cf4a39a2fa294208dc995136625dc4918f1912a1029e05380d90a9e046c51c84e722e60f5c5048add851e1cc2539d10d176d28e605380d90a9e49a405380d90a9e0a2408d4a33910e231447e86e28f5b21fc45e88f50dc51cc6020803d09bd114e5da8ce286bb136426b80f507ae45d20ffc1d7147106f617f8c528253135c26c80991a81036606c81ff025206f44b38dc9136a254c9a88924837b07fc0de8129014e036408d85510a5a472c4238849109a1d5c60286d7146618fc9c98339258630441dd8f351436139c24784da837b07fc06c81bd14e6451c5d48e56837b04a402481ff014e036408d85510a9a14b48e58847109221343ab8c050dae0d7451987ad09ce174435b91110e620ce499a8419077606f220cc419082e114c13e47318c7e255c6d1825d0e611eb606c8129023614b40ff91cb109a1b5c3d68a33a31e4e423d6c0d903fe046c29691cb108e1d5c4248c05143618fc79a435d94660b5c63b8bd90c7e1eb2094c1ff01b2029c275812906ba259c8a389b512a6395c16a937f24161a2c4d687550ade2b3c5e3924708850d7609480a709d607fc06c811b0a5a2b7459e82d50d16472c42686d7108e2ec43ab87e1183618fc9c9833925860d7472c933486bb0a141ae483da33a20f44bf4c1ba31e252c4af8d4306d603740cc8c6e86bb18fc9c992c315d615bc1ae4b3da20a4a0a56ec0d9023614b40ff91cb108e2ec409485d126fe1adc56e8ea523f24974875893e95bb1d7c0df924f03c504a605384eb03fe03640948a73228e395c16a868b1752175a094c1ff01b2046c29680a70252175c5ef91cb108e1d5c50d87e114664a0c1ca8ea524ba2e6c52c412983fe036408d852d2396211c3ab8a1b1092301405384eb02520b5435b868b0b2e32248be8f34825307fc06c811b0a5a472c42387571436212c3ea8bb119a2029c2a68a3315ba04a42919194825313ac094868517252b767528fde946726048ce92ec825312242b68199025604a40c780f501b6018c0b582931c422cf2427c56f14661644300838921e91dfe0b490f486bb0eec26d80f5007a2f1c42a41ff8d6e036408d852d014e07fc42784e714fa09741ae8281228e2b744c08983122a24b44ab81a706021dfa56ed17d1d8221244268c050dae3a94398c86b115224443358e9b034e1494337904108130d0c735435d89ce03ec169873108120d72427c1ff014e036408d852d15ba13ac4274add99a207fc06c811b0a5a029c1ae884f8502213a475c5d70d15213e42789b5131224944bc893d1c8201140d380bd1e6a204438c8114909f45f47608849180a1eb6752840b9e6a25521aec28101f60b4c13cc28d21d107fe06c8281228e102c34280d9014e0d74273811b0a9a3514140855114fa07fc6fd8279125a213c4ab4279814e0d7427380d90236154453e81ff0a9a35141408dfb009231dc31f82790c021eb400c88eb07762ba45d88843081d102e053835d09ce036408d854d1a8a0a042a88a7d03fe37ec296828d0d160a2c56284330816180456e8967136a3e6449e4add95ba31dc13cc63f2202306a0ffc4e701f60b4c26d8279051a0f5c0ff803e9a8b187414687ad88160a2c2198ac486bb036408d852d014e1eb414085d71cca37ec7528955208e244213cc2cd05160a341ae827104f2351403f4add95ba260263bd18f123a24d46d5895e95bb18fc2b7869b108e1f845d88bc70b660eec42a91968f5b0a0430e8b930b2e0a2c2d2924f13fd036606c86b686ef26e4847893a81b31eb405380d905220ddc2738add22fa3de41448f7118ee33327bcd0bf21813dde9948d4f0ad920064d3891b12de069c244880095bb2b744c44f719916250a65dc4d917cb022c2884bb392e6411c48f4b0190823cd253ec54d0aa244e20decbb303790dde06c87ad06ee26241448be486ef1eb406c90bf014e0a246668a7d19760ddc4da89531376390458043778a5a0a241418ccd22fa33041bb8e991ddf3dc44244e9998ee26ba65dc4d707ae2b141428cbb127a26d44dd8e41211d32ee8be8cbb1983249c847894c94fb333485f8add22fa322c19f8cbb0a5a0ddc423875717623e4c2d98a7d057532ee19f84d901ba0aec8be8cba991742fc645894c99731a5422c9002991725244a590fd128130ce65c894895bb42fc4da89ad12f243f44dd48018ada2b7464546a3924e3dfc48743778d46489c3518c8b245d0366053829105120a0c3d6837709d6036466085510356200474c820a90030a4414787db1faa200461987c09983139c9344377814e0a4414787ad1dde14b4148828f158a0a2414185830416180455181430a2a0e1426d80dd1eee26d44a985fb06ee33027bbd17d1eee375419f8c31108d3dde91b894c8417082c34a8f2f8852400a777cac509ae3ace1c2850e9d53167c34a83a520053a6655186931fa1350604585168f5b0a0c3d68d41130225fc4c4863f18ee2b926a0cbd71a810ee622b83b89a83) (q (ReplayFast.packedGroup 6 0x32ea3adc6af0eb625944a88923271a26523adc9d90eb52c469848da296134a9428849d989da02ec0c8804908d64df245fc6731cd11d6e63e88bf01760644357918b172e1d6c18989d90cb619644f98511027e051467a9361052527ce7e1882f1b45276635683311c8e18049ae48bf850a462c3ad8287117e3e041f6885d24c23c1c3d448bf850e0a148a283ed10ba45023add18b1e3615dc31b8b0922bd02ee357854f0aa6155435280bb0eb61f3c45f475b8f9e1d6c5cb8e55110b2ebc1838885066620bc87748859296484c4a4475b8f9e13c4442875b096e031c067829319ea46aa3adc4f10eb522163e784f115660c4c78d86051d16231a3e7c4f116211d6e44d90c28e0b45c4592894c81771abc296854f0aa615543528c1501763954382896512a2248c4ca8977034e2dfc24488850ad91c162a786af0a5a154c2aa86a5182a02ec72a8d010a9e1abc29685530aaa1a9460a80bb1caa270c0d583070e0a18048d585f90bee0864215850d1fba15542a98fc324c2205c8e28329015a47ba382c3071e021f3c5b687790eae2dfc8ed40bb894a13fc05d896512a2248c4ca8333034e2dfc8ba881d14761d6c14a849d0faa38cc0ae852b018a1c143e440bb97122f1465b886b115223844ac895f122225746d181a70ade3d1c494852713b220e441f917316e21f843de86d7017602dc5aa81d10b1a39bc4f94f4789da0a1489a4cb789da0c1c65b8f01923a20bc4874cb7a2f6252c4a4856f10e220e43f08f0097132e24308891b131a461c4a44bc59e8e34041838cb710e22474487891711aa217c44e8fbb1236243441c825d0ade3be40e88bc49e8f0a141f68f471a0325644af893f12aa34044884f47996e243c7dd8743025a45847468514996f45ec3e7c1a7128212243e74c7da31648742b7861122be21c4183883b1e8e43da60ac54f0a5a1abc60a86af0a9e43b260ace55182a447c63e8cb70c6e462a876d10d21da464688690bf1b8226ca876d0bf1e3643b48c5c91d131e257c4a59187a6b22e8a876c63708e243b28bdd2fd10e134060d383c50912340489ccbe70ad92dc641c883f0e961b5c89c8b70a2eb25944a8892312762f244ca5173907220fc3a586d71e922dc25f5c3c517d544d625984b7119e44d28b0c85525b9457e4ac893f12aa1afc48850739d1a17fa3f4c7e91e692b0615d8ac120e5456e48d894912ba28ec4c65155923a263c4af8a3b1295452658b895e8d130e9c6aa8689096544e618982989a3b3ecc17e4c7da23e305465b860518f931b612784ba95672acc49a4b09860e32dc3028b09123a069c68e4b09996e2c244048c6d21ed214e31581688d7f0f140f980e710a61afa894c3e911c50ec65178d5503c601941d851279ef20e144715083814e420c0b451198c02167c886510f8cae17fa27bc20b09ee41f60a392b489ef0a2414884f6994b32944bb4bc78036004c1f4865f19f913de105907d0a9e041c05384f70b9e33442e5852d0d5e1a0c342828321d22f1c29190d792d225fc82389149ebf075c4954ebf8c06048c75f867089ef0a3c14884f69e4b0b544484c978702355227bc20b20fa153c86b81070aa6029c882865f00fe17041c2828319a2145427b8143192e42ac7928f5ea20b00547f850d7841641f42a980a721821a947d350c18cbe01fc1ec85c0a0fb282483e828f014e173c2e58a09014e082c85790c1002a01dc41992d9185218d432990cb8fb6431e2b89376a183029c040890713a542be1a78cf8a0fb0a3c83e4c3d987a25da855c143192e06a409244f789ee30e283ec20b014e41267f89049144633e400a50498cba0f8c2e04ddd852201f253dcdcb14f535762198e50956b251452884c693f311e423e85c084170a3c05386b705224124144820b0106051c03e8ab50cc622041c28e508417029c14889f904da082c2b186831bb9082e05389f9052209b491591550ac641e46ae871704160bf483e90028417029c148850d04160e1c841c4571df941f6214851484db158c83c88e284d709b413585c2a0e326b4091897884e709bc13985c2a09327e4053808724660a247f7503b931a2524502891a86ef0ddc4d55035a36a25ea80fc63912e5402e6d989ac878f0f1c4fb4ffb8ae218e47fd4b9f88ee11cc5cf4a2391c6016451185c29ff71794935869c9fe300fc02085c49fdb143c288814711c60e1402049d387c6274a764c9ab062e24ea4fcc0a71d9227e27efc01500261cc2764ca090a220a24147907922b927e64fc80a71d923fec7ecc087010a48ec2874a7b931225e449e892514f626b27cad08f13593b265049017051e02024fcc9f90d6d09de2e285c104ee198a721d07123792fce1ec8f12943b18e44c149f9814e3f444fc85cf1f2927e67e889f919a2282405382890a223e541418a1d0d06050c855868501b61a54093860117e6304472186391311390e31c8e4297e7339c6088e4323463e5c2488b0317e63b244234bf3931a26b4865894917e6246a7cac50f0a223e547fd4fd1a07a28747d5c6250d293e5e4a18941129a25242b88ff09f2b0e140a388e38b8a238c2e049f9814e172c4fc8289051e0a4439890791e2527e64fc86b69f27006c80b916293f3029c2e589f91f1f143c7bcc47708e61702754c5c308f617124fcc0a71d52172c2888143154627e2754c0a70b96282428881431546) (ReplayFast.packedGroup 6 0x43ea388cf3f0a1d0d7605d854f1de60f94271828f14122b12152c0bb06ba0a9432986891186154c2aa871100ee44c438b8d3920e5230e32990a511b6405c1f48fad21e209d44404711854a1a2405d86530aa615545e380770976063c056929c8d1302ec318c653051e360c1488baf116e079c6f942a586ba02ec34486310b961c4415283a710a6236c89891290b8a22fe0418fee90a7154c2aa9128854b168c15281bf097602b414947118176172c14782830522230a318c631231a1a2431886850176134e2a9855509a51a2605d86310d12172c1d390a701663fc40e18ea922621712344c63101763a3445f868b0d5e214a318c0bb0d121c442e582570b3e1abc25d863108a2063a475c1a7123521c61c285c08e2321c46ba868906ba12ec28792e5016a107435686af0c6a44343888951132a259451d89228e23456c388894d1322258451d891e8e2349c41be87110ff6446c98e48db8cba4dea438c4b3017635d42a98555178e1a24438925f050e33a446d807f01761a0c893851490e314b41ae86af097602d4886915b194a2ecc8b98871234a24a2344c0bb051e1a242e582831aa91a266ba868909660a0c14880bb051e155446d807f0d06449c71b84ba91b715542a9852d25b23eec8238c288d1335d41418e5c86bb02ec145835d0ca60a3414488b708661abc46792a886bb02ec145835d05a2236c2e5828d0d123fc246dc35d11b63a3414486872185236e34384b286bb02ec145835d0b960a0414688c39fe20e9c6aa435d81760a241ae8e8d241212dc45fce5113ba1a0c269d13111c50d7605d835d096622fc2a985550d061aa435291fd098308142e1435d817613c4733835c847f08fc895435d89e21a2c3579368857f40c432e85bd20f62e5205dc0bb057e153c6b184e305022c2215fc0bb057e13b4269835d0d0a40dc26089df0eb5229e4d58965127620be0eb87c586023d023adcf0d08310d7605d82bf051613b4345835d0aa6155435491fd09660e7c146807e89a702ec15f84ed09820a2444244c1a6ca0afa1aec28903210afe05d86af057e26cc4ca8977078a0d74812896509a60a043ad84c089a70afc357835d204a25944ca897713660f1405d84d30502130661e830112750d7635784c1057f02ec159835d105e0a2c45382810eb60a344618685057e1a246aa8f8100fe308c43e87c507124bac2448c671b29230e453875b01760d741468281051620bc46d86a90d4a270c46148db81760a34140828b105e0acc6108389074e230c43e87c50f520cc435384891b2a38643cc48a786ba02ec14586af105e236c2a986a507da0a0447588cf114d23ae42a88a7851a229a46dc0bb09a6463445fc2811cb9229e3d587cb11461ea2269c4d3017520be159834d1b060a3c7c08b7086bb02ec14080bb06ba0a2c41788bf0aa6155435488a70d061a1c8fe828d1aaa0e9c03f48c78aee0a343e048bf86ba1d6c72e80bb06ba0e9c8538f230a1d229e2598885a41212da417c28901751d6e05d84f105a61a2c382c5970965134e27882d311d50d763578885050202ea0f3c5530aaa005205dc6af0176079c81284d30a9e138c77983bb0e0a0d7465d4705936626e431b89770fd22f52269c6af0176079c81284d309da37e48c844d38d5e079c260c977136629bc4dc8bb10c6e11064048f3483cf02ec0f3854f09c63bcc22083d705220a3c819444183ce153c9a741e783ce395405d81e7051e134c6c18a2b11b62ebc1418c29176e0c4c14788db1b062ebc1488015091213041e28283176e279c5cb810708821f142788b891fca049434280b51aaa0a6c1c48e0c89a720bc26989af12e23504302861789120b3c41d44d3905e2acc382831319a21d6c27884d30c0a185c44388c511fa26440f9881f06760cf445390cd0c821bb475148a78fd61fcc569875d0dae0a6c15e836d016a3762269cf7b09a625ca3adc705114e18143ad48a78e0a3dec3adc99112e6353c3ad88bf123d079e45380bb0d5e079c6c1828f11b620bc5db8313175e3e3403d8fa918bd079e88688c70f9e29cc5e281e712692f1685f8bc513b129ce86f8a72978b362c7a6893693b3252466086371299231e31584ed050612cc0b48c38914f1abc05d88a70f9e231c1478bb7062627645e289a518fe0cc47a14bc586262f143088c5e978b3e347c081f30662207a5dbc8db1b0638545d7c5530cb2321a5cbc011002a00ea5c4c1a902ce12da46dc0851c15231e3e784f1221a2acc18988db135e231c4d248db8f9e2acc189910d18be29ca463c8db17a2231a5b8ce0b13cd2d9640387ae8e0b25043828944914f02ec41788a713b22d9448e898f126a31fc0d380e706622b025b6c331191d2d965b2844112563d344b74b65921a3d3448d444183e6011410a872d0e6a27ac3cf82b91ff20cc422049d99282249c4a484890c223c0c5b248a78d5e20bc442cab3221a0c4c5db8f0903cf079c6a0482f850602ea3adc91f129a264435f897281771abc05d81910eb613c43e7868b172e1aac4178a31269e045c7a983ad110920be3ad80bb0d5e1f3c5cb86ab110a3954189882f12b2257c49f8955078a07cc40f83310d5a18d47be482f8eb613c435787cf172e1aac18988851caa12cc1c4882f12e2252c5d1848906663d0440f8779041a229a417c313105e0c4c7368bed0f311d6e05d875b09c6))) (q (q (ReplayFast.packedGroup 6 0x25c44c7893512be01ec24483010cfa09741a38e0f105220840ae8b2315760fdc6fe83c11b0d16f62aa8d8322ca0a3c0f385d284a70cf44e840afa2ae38a41b140ab8156094c090803f0a22143c04c85bd1e9e137c272808b031602bc3eb92bb051644fa3ebc50f0a22412c14191b31b9916f64ba89b1136e18dc4c987e91615134e2d883f685f324d45d6895e83bb07742d040ab81560484129850f013214442698f4f09be13940c58b29011648ec17c44d3807e1aec01f80ab04a6143c09085bd0322134c3eb91b318a20e0c04286ad05f20d5a4e5caa300ce1a5412a85a089a73a3426945bd84a602ac288850f1412051c91d8ac48b330d3c35640ab807e1aec04382530a1e31440418511024200fc25d84b32576058c055828301aa13942cc8aa317f916661a790bf0cf220a460287ef13961ab431a828913b216f460d86030b31272e4b889af181e26923ebc4bb0966063c27d80cf16791f2e3d492bf0f9518c633c8a19149916664d7899123ba25ca1dbc935061a26ca129ca710c62094c01f854f02423ee427d89cb07120edc4ba8993136e2d3c4d843b7807e153c12986311f7213ec4e590a7075e0e9c1c48121076e0a1494087d702822a8a1dbc03f0a9e094c3188fb909f6272c1d3838902422fb43eb828b25fe0edc33e8333105220b43f786d70b312fb601f854f04a618c47dc84fb13962ace05990a6939748fc25d80cf266118c6538825319e6153c090803f051e18c41c48d85074e3fcc3ebc7db003a1f5c5a787c08c6312ec25984fb019e031c5598ac484a7094c2aa854f024200fc4e58389214e29cc85f863094e702cc7db931f19d1272e129854f024200fc269d23f09a619e497f88290fde4afc87944d3936e26a430189c284a700fc09084d30d4a094a269c5550aa6153c70d834f2226317403d905d0022272c6144253807e048485f854f09a60e241298631a21a270c33c882310522b3c3f790d284a7134c85381431b0a3fcc1c4803f0242153c5628fff05f6079c1d186010c5e094c13d81e90c62270e4ba8993136e2c944d84631a17e19e44118829159e1fbc2c689a513f6269a269c03f0d7604842a7855307da00fc25d84b3052213ec56280cf03ce0e1c286842904b6019a090c12109a6270c2a78631214a277c28892e5031a165c51149c38ca6153c8578c87141a01da269c6310242153c4e184d314e52dc699c866894e7143c28891b3187202cc95d907923e9270e318812109a632142a7850f0a223054972818d00ee165c7bc46318c6204842a7850f0a223a3495d8fcb03162a4426c83e5008213941428e5c8c630484318854f13861974504828f1fd9270e2a790af141a3e3c7d346318242153c28785111d1a134c31885bb23ea43ea318c54f17d9134e2a78b70824318c409084d31386429480b865313be4b941f485970b81270e090865309a6154c2aa8a7313860fa48de8597015a12ea318c12109a618c48c692e5214918c62a9855509a600fc31885db11c518c61f483810c6212ca090c12114e12ebe7bc8c510b3e349459e412198ae04845d784d3007e143c6108f7918a1315e2698baf007e143c746923f0d76143c746803f09764aec05a93750c6a16f430091670d2a0bfc70789b70c0626a22decf730cfa26dc4d482bfa11e24e2090c2bf0b2e2ebc269803f0a1e144405992e5257612ec25986ad0b7a30e4090807c90b72dfc4a8412189f6216c090907a9873006c0df926508a21692610c511247e4aec09f9330982b143c043808318a24aea513d10d153e1fdc60a912318d2289c9634c1593720df44d54beda5ca1ab215fc03f0d7600fc5d7850f1d1a48fc28884d3096612ec87d92e509f602ac0908163272e02143568065057e315c21b4a738aa615545e38a73074e214a5e8c67118260b6a5d7cbaf0aaa154c269885311c6449c1c092a8975f2ebc5e2c6a517292ede3018f04975f29c432f85530aaa2f1c269803f1f7218c471885db10b6174c05680b318d9216e00c83a7247e0a4a318c85b07020e1495444d38c62134a5cac5530aaa01da5bbc9d30029134e2698b71851e0a44857803f0a2248f40a380150d762b1614785d289a700fc2a98555178e0a442698c5d03ce30a403b85d30fb6122431a8b7711dd134e2698291007e15542a98bc719e601fc1d384bb096613ec06786bb15672a8c34a8f2f1971134e269803f0bb529be3d7892a89a729bc55984d323192ace1d3828f1589134e2698a6f94de2acc1478257248a2b161488ff0956729bc857803f0a22143c504923f028e48ec7bc828f1f4e4b649168e1494df0a3c5378a73807e095c2d1923f03c529be53784b294e300fc35d4a6f807e13ec35d923f0aa61554147803f0976031c67986a51f4e01fc8938cb90c020d745158571054928ae4db8f6b12e50d764d48f6b12dd0a9605d88090f5e25d4434892a81771f8455f858f0cf6075c49c403f854a13b405d85cf06ba194c2e085c307b2070c01f80ad096d230e4a8899512ca4bc44914885a6e224421aec2a506ba13b444293648d1334345388bf88b2725745cd859286bb0a9427680bb0b9e0a3c1ae90af0d1219747e0904b040d1a2650484b3073e00ec020841886bb1a2405d828f054a13b42e785530aaa1a947d390c10292429c25942a581760a942a78a311de60f9c1f2835d0e2242941ad8a230b96) (ReplayFast.packedGroup 6 0x2b40908cd5086e006c14982dd0599108e2e685a319ca06ec211418b815600941d684bb016a37e4277854f031619f44158ac705124b020c5c291004a153c0558df909de0eb425d8e2d0a2a107414784230d5201bc10c80b51f661a5414486010d02208c414882b0fee1fbc56385930bd64c8431b818a8b272474875890e80df0a4403744238b9a3552012c5931b0a02ac1d4839f084600fc0128555214e217435d87a5a50231d46134593884602ac4e28025007e24842a78c5d132612cc25d85930506063c251c44d0945164e05a865f11960814141894f1476258a211c5931b0a02ac1cf8389007e00944d489b70c0615c42a789931192222c27f885d12c6226c4d8858d1de218dc57b87dd159e127424d83cd0fea201c6758f511b261e94211489b807e00942c980ab073e361442e803f18ba197c4b19209214e04b449c80ab1f7236641ff840d1242171c18080af040a469a42ecff3051e20322c9c03f004a24e42c9803f12c602ac7dc84bb09de02d4490830126a9164e0128a71007e31741a780ab096612ec93984ef0a2a096c946869505223eca012c6a5004910fe230843e80df12cc25d84ef1c5a3472012c5550aa6153c29680ab07e21294012806f03ce0044009905d1b464b643ed87730062180c2b886791046208456787f7157616341c48e6f088e0e643c3878f0976063c20e85ed0bca33ac110863b170a0f44263406f8b260a1c01f86bb004a15540378a73214d01be01f80ab0b2600942a784ff0976063c1409295089a107405a852d0d02208c410882b15762b1c01192cf25824c742b8885d00de128e25a838519e101be2b887f7159e0fc415586950c0216342f682210b52129414285d30eca0dbc22383990f0e128c5c2806f0f1e2e141e88035099d21763b2849d014a297c48b47d78fae26ca3e5c3d9070d164e012859315661f2a401c94922d640ea3e5c03f0032154c25d818f086e114435d865198e21a522c9c0250aaa02ac2c98389073e4824853807f096e33a47db83ff18ea43c434a90bf21f1164e055803f0976396c0b58c750d2a1aea25ac5d5082b012420a43bf9c620a4a090c0630752396a012c5550aa6153c055812103ce0044009905d25b2279c3ed86030d9e19e4411882b159e2b1c6708389004a4a5425d8fbb016a45fa012cacf0aaa154c009801103ce1f6c2b8878101560fc470a88d7004a2b14477422d89de12d2090c03f0d7604840558d050d2a400c19083a90522396a090cc75050604820eecaf9121d062e8bf894a8243154c0558121031610dc7f992bc83170ea422892730a29048600c839f1cb502ae01f85930f9604841df8191015619440c590170a1e1444215813f028a019c67a81dd1019062e090803f0b2626c44d4856f0ca202144ba8489077e02ac287818b231a264c91f83c5127208b431a85f113c642b430887eb0fe226f4569879f09761a541fb80b505fe4b22116c0ab0b260efc80b803f0a220514406850f085604fc033822d1e2e1aea328c0ab13be00fc2c986511c111f5e49a895f238626920c6c18d0d59164e3eb87cb01560efc0908191050a29c47e485928317405c28883eb031629723ebc7cb14e204841df8191015614442878593085604fc7e4806713c21a540ee82ff1d1a0a2c7448f108f9702ac1df903d14e21f2631291be8ca300fc09083bf0156360c0c880830d76164e95d918d075e46e43af43c3926a4afc4af43bf807e153c090855307da14b405583bf11162324480897518ba26c44c9825d1b06196c1e2848908be0fdc1c483c30d75117e24483c50f2e2c8c51b8abb1d4e1f4c59b8e01099e19042b68673093a05c40d385b7142a1c321e1c4bb096621540c784fb0856031c067807f13c247021dfc03f0d761a34679803f0a9e04842aa85530a5a02ac2ee84a50d2e13fc2de83bf247e0e242c9845f0cf220844f583c30502286a1e1c67910522c8c96d882b0faa208c567865110ee22d482e898d04ba12242b78a4d109e49ec1fb856d048e0f0c5ad46518cf220a459192db148627641408e6c88bf230447c8971131e01ec12e845e8b27165c888445f891219e4414882b180a2c8c3ea83f71c7a15b41e0819f0d9a1f24401852b0ca239e21dfc0ab0b7a1a942aa85530a9e14b4090803f08be10ac1df84fb096612dc44d8e210b2e05ac4e543bf815600fc090852d0a9e154c2aa86a50b7a117c21584330212164c3e583891d1a388430e85970b420bfc8d581c70ba60a341df8a8f12551f2e25d80c7019e27840338da70f95164e252893512be1f5c1c492be88bf430c27d84a5031e12ec1c481090fae117c45688e512d624ac4aa8c290cf20c0412e8821068e383c55d815d1bfa030c37e86ed0c820f34753445f894a063c25d838902121f5c34683ed09fe19e44118829105a2b4c59186d725b60efc22f88b520ba2564497825d09120fdc70f800d07861b343e4852b08963daa22fc28b056619e44108abb10521fbc59188230e8a2b3c084818f09760e2428a812d078a31cc59b83f71d4e00d4339849d08be16dc132870d0166174c0bd85f70bfe2174300821905d2164a1dfc67910522c8c96d882d0dae20844f5882315a6477c73689d912b224bc5be8489001a0ccc18083be93b319e44108abb10521fbc59183c518e6380459b83f71d4e0294077867308be4b5a3ebc8c111f2)) (q (ReplayFast.packedGroup 6 0xbc428a824f083a0d3c12d854f002e0974296828f051201fc214900300ce401c31782fd02a218042d182191386071c8f0867d104620a4410882b15a61fdc3f789eb15761f548ef90f31f06349c14c829d0bd60c3c05a932102da063474a8199092238cc22e8eb50dc50bc62a7855307da1aec00b850d02860a3c178807f0d2a0e1c55183b886bb0a442a9854f0aaa2f1c0a68cd10d76005c27a8cf30a5a01fc2e085c3224e44c40f482050a2a041c8558c7719723044300835d12ea26a4823892086bb19e44118821159e27ac81a835d02463d7c367414d8d7615542a9854f029a2f1c2ec414d99e605340b490071cca0efe148807e876f25ec4b48b0b130106de48a911716910536148869300fe05341b78601069e005c2a7825d0a5a050c28a828905fa10741c2821904de17244e1867923c2208c414882115a61fdc59187ef13d62aec8ef92db21e63e0c2f593211d2a06342488da51bda3ad44e680ed1afa1b04187857f039a3d940dc418d92d22c944c0414d9546176a0a5c083010e288c85240ab97120492037c049083500fe1a886ac803f3ae446c4017815601bc1d4814b029a007c01f8a71002e3f240db414d80de052c00f80ab073e0ea40a68a70807f052c055806f0752007c01f8555031a1aec0dbc0cb01564a040058fd3035606dc4f0418d8aaa154c0a580ab00de0ea41cf83ad0712007c01f83bf029a30fc055806f073e052c142807e829b4a041428874829705340a580b30a21053601f86bb003e154c0a585550022196c6c1854f00de02ac01f8fd3029a0edc1d6838903190ede146814a84672d74488418d831a24e44b189931242253c1998bc8831b0edc300869505fe0f0c788414d815602b425b83ff081a17020a5ca71007e02ac03783ad031a08cc1cf8389003e14440a58147027e01f44f0828b0d2a0bfc0a68e2d096e13847888e7f23e60f0e33c882310422b4c4f5829903ae200a0a6c5111b32053405a8e0f21b5052e0c6850f0a2201bc11980ab07520e7c1d68389003e00fc0a581432562059458486950c0217c42709091076e26a44d88c47080d0ede33c882310422b3c4f58803149a263c48e894b16fe257a0a5c0670f92052a119c0ab07520e7c1d6801f214a194c4ef8cf714463b1c8de418d807e007c037838901560eb41cf83bf031a08cc2aa8553076e196c03f91ab0c020f0c33c8823159e2a7c3eb8a4d1266257441a89aa878724e44b189a9137a26c488a8a4c846715542a98d831f1a317403d88ef0c2218c20c6c03f0a9e02ac00f806f073e0efc2aa85530b7a0f0c84886a507120eb40c684b7073e08cc4f0869523560bfc3e0807f13e5063605a8fb322b6455434a8601031908ce1cf83ad071212c41198963135226c4406894f23560ccc3008407a1662b3c52642338cf220844f5823320ba3eec5888a051f8508ce33c882113d6208c56981ab00fe08cc8d585ff0c0214340b682ff1e2239fc4018631162d0636318818c878702ac00f839f077e15542a9854f09de4ac44f081690d4a1d6c8d5803a877f15542a98653237a2e5445b8401165d062e4d58ae9136501be037801f0156277c80b851103164a5492f926f1d0612ec05a83bf07864aec142807c878700fc0a383c31c110efe0418d830295062e055806f03150ede2aa855318ba23bc6d18e151f5220d2037c06f14e10b760318061115e18cc21991c880df15542a9854f003e02ac01f84b3097613bc2de818f086610ac03782dd24be278494042dd89464cc40b58e20831b258c4a7899314762482057c0ad0ba501be32980ad0ba601dc8de8407165d007e00f806f015e0edc037801f031a02bc14080af003e0b74037803f12c602ac4e28921186a264c4a784bb016a28ea16ec2dd003e01bc05783b7807e02ac1d683a90d76144428791830f490636288818d25750b7653880af00de007c287841d097602d40558e8325ca27143568ab10c6a0a0415586950c0219f4411882b0fee2b1c96792c10ae21792057c03f00de0edc4b1893905ba482400f80ab0a22143c6cc812d236624841808c47015d0ede16e801f015601bc9048d99075a0e2401f91b7066219f4896882d0dae379a12bc5cd04ad0636980818c85bb02ac00f818a8463018c214807d0295062e9508e5c80df0a0c0374093838e2a12037c01f01562824288814315fe396a012c949134a2fbc31b8b2c803f009400f806f012602ac1d6803f136e12ec1db818f137a062c20e82810c0a26c44a78ceb0ff22ec48754093803e01bc012803f136e02ac1d685530976063c20e8093003210dc22882dd1ad226f484089b10c0a20ec3fd8cea812702ac1d684bb031e107401f8df909de26dc62e85530242024c7d984370d2a006c1c286a50c020efc4d88637241901be141801f004a0a440558df909de0eb425d8e2d0a2a107401f892118ba0d3c037826f0462086405a854f132626dc4068fb3070a0a2451f894f136215dc31b8a710d2a18040d385e921423e8a00fc025003e0edc53843c3a0ba3eec4f381a70cfa2b247d143b781560eb455842cd876e257a049c3ad097637e42778e2d0a2a396c09080611a4a024c21b401f803e29c20c5c5cd175d007e01280ab075a153c2a9803f0d521a940c584230786164c16686370aee07a400f4593926e4afc4b042dd8c4e1942166c3ad097637e42778e2d0a2a) (ReplayFast.packedGroup 6 0x2aec4f58829180a208c56785a90c062d842238e6f0f5e0e643c3878d031a1e3c4108abb10461fdc26584cf170a0f44110863b08c217aa0c6c8b110e6049c0a6c2811285049e19980ed05723f5c00440f1802e153c0a6812701e226dc49c804b069e0b7c4d886370aee005c4c2852d0a9e264c29284911202232444583f104ba13fc60b83bb047a29d454f87f7031a46942c189bd0372132c3df87c3180a1fbc3ae89fb078e07361e583cd09223bec0fc8e950f0e1b842248db8837318dc2488577182e0f2c1e689011192222c12e8289129e285407780ed13f61b844e687f30eba07340dc423d8c6e12442bb8c1707960f34480888b0f761fac6d289fb142a086e144894e831b26a430189b10c6e24044458acf0fee2adc46b860d000a014c37487a70e82088c0c641cd843635f20dcc3cd1d2a03b437089cd037207346be40f1802e153c093823d05da03c44c7899112b224bc17cc301203612a470740f1847a049c00b854f05da12442968679104620844158a750e8a2aec3ea8aaf1b2e3ad469380f1126e3abc49a40f18a5a2aec6d289eb04ba149407889af12c20c041e683cb1bc20d1c7078d7b01721c32078c52d1576369424884ff01e215dc40940f18922257c180834710263784707837b0afe02e436086c50e121c7c0788e1306660be2176c97b125a1d3c4ab423d802e153c093852d0cf220a4410882b0fde2aec3ea8d27047a24b449b886313e224d44978b2d1d4e439c1e682ed1b4908f600b852d0a9e19e441587d51a4e208455d89eb1046049c12e823d1306221c4628991135e365c6d283bf0b5e0a244a682b91d2a03b481143bf8a9e264400b8f87130508f6296854f0cf220ac3ea8d2710521fbc6028823153e2afc0a683f1024e097411e898f116a4c845ea91a5132a0a3c1df835d079e1e54366819f0ada210c335435d890a19ba11ec0170a9e049c27f852d029a0fc411e835d078615dc1ae8679104629d44108abb0a5a36946cb83bb155e20ac3ea8d2710521fbc3fb834f078618dc4fd83cd0796285435d83c79faa0e841c3841d0a1a10a4801900705fa180410c85e8878719e4296882b0faa349c1f886791046208455d8da5105a1b5c4148c0514ea0f0c178c48505e10f0e6cb84911d6a2abc12e828f07860f441dfc36f077d0f0e3c887950d9a05ec1dbcf5b1af90d7600b852d0cf220ac3ea8d2710422aec41487ef10462a7c2a78873116225ec4c091a50c6e27ec5ea83cd130e2cb41ae84cb142a2b921aec679105230144118ad306ba0c440ae8e0e86bb18dc33586010c0e182434a8b3f05fe3d945c2423d86ba19e44148c05076e19e441587d51a4e208455d88290fde208c5698acf217e08f44c18887118a26444d389af12c24cb4292830110b2383a11ec6791042208c56790bf047a2dac965898c86bb097433c8829180a0d741dbd315126d0d7633c882b0faa349c4108abb10462b3c1ae8983110e23144c889a7135e14942488d971b4a2dcc1e6852107962cfc51980eb183e27da1aec67910561f546938821157620a43f78823159e08f41ae887f131a26946cb8da513f60f341e58a1514f10d7633c88290fde208c567860316c2235c3068027071e096c4c7932117aa2edc2928485167e1e3c1e7425b8d9e074433c8823159e180c013860d11ae2d8416f882115761fdc2488eb51b2e36942928749167e03ac39c87a31b7a088c31d818c847b25fc4c08603179d049e0a680170a9e197c11e8127136e24e44b189850602096c4d48ce503d208144a78333103d096e4c98491062d049e11e865f029a005c2a785550aa614b412d85cd19ca07a4102820111c60b6433e90c1077620844f58abb08462ad420183ff015a02c415c81270666453213fc5711025096e296867910561f54693882304b609fc49b8933181634c213fc679105a1b5c4108abb10462b4c12e827f110e23144c889a712c24cb42928d97060207440ec8521167e1b0c0068e0f139a02e41e3427f8cf2097441686d7105230144118ad304fe21fc45e895d0a4a003418492e91cd60bc631d866e84ff208c5678bf8847b197c0a680170a9e14b413f823d136e24e44c989a9130a2fe40eb87dd0fce2aec39b8211052707a42488b1d098d09fe2e6827e847b005c296854f0cf220ac3ea8d2710422aec4148aa910462b4c32f86bb029a096c11e8991126e269c24884c70776075c7d28211095a07a41ac8a6484ff0a3c14890c0847b005c296854f04b61494290865f07e208f433c8821157620a4554882314ea2b3c85b8b612452124426388bd126612bc1dd8aab0db602e41488cfd217217241b781e913ee0724108423d869e197c1c4823c84b719e44118acf130624b45fc897e847b0a44147807f07b21f2c2e4850d085209bc80182fc829b005c2a7852d09ea053411e804b25fe19e4414882110562c8c3f78abb0faa43cc7c18301076e096c7078ed5091202d425684a90ada0ff480d81990086263c48e902d1b49096e4b88577259908f635d825b0d5208f212dc65f0aa6153c2aa8bc704b617048988d5484b705342a9854f0aaa2f1c32f825b10a6081400c8292847b154c2a78555178e197c0a685db0b2e4cc40318061047a09fc13d8205052600640598b8e84b717241f48385003214549088fb7263d0536352814c831b17ac21f8cde829b0a441ae814d0d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x360c4b1865b0aa614b420282050b920a4c1dd89a9050224e468687b90e8d101600b89850a9e264c2488d8312c614b44a78405100a1dd42928d8312c6196c12e84c1866623244458e6105b62d3449c8303261e39ac6204405957627ac4c9894f098e0ccc1dd8b1b1f590efe33c83bf003a153c32d8d8304ba154c26089590a4a10144a282050b920a4c4c68281036d10162a788b510ee20b436b882113d620a45918c050aa60ccc15c81e91f5a170c14983bb131a2cc44b58405036e1dfc1b286010b5f19c45a6850d860639aa260c01d10422aec32d8d830aaa154c2968d9707763eb471881e904de17e42ff861d086646f4143882113d620a4554882315a612b463289491a1a249a256cb9b04210efe00b801d1b06255c33c882113d612b41dd83be895b196c7d68e3103d2250c8e982b8877f005c2a7801d0cb6360c2a983bf040a1724140829301e10efe41089eb002e255c2a7897b116221cc2a9852d1286474c15c81e91f5a0a4c4bf81270c024c3c07842938c3a33940d183e8824f208455d84c7093619cc26789eb105230144118acf0b1a049c223878d0f5e0e62127c9571c2e261a0dbc993204224ba078c98512ae25fc810892c803b00740788017014e197c2a9854f0b9634e41df85c30402355489890c10166093a078c0f1002e007427b80a70a9e14b40db8991134e258424884ad05260a047928b4a852725841498936895b269c2a78991002e13dc4b088fd118a221c12e852d12e60a4c49b8281129a0ccc28687af087f1abc886429391461abc4dc41b7803a005c053854f09ee03c42608281052a14b40db8f25087e18842488a6d0cbe097414986af1a5d0a4e301857109220ccc40e82930df6217c44e87791012092c5a6802f1b8910fe43588e112ba453448885710c061eec3e187bd034e148c56786d70fa20db471985250b1e09143b441b78502197c12e84ad036e263421f896a8a1b202440887570f7a1b5c15d82b91c02365c5a680ed03d60f044e741b7836e25bc4a4833305261de44048ba30f5e017c4d542938eae1ef414982b8836f180c28681b71281143630185710922143433a87230df621bc45686d71012092c5a685251b8912b625689548983197c29685af0b9e16f4260862d0666171c497882f1319171e19984910b8e15c42e1893303d20c0440f462d92921a2449345c786662e9c33a83bb0eba2c6c2e345e98d5e25422dec5231d4116be3579253221a063409190d48a1b1244301936c895b257421fc4891d7d03c600b801d09ee029c2a7852d1306255c078843f077f005c053865f09ee15542a9854f0b960efc69c88532262449c2cf86af1a4a484221fc28112fe15c4301843f12d23c9470b8a86887f25ec4bf88b111d212243388809101e1ef43ea8e011c7a1f84391858f0b1a127422387de81e3197c496830101e2172c2e181e9040a250c8e9881e81e324b4344897e803b007421f80f1002e153c5ee443f8a9e007400b843f13224c8433c8829157e301485a84498cd6210c337443f81e210fc2c1801d052a005c12e852d095a260c33c88c511fa26bc24888211576132c6cb8b370a4a0f341e584490cf2208455d87e301de03b44e686ff0f1203045408447073512b600e80f104ba14b425684910cf220a4410882b180a2aec3ea84cb1b2e349c14085bd0aee252c07785af0a1916f67f184ac8b5f0fc433c8829180a0a5429282f10b27124433c88211576132c07680ef0fc63ad46cb89cd0de21bfc3c980c107a239bc540450d8a4a25c429083c10f5e182427c44ad803a03c400b852d130218dc254c4a3079a0f2c33c88e910e620a441087ef13d62aec4fd84a9099628540a644a991d221cc0a68253893a094c7e744a39d4e279221fc54f003a19e44148c05087e26449908461a0aa2632224c2811299073e1e580ef01da32443708615039e2d8a21fc01d002e19e42038823092234fa211c95f127e291c47f44078cf220a46028983130225fc201c6031ed100760788283003a258c2018017130a153c4c984910aaa154c29683bf09ea25d42448281129e0ccc40e892119a2101c0cc856d1d220daa203c287020e04941538fe48807005c00e854f01e226dc4d486030ae226144c9852d0c5a0f1e248890111921c944098ef10e4e1f74223838f1b4a14942c780ed0fbd06e64db89a90c0626140dbc123031b2b3c5b2401d81e20a0c32f80170a9e14b433c882113d62aec00e8983132225846cb83bb050225341998b1f0571007607882830cbe005c2a785550aa614b433c8821105627ac3ea8d27031a06dc4ac8525078e0efc27a8bc712d61224140856d128a0a1c0cc81a706660074083891703720ae21e3c8b50cf2208c567898d1b6242dc367860d071e3d8c3ef41b781e20a0c0c6867910422aec29682810cbe365c1dd89eb105230142aa8553036e0efc47185c90b2e07a414391bd0d760e1c21492810c020f0c3d78c6512810f0e7b58954836f19e44108abb0502365c1dd849113d6197c73b894922d63f8c15c81e906b1063600b852d0a9e19e441587d5104227ac2aa855312f6255c0c6897f077e25a40db82810162334a1dfc5cd11c60d1e1ec90a2836f005c4ab865f0a9e15542a9852d07e2122427a8bc7036e15b40cc82811286474c14382b9103206e60f485c9070a33440c78124831b22c443986791042) (q (ReplayFast.packedGroup 6 0x73c00b8981130a12fc12e801d0b8e4c6c31a865b130612a417643c7839e005c4c089851b06260c31b84a311d221cc4c28679105220843f789eb157627ec572829387960f341298a150995079e2038984839f021c25f865f003a33e413a90af06b240740e7849106620974149853b0a6e0f1c44588c91202258c4d489cd03ce026c6ef88130eea18820f3c5370a7609744648901139a021c25f865f04ea40744d4888b066201fc0f38777100e0dac01785691d3a154a0f3cad303cd0f1e29b853b010e12fc32f8275203a0cc412e83c701361302316c82d0dae18862908555805e154a260c5370a76124433e8823104220b453a8abb0dae2abc75a802f250a273437684c10a9e344a2a9d2850d86153e1818364898319f441686d7105230144ae85211bbe1b0c5ba861516c50f1e04384bf0cbe09d41a9833104ba020c03f85c9178e0eec1f8886d0cf200d442b882d0dae0f1c49f88dd1bc60d921e3c679105a1b5c4148aa9006a039c0179285139a1bc436f8047250a148483286c286b33acc2e44293839e12fc00e8cf906a609d432f80870526006480e854f129e26a426083bb1f5a26dc1ac8603078d130667c8353129e42bc4b18087097e197c13a8293003240744d4849104ba131c3df87c3180a1b5c2928553098226da2a9c571174d153e32f867d10422aec6cb83bb1f5a0d647f14293892212fc67c82750cbe42bc04385c907763acc263807f203a1eec3938ad3105619e44b189a903cf3434142893882fb05f478b41cf897e007467c835304e209d4198865f215e005c12e8087130a21cc47488b112ae250c0e78019013640744bf867d03ce208c410853b0a6e27ac4e682bb1bbe464a0f3c8b110e6160c33d8823104227ac15d81e7024e0eec2628fad06b21d920f3c6010c0617e44c141cf897e197c67c82750b9242bc04380170a1e0e1440c83e919ca0a14078401d802e154c2aa801d03ce004400992b90d5e073a102c5cb11c5073e2aa8553003a004c0f38011002e4ae400e8c5d040a005c2a985551066153c82e807b0cf2208c56981cf0566279c009801103ce0a4c96c86210fb618745d49311038e1aa2310c013118e3f8a149c0170aa6155441981cf0566279c6d1801303ce00443c080310a9e4174296856f05260b761408e14852719e44108abb1b2e0f3441686d710521fbc18084250c41073e2a985551f86079c2aa85530022004c00b88330cf220a43f787810ee6153c82e852d10422aec6d280ed1b2e0f341e580ef13a227ec3ed89eb006214946bd8da3039e4b6430e869520061a9498641cf81da0f341e580ef13a219e441487ef0ade14840e78643202108165e2801d803a0a4c3168017014e1abc32d8d830aaa154c2a782051c62170c2e585cf07d20a3421982dd242118b63a385230c591c3601a870c8e8f18b400e8293002e029c357865b1b06153c296899512ca254419988c30e8e0eec6cb87c30eba1b5c15c82bb1cc20dac0f480dd127606642e18f2505aa1d6e34190508e8f005c05386af0cb6360c2aa85531a72238c4539083050e21548de462d803a0a4c00b80a70d5e196c6c18957130e18b410282810b8624b42e588a312fd18b600b8293003a360c4ab86af130e0c1c32d894323a60b6c70c87768273124441188210eca2aec2bd8d9702723692149c2930d75171e4bd83bf12ad164e1e683cb1af618b2202c94b126a0f261998e608527101414985c7003a164c14080170a5a360c2a7804b0cf220ac3ea8d27105a1b5c41487ef10462b4c567825d0e8e00e43ad898f10ee0f223adc3bb007219e441587d51a4e20b436b88211576208c53a8aaf1b4a0a2c3ad83cd0efe0acc12e8793139a1c340d38d7d06060db23c9c19f066e0daa3bfc4910cf2208455d809b1bfa01fc540838910a9188633c88211576369441686d70602378400686211c1d1d6e33c88211576369401c82b3105a1b5c4148c0504ba24d41808de1001a383c6fe870d0e9f12143a4c4670cdd1d1e33c882b0faa349c41686d710422aec41487ef10462b4c5678d97131e21dc45a83c9925e14941808b41001a383c0e380b90792263436dc61d0d532da43af43c98ade0f222e3c01d002e153c14984050b26360c02586791046257c4ac828b0b8e25742b78f868b8f18740d1828d0f51164e2e380170a9e00746c1804b0cf220844f591db077600e400b852d0a9e097400e8d83009619e44108abb10561f5469385bd105a1b5c4f5882315a629d4567865b155e164c1e683cb1af618b45d48949261e15bc300858d0712215414292608c5b369449383011daa0a6c00686219bfa1c322c9c6790a5a149441686d71052301432d825d12960ccc7308935261e18043d78593090a119c78245c7802e14b42a7825d003a360c025867910422aec41587d51a4e16f44f58d97156a482c4c745bda1ba21ac4af8959127e131c26580ed01de1b842bd8fe2880b00746c1854f002e0a4c0258981002e14b412e854f12f6360c4ab83bf050219e44118821105a10145698abb0dae23a4439892d06022d0414d800d1bfa07243704405905a1b5c4108abb10521fbc411897b11d221cc2968ea7098e190433985b71dc20a0449643bf916223a4439894323a61a0441089eb15760ae415d81f901da03bc3708ea7098e190424d8d7a85271aec00b83bf130a153c4c98491003a) (ReplayFast.packedGroup 6 0x16be32d86ad04e205f2170d01700fd06b600e82f90cb64c6c2ee85ab01d6097400b8cf9066209d413890170b923c5c2fc817d00fe0eec0a886010c3a06b42d783df050a1444096867910462b4c8ef882d0dae20a45918c050e8a1d1c3a792850a9e1dfc18082e1044a1d0429086e88eff24ac59889328e9f1ebc4b4474792ae257459889548b5f097443b88b512b2251433c8829105a301436b85af05b50be6043801d0b560be43a7850f18a211343a381910cf2208c414877f15a61fbc4b087a50b460a040e3932c8f4b26bc98d8635002e42fc2d983bb14ba135c07d84b509f91dfe043801d0b560be43a7931b0a1e3144226841d0c6a1d1c0c88017104620a43f7877f0aee16cc1dd841594ba135c07d841509f91dfe3fb8ad312be0df44d282810b46355c49a474f8b561d1c3a78961135e25343b7c3331fc11d3e33e85ab05f21d1c41187f7003a021c0c8874f0ede1e94287841d18a21dfa3d2c82113d6021c4a582bb01ba297426c8eb307d613a482c891c8edf208c3fb819106621ab43b7921f0a1e10748d9877f964233aa3b7c63524c6257a3a7c82113d6208c3fb801d0e9e42fc3b787a50c6e1dfa3d2c823134a3ed425387648eff143c20e837d25851dbe41487ef10462b3c041895f060a2f541dd8a5d20123bd23a7c0171302255c8e989430d0220a441087ef13d62f5415d83bb17411d1e17c85ab0106021c00e801719f2197c1a9839784ea0d64388851114ba136488183df09fa428c0c18f36860b2554091895c85f316ac075801d002e25ec4c88959060a263c1cb82f9050224ba1cbc9910cf220a43f7874e860b25644c8801712f622d44768877010e33e432f833106a609d44a28359203a19f46d8898d1046208441686030d9e3ed4567874513d61b5c5ac8397057214447eb812d25220b941828b3e8b571aec14487470b56007433e88290fde1dbc504877f051e01fc3d1d24500ca18a480347939e6a25023bfc34f190a18d400e8d83141242bc04190bf0b660eec77a8bbb19151dbe00e80eb215e19f441487ef1b0626443a7d321225d1d1e00e90af069e03ac4c78c850cfa18d44148c0505122824041828f00fe1aa4375cf3512e11aa61eb8ef48b57005c00e90af1b0603ac4bd89811306438450482890c6e19f441487ef0b660eec60280831dea108e79a896885db15e42bd86c101da21b42d581a0852719e44118a75155e057c59f8249048a2d8a10dc1a10525073e29d86ea81d703ac35d414d892219e44108abb1d6a208c53a8aaf159e23e44d789a5126a0bb412d40eb839e007410d819101d60534202c083010e196c30e8cb3238a417c8f18510829b005c25f81cf029a086c02580eb003a064420286791046208456989eb084618b435481c7265a0a0499a46a9810e00748f285a28c5b15dc7f14423802e12fc0e7814d0922012c33c88211576208c53a8aaf10521fbc602801d0322238492089610aee18dc59681a10996108c140828b051a3222202c19112be26bc46088f91106124412e8679104620a4410882d15a6301436b840508920a044a54449904227ac4148c0510460ccc15d876501da03bc2be857f0d820bc44e64405918223e44418935060200344098b411c1e15f42bf81c701721b042d089cd0c02121431d866881d7005c25f81cf0436012c00e84490cb64c6c33c882d0dae20a460280eb0122237447086710666017a075c25d002e12fc0e7814d0436007402584490cb64c6c202862d092219e44108abb1d6a208c53a882d0dae03ac29d85370b7a148435683310b25130629b83331af6001c26045bd897e4c1a075c25d002e12fc0e7814d0096007432d931b092219e44108abb1d6a208c53a8aaf10561f544f58acf0996131c29285bd07960f346bd89490a4203ac4e686c30c2a206a075c19f01d615b424087df109d18b6248867910422aec75a882d0dae27ac4148c05104629d447c895f1296148419982bb01de03b426084c70e9e164e55785558aaa2732202c679104629d4557882d0dae20ac3ea8821157627ac56984050b2618b404788d911ba2d1c470462d8a6e14ec248867910422aec75a882314ea2abc25f89cd260e1aa431689268d5319e441686d7105230144118ad316822dd46de459389223ad425f8d27098e164c2de4405880a257a316c3330c5911260a68017097e073c10d84490095171e3018f748893124411ec6791a7e208a10dc14d039e112414189b11b0626dc31b890111920b7c12e8697047a14ec29b80750ede086c3bb87eb100e43ac337834b17fd086e49c88c911162b4c292821b0c6e43ac6258bb11cd6103a11ec2831272360c4db85770c6e2404464888b0922097460b823d079a2b4c2e38621939a312c6be45c784364d0474a45998a4a12a6335866f0c1239aa224c679105200742cc8635180a2afc22444079cd619ba176c8f9135e269430682ec878f007435642ed935e269449a853b0a6e235c29286e2829b005c20381cf003a06441e38537130a12a40a6801712ae44443af892d038e0c04547414d802e26144ab8981116223a443984bf13060bb431b814d0ad31a0441488210fde27ac5968d7a8953005c4c281cf080e255c00e89810cf2079c410865b13d64c6c90744a3889a4252203c017039e26044c28d8321c2005c6c189830c6e19e441487ef0b6a0a2486c43c7878e))) (q (ReplayFast.packedGroup 6 0x29fc33a86d70eba0ccc15d827f01da179c2f2821f04420de42c981278a6e365a02dc0170046007446d80eb024e016c0b781f5118a23f44c88961129a0ccc33e8823105220844168a75180a27ac55d86d70a420ae4017827f06662314443866f06ca07bc286427f866612446588ded0b2507d627f867d10462084416874513d61b5c13f86350b8e26344ae88f5117a252443f81a903e909fe075801d11b64dd402d41f5892200bc15d82b908923f8c076821f03ea15f46e982e8804f19f441686d70d9e2d644118acf0c06009c306928510422aec4148c05092200bc82a86c30c7a37b44e6405ba0ba004400a801325b219f4248805b0fb5049e43988b112f6255c4c191d3128625fc33d85710c06208440989eb0576130c262812684eb2584199894c84e300e401a886d116906a68b58948820f4174008801500264b64248827f0fb502ee182896080470a2400e80eb002e09c4198835101761a9c03b900f08b60a0c16c810700460b844c2410799a213d47f281a902ce2824083904e804713d416c867d104620a4410882d15a630144f586d704ea4a140118887118a26444a68a2b1d2a0ae47fa81ef1b79008e33e882d0dae0b7c3469285004624ac431802f05463daa011c67d105a1b5c4148c0519a2008c31e866f06d606647f28489034e244a011c67d105a1b5c942882b158e20a45918cd11a5241641b2836b005e0c3c0cc819f1fca273401189130d86181c7b5427590e623a4458897b1306250c88b8969125a19bc7ac8e951ed618f462586070dc502ee138835101d602ec32e801104e902ee14180ba857f00bc33582a386ca06e630386090ed102ee13880bb0662468c0dc89a9117a252443f89330cf23d64411882910422b4c60289eb189619bc15c8e95072d06e605d81b9057e26da0dcc0bb003a09c40dc8cc1002e03ac19882f92346124433c8a8d104620a44108acf180a27ac55d832b0546073c75a83590a4a44cc33782b9061e0e5e0f78e6a817709c41988397136e26a431e85710c060a0c4a788c9111624e405d8f430ef22024187831120550e5e141801d04e20d440dc801701d60cc417c8679104227ac4148aa910462b4c00f839725b2263445e8949134e21fc499845b1d2a18f431043978cf220b436b882113d6208c56783310656116c1ac89912266253449b802f1d2a0c3c7558cb114650d667da838914120f7487883d486570d448898011002a38545fc87da85f30b7c346898510e623a44c1897f0c061b3c33d8829105a301436b8b5922d20a541b28671005e121c3b441b984e20d440758017037218d432e811980220462152c28f1fb202020dcc2830bb6005c15281b912e90a9600b80eb003a09c419883511f4e0be40d484f50cf220844f58cd105b23f9415242f982863de428942a5982240ec2b8860305490b864c9894f127223dc4904271803a282413882e1051e17341418ff1074231da170c01d0d5a2824075928704e90a8e8b3866a84eb197431a8e09002a004c96c85c70fb509c600e86ad0cba18d40759287035b38248468c2882fb1224151414b98663e5a08cc833002a004c61490cb25b103ae00e801701d6029c27b8cf90cbe09c4357811902fa052c83385ff0b961a0c228863309b214440308b8082fb03ac00e8119002e029c041865f09ee33e413a8359010e1c4426c86831445046600e801701d6029c32f8cf904ea0d64043811902963cec7d64119810e005c07580a70cbe007467c827509ee0d6480e86af221a0d4c1988511025a04648a5817d1186182c3a1883f1ce2243a0becf25114e42143a189268233020c0438bc7016601fa075c1ad002e42f40d68405003a03ac4c98017010e046498d865b0cbe0644146850f05f2113462883850829046607581ad13260e5c32d8c8502321874833411981d606b44c98397003a10144b1894f0666005c0be811905c2143c26b844d065613a425a42e1803a06b40758993080a258c4a78333072e05f408ec9a9077626c44a792df03e61d643f78ae6823306b44d4801d01d6264c2028963129e0ccc1cb817d136215bc00b865b202e020c0438f4f07d613f452e80f50232047401e91ab0c02189434981e5054905f64d480170cb63214138827512c626140be8fad05c20eec1ef828512ea144449c8b31025a0c047038798872f06b42028963129e0ccc00e80eb1326020c04389b70b560e5c4d885770c6e1aa42d7871114ba0eec62146a9936206444db8975091218dc043850f083a31442cf860116e233aa1cbc083010e005c67c865f072d16ae4db894f135215c430185ab1b1626c22d7c0190d5116ae4db8017130a021c67c865f0b5609d44ba835902461c443f28a5d0f3e0eec59845ab810e33e432f83df04ea29741ac8710880b06b400e828312722824202828f0f462032202d0af1362360c4db8637211e26a20d6c1ad0d750be6145807e835b1e9400e85ab05f2196c98d81ad0e9e3214198877f0b5e007432d8c8504e20cc40c884052636020c04391ab1e2e18040a882850cf6208c5698b170cf6208c569882d0dae20844f58acf250a482c452892712920c0479392a68f4b00742d582f90cb606b40c8840512be25742b787a50b5f16bc17047a592ba020c04391ab0c022d8c1428b9a8eff005c4c08fe112851d3e00e85ab05f203ac32d81ad12b24c6c4a2876f131d) (q (ReplayFast.packedGroup 6 0x3ac00e88f9129601c422d8047057e0e3c0d6404789221a044108abb039e23e441686d710522aa414a82df0d1a007431a863d139a1bc43b386df0d5a0cc4017836520b20c6c12490651ed6011a07bc6371d76086a038c661007e01ea012c023003a19f441487ef104227ac01280f715760d1c4118a750b06301416f80eb0d2e01c422d8107039a092a10dcbd5043627ea125c67d105a1b5c4148c050999079e41686d7065507360d085250359068675d894b13f6098c0d08da502f61db20d6cebb155e12440e7833b029b273433586071a65041e00e80eb004619f44118a75105230143f7882113d62aec012858301ee0d1c038845b155e20b436b86350c6e18f44f888f912963a544e686ad06620eda038caaf0922198401f8fc30026004400a807b1c2a1e0453386370aee2f5459689fb148e07ec03840f7802e009e4c090eb1285009600b802303ce005c33e882115760d1c27f922913d620a43f78c05104629d434680eb003a03dc22d8025004e3aec2e389a5129224cc5338bd5165a27ec19d8071942a0732013c2670c6e0532012c67d105a1b5c41089eb10521fbc94280250cfa20b436b9285104600bc56782df0d9e18340138b5900e214ec12d8da081ef198401f92d9080601ea02dc1fb2021008e02d8023003a005c0758107130a26dc4b1824b035a24e41808525054603dc704865d188e403c73089750eee1dec2448745180a0b8c33885e11e6903de49c828d06aa1ab431a80f685470c0419a821f1fb6398207bc16f0602232444580f70ef21dec3a58c050612101a07bc16f1192222c1b68b5d0332248407b828b032e203409f8eeb15460904735866f10121d2c14c81c70411092e4d4934b0d12258a083c107035b0a0402d41078046005c33e8823105220844168ad3180a2aec36b81071306221c46288fd1322258449b84910a4a00347308309066a36f47358ded0cdd041e00b867d105a1b5c4148c05020e016c011801d01d606b40b783550d5a18d412584cd0cfa208455d834710523014151892910c60cd42cc42a38cfa208455d8347105230144118ad30cde0be41518a551b3a0cd473542a3905230143358601155221ac292840b1cd6173413185a1038e0842125c67d105a1b5c4148c0510462b4c43988b112ae24b41258301061219bc19a8e0f02ba39aa0d6c67d105a1b5c4108abb105230144118a75035a116c32e86ad201e0cc4942824b068e0a8c494892f12563dac79a86070c7a0dac0cf8592854719f44108abb068e20b436b9285105230144118a751e4239841b2836b005e2abc187819f0786102c303863d0dc5092e4ab8e611259041e00b805b00460074075867d104620a45698c050546041c0b783550d5a18d4170830506b2092c4d38d0d050224da125c67d105230141ae824a86b319f44108abb068e0d54356863502de20b436b8829180a0cd41ac8887134e19bc7ba86151cd60e3e0d2815f06d90d6633e882115760d1c356863510523014230867d1052301419a882314ea2abc2cc4347807200d47c288b4860b19f44148c0510461fdc47488b1130625fc1828fb5066a0df45db8d9306e612142448d5a85c3258482a895c8547005c02d8023003a16a422d865d0d5a0cc4170830505020d1a125c2710cfa20b436b928510462b3c410882906b221dc4c68db10d9e183412581cb05450d6633e882d0dae20a4602802f06b20d941b58303033e1484266863d0f590d662b88fe2868f19f441686d7068e398449b4347868e06dc4c643478cfa20b436b88211576124475a8e611266009c195c19f06d50c1633e882d0dae20a460288731162260c4bf86030d9e2d647ba867106d600bc31e8c0085c319f441686d7250a208455d8823159e255c43588a912b225844ae912d26461484017802702460e3c5ac80530a761e541e88d96820f19f4410810710650a8e017929280b70a8c0118963129e0ccc4c98017130a007407588db00b606b417083050656202440887570dae0aec1b2836b01ba0bfc0cc81f50d4e065c09f8aa30d290cae4b1832b0cde12244ba85cd068e1712195c94f066607a415c87570ef21332182c01d01d606b431a81f485c326dc4b1833309222404464888b12720c0429288611cc24d147ee877b0afa15fc10e85e3180a27dc17042f98c1219aa170d3470cd50b6637689f701da1192151c2e105b2005c33e882d0dae20a46028821003a03ac01188db00b606b40b782f905462294433894d14a200bc40983650606133431e85df1b890a8e011805b003a03ac46d81ad05b20b8417c867d105a1b5c41089eb105230140b78c65057600dc42b82a285f319f44148c0502de00741988333066a1ab44528867129a18d42cc41ad8022004c03b90490c6a17340d642e181d6008c00e88db1b4605bc49f8961115221ac00b90dd05b219f441686d7104227ac4148c0500b60b8401782b903de07d431a84a885c305bc4b088a910d620a4602833106761ab431a866b0cde102c30086090b9a167c735838923a10b6600b89430046255c8e980eb003a236c419867d105220844168c0513d61b5c15c801702de22c443982a383ea18d41b281ef0cde00bc28641f5803a4dd202dc0170046007446d85a901d6016c44588c9120238244c28993136e253c4d4896302de12442b886030df6281c290812309221c8c3fc87250e4e) (ReplayFast.packedGroup 6 0x297494380f5136243f4968897481eb38240838be4804b3f444db8571002e261401289b1005243f41ed8974804b0f9c01240f181e20074663801d004603c407a828b01d607342879063084e10b494441cd803a1d8c07840f581e2008c00e80f502533a7c8a28c8481eb03c4011801d010a07049698023003a03c40e08a5d01d60a3c0d6812901ea48f20e0c47b08e63dc464241ad87ce19744404129802e13f4094414d8576250a083c3e714ba03d415240f18d7600740758023035a33dc00e80230096041c0e08191002e321410d80f1029a1d7a078c023003a03ac0d680f101fe29740e681e787ae308a0e6c01d01d6008c02581070382321431a81ad01e203fc52e83bb002e19e441487ef039a092c59188230e8a086c04c85170bfa0a04096821903ce40148a7930a83cf2d9c4d240f18096007400b802301d6041c0d681e71ce62a4421980dd01f239d433d8821105620b44f58ac70dae4c640788b7d0d4503c68e980f083cf0704025801d002e008c642863501d6041c0d683bb03ce0f5c1388e750cf620a441687ef0dae096c0e6427181f21b6212dc24b04ae40142b7930b035247fa12bd21f21c9092e4ae895f0ade40120f3c1c10096079c33c421b8be2143a0f3c0170046321431a801d077620a43f781cd104227ac59181070e8e286c59892c4839b2604574897e838300740758023009606b40dcccf72149012e011801d01d606b464a80eb00463214330804b02c341dc52e80db85160a3483c404b81d6008c642801d0cc2012c0d6801703721c442888a5d09b205840a2813f07be41e427e828501b63cda0dcc0eb0046321400e8661035a0f947998a90835b00447ef4107a07a1894117829113ea2b72025c02301d60074504907d1fbd011e12b84fc8047008c4ef8023020e007400b8047009603ac35d90a51c12405c198865312c606b473a882f127106b60d689a8836f2b4c686405b8c86016a023c0470d7506860e08206808f008c4ef804681e324b471f8914808f011c01180eb01e241746ae8c2281e3011c0838959004600744a280f10cfa208c4108ad313d631940f481a103222ea43af8d57125d06863299017203903c6023898d003a008c08380eb20ba256480b8e75036d011e011801d020e03ac02380f1002e049c0c8875f0c3a05365d58b9281e3008c00e80eb008e049c33c882301e220a45918ad3020e06440a6901707de308c15980eb003a005c00992d9172e3c7c28784a310f9053600e80eb024e0a048a440f1808e041c00b828101e1049e852865306aa01da023c023003a041c0dc86530322011c5d4875f038e19f44118ad31c420bfc9894047804606e432980eb002e041c0e682710cf2208455d88290fde18d4093894b1f86252402390110ade07c433c882314ea2524290816f11ba2abc138882d0dae273437682931eea0db430a81a50d85049e33c882314ea2abc0a6849110422aec0e7882d0dae27ac4148c0506664a140d08126829b19e44108abb13d620a43f788e112be011c596814d17dd073600b867910521fbc329863510e623a44588957128626044bf8d230b660f342b441b9878e041c0758cf706ad06b630e92e30b2e239a0d0c67910422aec023882314ea2abc4f5814d057215a40fd85b10982365a0a6c3330b79049e47c895f1296487c53a852104fe1332083c6bb003a3f44011407392ee431c4d5403f8dca2cfc36282d901da3ba2012d2871c11008e35d803f002e0094011866c807f009401180eb003a00fc43b88b513224c844c78679105220b460287ef0dae0be40398e9f0d5a0cc409340f7805e425a039c661262e417201fc0170046009401f8073003a03ac07b845b029a19e441686d710523014138862d11fa258474f86ad066213343218679105a1b5c4148c05020e017c2438670829b005c0118025007e01cc00e80eb01ee260c74f86ad066218dc00b88b110e61a04414882d180a1fbc36b82f9024f0cac337864b005e39aa07bc6610d5a0d5488390751066004431687da80e70074075807308b6005c4c089af12be230447c8679105220b460286d701ee049c74f86ad06621332093c6350c7a1ab41988107905a1b5c4118a7503ce164a07bc4870c0e19c2039c661262e01ea01fc023004a03ac00e904b0cc211dc4ee4025804600944d8894f136e00fc3f590ea807f005c4d8899325de2612014c661007e3822012c023002e00944c18991129a26bc33e8821157600a4023c3cd024d00a600b89830cfa20844f588290fde26bc0238c8d165a00a4038c1fb06760ae2014c49110422aec0e78829180a208c4d788fd118a221c4e686c100523d8a023c0171306124433e8823135e007431a86ad066227bc2d6876480530bb409c40258046005c012802912b225149908333120500a601484910cf2208c7578679104629d4557882113d609c424888f912be252c224921f1eb900a643988e9116226044ab89430c6e15a40398537077d00960118025128a4c84014898e804f45fc48e4025804a008c00b868110521fbc0138271002e48a434088290fde208455d8027092220b436b89eb180a0a5416f868d0d2e011c31b8577148e3aec07b81a1005e01c421281b90cd501c6340882d0dae00bc4148c051d760dac0cf814c808f005c9148681104620a43f788211576009c41686d7180a29d414a82df0d1a)))) (q (q (ReplayFast.packedGroup 6 0xec03d863f0022004c00a8205185200ec018807a8077173c7f840318aba41748348539040a30a434d88470fc200ec5d880308077157482e8013002a0044020803b0ce6124424c88190f0a13b420c85d126e61eaa018c55d20ba2cb429c82050d36211c42287b10f7a132c3b28c290aba417400980150022010401d8773006215bc2bd92d90ba2106427984ed1f7620643f1810d05ba205a102c55d20ba081403d857d185a41a22bec0130022005400b88d31e7908160098011002a010410287ab0aba41742c9857d20d2005c47985978a5e411a2c9c013002a00442c988191f76165c2be90688b2f165c2cc8e148afb157482e85390af916662ae905d002a004c0088041040a1eac02b80171f5a23cc00e8499062d165e2ae80150026004401d8281189915f60098015002215f22c9c013002200542ae905d0a321e1400b90690a7215f67d78b010d3515762be8683002600540088a17103215740088013220915f600991368ad3005c800455d814e40022a8c6bf0ce63c6207fc49b01fd153600a801300221a7c571852d0a771cc482e4537969a2ef4578836c8a2f03b450a85b90b6e190c6c044d589aa064c471450d83ae0cfc58a8bb9108e3d040f587e10e961c8c18783111d560a742b98eac89eb18243384123872a1224568812286570a04142848f20f20caa262c489208e36543d08c370dae202474d86991e69130669c8e2f0b8912d64788017121112a629c852f12a6005c4a3435989c63f1c25b82ed06b23a142a884d68947252c4a9863f17d111ae1528ff888cb34e41f28e230b961af40dd83b088c3047448d444999f617da221c8711ef23fa2203c407160510b64918951134225dc4ca8427834e047402280e71da1105638c8112880f211c3ab9018880b44fc58c807d22c644ea201c045034e1c4c3ab8c3702263fac1fd8d951c4a037c1b88d1487df14644a343e98a722c1a1cbcdcb002e08661cb821912f50f566e48d9f235d0f1e664898a87870cfc4a343bf932a0ede28e898a872f0864640438f9b3e0ae21acc2ed160a021474243578f0e1d2437643478a66251a195c19309ad0b6626d84d703260b62194c2e11d090c6e4ae8aeb12bd0c261c48fc6860b38dc25b42ed89c63b7c51842e1810a064c5828ef285b33a1425b42c98c26330a15fc3f100e626b43f089890f622424468889303ae36d451a86130c2a19cc2928f4b095d0a963cb8abb1f3d0a8e40e8952852706ec69d427f838e0a82138c74b166a2622136c97f0a3226620f3cca303cd096e2bf8764849f21045fd424ba016473211fcf79086d08e60c9821a846326246e584ae83cf079c4c3421b8aba005c2b14219892612444c541f59946079e28c89a083c3034c25b41df934614744e041cd874e12ea0e0c6730d7d06e60f98a211775036606c85cb0b46077c143828108863c4c1c289d3035b143c728826c832326244cb8b2b1f8e165c345416192a624940b0828325e2259a0b0c2831b91052e27b8145931204fe28c89a2825318745c9812908f616ec3328099239d04a62fb85f9070a450c2d290a31061049e49f8b83124d047624c8aac807b135c26d85570ab202c401e8b290cb62bb208cc6590ca60faa078c01701e1041e0b98171057503fe2be876481e315341ef827681d729a4843407393124d5c4d6404b802e1ae2014c1e10b41009632d931a8047201c338401d802a004400987da802f005c01184f701d600740538025214a4b9c6638126804b00740118017014e00a401285cb175e143a012c0170046029c00e804b00e64dd40b08029002e008c053801d009601cc9ba910d0c6a275427b802480e703c431a80730052008c025801709ee029c00e890708d603fc728841d144e1d540838f2519ce148c1bb4107a29642d4127852310b6248a07fc0ff184a144207fc3d91e5103d67308926812f08e44c340738046012c0428029002e13dc075801d120e01cc2888e51012e0e141f440978c56051409f828105160ca403e83870462025c033407381e218d40148023221a012c00b84f7003a00968a585111ca204b420e8025221a052c3a18073137103c60fa804b802e008c27b80eb00960d5c01480a7003a241c5bb850f01e22e7c88340f18c56005c27b85110a1e03c404084270282019c1408329012f025c11f40f1802208c421b404b8046005c05380eb003a1ab431a865d145a04640098b970b9e128c28740298d5e008a012c98312fe445c5b8837c804703c400b8985224a00a44ef8029004a03c401180eb003a005c704804b01fe049c1aa8a5d09b20644642821b01ea2e4c1ff859e81eb03fc52e89a903ce0d54642821b01fe29741dd8017130a258c4ba809916620a0428b85fd0f3224e409682190e8a453a025ce0912c6005c4c2894f0096297473980f90866248473a933d1271012e4b1894f009606447048017130a0ccc07a9111172624e41388dab124103d64b1811d009706e47044029804a008c00e804b1d3e3214094876305922972012c28901e2005c4c2912501e2008c075801d1fa226dc012828f005206b44d885770c6e03d4213842d05224a2207ac28f035a26c40e08085129e145c0a48ef512ea011e3f48bba8053008c147801d01d603c47e880171c122824014814720f2203428b8a5d09ae491462880f9008d00967e889b7135215c400b8985004a) (q (ReplayFast.packedGroup 6 0x26ec5958979164a26d2148d17d1d82211442587f70faa3ddc615807a84ef035409084bb031e0aac34a8451096613c413b8e2d05221fc213bc121096613b427880d50d060aac34a84bb031e180420e8fc7002e49bc142828104ee0f546668e571ff6103a155c121096613c406a84bb0d061a4c0b285a70556063c71687f118e20a4679692d482cb05ac12a82af064d048606a9209214e12dc63084f10d061a1c2768291075e04840b289ca8243005c8538121074e04b49048695154616740a082b10ba643fc1458e57112a45f46bf429181aa482425b84ed214e3a347288a730a1d04861d383af1a76272c0e181410ba50356141801701aa24dc4dd829109e212cc25b80b5019e20644d3812103ae0a244a6922f15063742090c28301aa0a4427884b3096e033c40c89a7018e0e2400b89bb132214e420290bf1d8226bc423936f0fc216344b986010242401a202c29109e212cc25b80c7002e0a3c03e916305120e042af822911010a4606a801713760a0c951932909c613b44c88d4f0a7215b43e68a6905121aca0a4c4b3096e033c40c40d58506005c0a484e309e2101425d8e5d1c5a157c796856319ee0a4406a8fb300c20bf4147823a8fe303547d9931e880b0524276868309e2138c3f880170712429c0a1814710323a34287852d0abe086c11484790b823b0442587d500f62bcc40041498966429c0a181490fe2005c1479163080a14b47ff8601246d1fc61418017127a1fc425990a70286052440c89ad031a25e41cf828f00f91fc600b84a509e21a0c2768b2b124a25e40d387f1136a0a3c40b47f1802e12241418b251616180430187f10d2a26b43ea90030ada0ebc2968e5c881f26ec4c889af12e6353c8be85391d86103a40cc3af1546401a40bc29100fa09dc1c0913f1f2639442be427780fa005c25d8277070a16ba406c56d17ce1f8a0c6c603031a2fe2401c5a9127a37ac3fdc33f1bf51fe619f8f408253196432d8010803b122479a880915ea30dc00e41018c3a02bc2e58101014e04a435786830fe71fcc30e809905ba3b742fb47f389ae136c0c98cdb0ac211d42fb4129820202bc14186af0d0604a414084d709b60a1c7df4101815e18743578fc70b960e9c17680b1142e0a2c0e281010bfa17e40418bca815f1d7c3f987e909c606fc05784b68fd318742cf875f1726450c3f447f38c3a167c3af83a707062e4c3f4c2831c911f7e35789ba8fb714644ce47d785020a1c83c8e4e883f108420f47c9878a3c7459b46bf8ce612644b68919128e1afc4cd47c1928a12644a347b9932e12644d142a392ce0a8c492446f931a11bc24c89988f6326644b6893112322a6c4be47ab8672256a21bc5150a2211d462c84368f53253481c899c8f4f263c2a1899a8f4b249c44689488f47139c2e783df13aa11f426a479789ce173c1ef86b70d4a1a2c26e907720a603e416b4785866a0cdc181905a8f030ce48628a968e870a143a1455586661d643ab8c050ef21ebc5a686070aa91dfe27383df00921d9a3b9c92f1a2214e400b893c8edb2c4c5a947678082135a3b1c01b27091d4e9c08f791a9518a6142828700f900a631480288e9f1abc0f347499ade2d4a3a3c47d0435140e0d385030ad91d0e14182871b6e0e0c03e47319c9213dc21a84772499093e1278f348e4f172c59e4725852201f2388c59f0b424e0441886df9a9611dc2fc46d9852a26b41478d5505221af61d3807c818b044c08a809d01891aa675485c51a7644c45da46a794262eea351c5f90bfe114421a46759a322c52336c3e713f23bca0c8c19119fd1996053813e8cc31d543dd91991f9d192e1a8834f002118b62ac80108193032403e462b936a254c90589668c4315e46af4185830a05b2208c3d9073e104213dc011040240a432b827a89ab136c26a84d686570a1c195460d924a18e448f460b9bfe00422bec9f911c50cae195857c8147194c0518fac8bc7021c32a90148b8f114467d85c684ef170498182768afb0a1489e4195832a316a040c285050e48aa03fc4990af901f603e808100fe00422e3c5f10b8116f649381f318d516ee7e38c611d1a16be0c790b10a2916ae31a8cbe8b3306ec10345939f1629147c8457d8a862b547c5457b83a20014044829902b6380a051c0a30bfd15a601a80370abb0af4452454d92a63d844a2453b95522c8c10a8cb507f10d561aa801088df2634536895c88af0e7c25941e18a3225ea0bec457096504360f089e080f724745ce897080ef12cc25b8457112d015e27183df0b9e30d4020c46f083100768138dbb1b2900564b7860312e5004e64c897e8023004400980150082043403d801d25b246f472186350b9a30a40be853a8077301479a401d802600540088041021a01ec02b803b20d23eb400e86030062382433f8829180a19ac31a80768a7700c433e8e08821b00540098011021a41a429d8e270062382408690690d022084534854c8a7700c4704810d20d21a0441089eb0ea5124631a8f3485bb1874725410d80260054008810d0ad22062086c10d11de005c7fe4205904227ac0f988290fde16d415e82b902f615e42dc8e9715762aa45f880e701da1b844fb8eb124b5043600a80130022174a01dc0311c1219f44108a690d2e00ec8718015162a3f5201dc0150026004429685390a7500c62be82051852004c008801520d2) (ReplayFast.packedGroup 6 0x10cc80b86250772178c728821b0d7b0f941c3429f92aa25741ca8929053e18046c6429f925225544ae839510d622a434a82ff173616443398a95017229dc14f4229a50243d421582288d6b18540ea8db48d671abc4b280170a3a256a358c4e70092173c1ef8766881318fc43588a90d36211c424884d1762301436b927d0cd619bc28f8e9b0c2a1022343c64724ed198e29685391aca2562328c0170d6912ae33984aa8c5f18543098b4d005e1b8a30fcb4d005e03dc37682c90ce115fe1bc857f0bcd174e0c990608b57138c10d45a7a4f2324228bc0ef0a2d094e24d82528b3b15bc6e0403d802e00f20fac4a503e9095e12b895e88e315bc238438f85660e3a051c6530145053e32985f68197005c690407d819601f207ec0fd00f9031e063807c815b02b403e40b1816201f204dc09b00f9006600c814e812f26044ab890b012d15f608d861d0d7500960438083043600922b1c9a10a5e26522afc52f091215b428e81cc8a871b648a344c5926205e44ad44c18d3633b4884428d98de266a0d6c1ad124d046e30e86b70286187408d81e6839b069c491411b8982046c0e6828b051a01f41d38fb08983046c14584b3051a1af2143cb3712d9046e72a81430c3e046c27184b305da0e9c0588a17007a071467d81190bfd046e30e8cf50286073408d84f123a9046e300811b077d0416058810482371afc08d828702421afc08d84bd0a5e266c78c8918850f1afc14387bb0f7e2a7c60289d714dd12f628e896c824b033c2788124850f4e6c8ec84cb166e039c48941cd850a0a1c03e8cf5097a034c0e644bd8c3a050c0f344a78a863fda218c717221d0d6614684bc859b10c42f141438c3a03620a0c61d19ea05040a180a72179050e00b80cf23aa366427884e512ea26fc4d88c2d132505060a080170286029c77f4141802e18740a18cf50c02129c0a086b1059a138c53e8e52859b005c1ac89b3136a0b34864918f0f690d6600b91471caa005c1ac84c109890d6631f90cf0ac505060a184a7002e187404386b11caa0fac1ac855f0282270486789b326ce158e4ca89770f6e298a0a0c143094e33d4288814100fa0a2c09680170c02158c4af89b5126a252c1a290848ac7050c2538cf50a22050403e828b025a395400b8601098a130449e83d5210913164b38955185a25621acc4e318c20d6414591ac898318fc72a84c1108a212454f8c05170627b449544c18d36276c29685111ca6050409084bd851601f2254c14100f9129e21983a72551050e67a81430a2a10cc24ac28f0e4909fe34a85a705fe09fa03cc0110caa01e2128c4a70b19028e12880a288871e3c1e844378c4e0ebc22c440f81f60bb2202ce8d119e30742fb43b18ade35aa193c1f31d790c966258acb1f350abe6b483ad052312f4551427d864a079213cc4f1010209de25b80cf252d092e0eb8b8a847f006c1f284c08473173c56f86af0f2d082e2e783df0b562b7a06dc4eb01b6271a081c5cf0205072e3c6851f00a506b619f893c83072434203892e824312a44a241038f462b7a078c08101b3005c35b40d5850a1f5a040c08101e2334406c828101b20354053828b002e082c14681030242143c4fc81ac824309f4090410381b20354053828b051a01f404080f1025e0b4c00b820b2106274c34190e9047214440c18102825f0b4c27580fb0502334413c40d9810203c406a80a7002e082c06c812f0b962f7c62c8a2f037e0ec2097c01701aa082c04080f1025e092c0e58013047e255a125c3d50fba2b3c53488070496180c6318d3683970f5405d9071052218e4127412f810203c406a80d919a2005c10583d509d626ec4b089a7129a260c4b9824f072a374456c86450c8e2b3c53a874505aa09dc09784af016a3cc4095412f92c2221c47e88c50ce6125424b858d0b22180430a861303961a5436282ff025e340a06cc017010203c406a80a704160f5406c82af0b960ac475287631c9e0a1c851838507c606b2158c96112aa18e45808c62855f0f5405982911092213460286d700be1eba06cc017010203c406a89bb072e03644d680732151036600b820b228e029c2e580d90ec6450c727850f08f244c2078c0d5014e005c1058f2511220b4c1ea80f1228e47e405986390e1503c606a80a70b9e03c44ea40d792ae244449f8e7b12b102ce631919e8103035405380d70166005c00c808085570e54262429192de39644b941239312048c4dd40b3802e035410580b315b109f622886508167035c06a80a7002e082c14682870166145428884371b0a018c3934123924a25e409189ac847f262488b8943143a30ba06bc0d501ae005c105921101aa029c11f85cb01ae09f44fc850e84fb035405380d7047e0a4400d804900c6172c13e82ab178606fc51742ab81ae143c06b8e5104350a462e5807d1ca2143c2be89f907ca086a11fc01701aa082c56c823f04ef018c63a9280847f035c06a801704164842114ccf30a1d035e00b80d5014e08a4090842901ae1a54105808118e108a606b80d5014e172c00b8229250210a404040d781aa029c00b84510242172c3178c750d0a035c114c0d5002e082c56c4121824221c411f418f87ca1702090c4770cc64994041912681ab005c25280d5024212cc7e384bb09e21a0c276818f083a0aac34a860104ee2a8c0698e5d0a5a157c11484430522))) (q (q (ReplayFast.packedGroup 6 0x138449985d50ece0eec2de42058e4a249c0f9890d11b2218c450867b10522084416820520b230143f789eb125e0ccc2a485b909960af2213c57d0bf220c470e875f075a17620d6c249126a0e2c49c8017035a3f8449344038492147449880170d6509262138551084e0e2c49c890d124e092449780e70a7909263468427071624e4486892711b2218c450840320b219f419e833b066620a44168c0515521b5c5ae85490492147c3b48e6b089619c2124c3df1166092412281e90cd63eb431a89371c461b3c4994549921a2364431892b14de112c28f854888070e2c2018938884f0e2c49c8931002e100e0d6905912190e2e16b838b084e24bc37b840312623a9403784f7092a138c1f282d888070b5c1c58927084e1bdc49e86f5121a1914393892b0b52218c45090390912100c4234427924e2434393892b0e8e005c21389308ec712244064747921a249c203893c8e4f173c44c868b125a139c4978407174a24f21c5c38b014e24c4392c51912590e2e493893505ae0e2c4999181127a1bde00b86af1262154628e893a871724d40f9890d10a224ac0228551125e138c25982ed01ba08541c5872c8deb243434b81ad218a1a7236ec6970d651b6e4e086d99a3e26b21d9ce85264a0ecc25c45b3947216cc42246bf82d60bf2359c9351006249a353c6430de91a3e4a889b30ade1a9c9054663a1164692326c1e9181918b64208f608bc7005c2ddc51d128d16ce56783090b1915164b78b8d1255132e06e8a4e81cb12642a280e5099509962db82650b6516ae2ab862c8b130f9c5a2453d967619fa208c4f708173a94037439d81423a4a1abc58911110c161698890859b0f641ac42b188121f4a157c5cb09da0eb420b841b07ba11520acc4f1055d035e25d84b3017713c4826406f8176255c03786b312ce056406b85270a3625944ad8081060a1894158893f0516424c16690170866430c72885aa85631acc4b3815901ae146c4ad80bb12ae149c4b283050d2609e448880810286101c4ac82b10b750c1605d895700de1acc4b3815901ae149c4b2851b12b6020421e81a30d2a4a041ac82ff125224fc1ea8f43103e25740f485cb1caa090605786a882b30544294851f02b2057c0ae896512b602044f081a306b218a41ea89291b520d9a06bc6970176255c06b89550d6e0904158c911034e13b403785cf113221ac454804900ae256429c8407127e0b44494829f05621204226856d0cde0c143e8863512b61ef424c8fe6856301bc34b84ed0b9e1adc2089092853f069c40788110faa1b5c2b68b5d1d360c3c66c424180de02ec4ab88990d2e3c941698929127e0f54120829f090a19146048ab8853f02ec346886b11c222a414f836b06ca159c18786c3139a07bc5dc429f8ef21dd43ab8a69117640e40f7829e848301bc5a687790eae3d1474a80dd147a256206bc0bb12ae122406b853d06ae13c4158853f00de0fc420584890ce21804323863510d62384454853b139a257436185cb1cce30342d0824105aa06ee0dd81e285630fc403780bb12ae0d5c29e84890ce2180427880d70d2e21ac47088a90fb21b5c15882d31cce1adc4ae853b0d2a0d0c0cf900c86af14f405d80d7122212241f8886b11c222a42058671008a191c2a487d90f4214fc1fd853b06ae0e722a4c045034e1c6439b86d7022a409c5ae9041052e1a3c3b4453d8176255c2448809101e20443a58c370faa1b5c29e8911034e15b4296853912b23f1c77983891bc914f61f880bb12ae01bc2788cd105620b4c3318e670ada06645ed812b12522e6c50542b18176255c278869707aa1f3c49482b106ca3cac17f91d5252e259206bc3f10c8a102c402880f0faa191429e8a691baa24fc03785490dee25640d380db122102ee037886b11c222a425285190a4a148c8a5895b002e02044b380d712aa1224295895d01761f9456787d5100e14fc29d8645081514fe29f88fa8a77122479a86710c8e1bb4164452b8b962e4a06bc06f002e259c252886b11c222a4295895d0206256486e853901ae3c94448892905a6143449f40d7802e259c03780810206173c25280d706b20f6480b84330b8238d43a3452b80de173c0408e210db6444412a81bf03c510260228aa90a763534813406f80de14aa18dc5d115dd01be0378281081101be35984090636259c03786b681fb03f4176445588aa2bba204c95f127e1acc4b383f38c7e1fea18dc6b312ce14ac4af83f30c7e259418d895b01024e54204895909c6430c21983588813257c31f93950a56020414584a512ba21ac47088a926de255427684b3096e0a041cf80c912522e6c06392970c9a244417f86d48637259c299895f12ba0c6c2048910863725744af89670a6618fc34d884717622124602851f06360eec6c987bd0a5621ac47088a9272619ac93e8e9717a6185433789591cd61b947c48b2d0db914ae05389570a32256a260d38104110e56278868a828325547cf895880df05044ad895f0c7e0e544248c050cde102c24085d10f0613b41d6806e828319dc040814103460d621cac53309810e360e884ab183d0a7e37687c70a5502ee4b2895512ba21ac47080bb12520e546da81d90a420a7c1c6439592ba21ac4708525053e0b2205dc95b0176259425283950c02068c1da8228872b02ec4b2895b12aa25741ca84a5149a257c314801b0346) (ReplayFast.packedGroup 6 0x92e089845503fa0b1c125841b0d5e26e435781e711320b4481b893b04920e544d5441b83fa0b1c125814503fa11540898305009226ec44c82d11bd2092480583958d120a2403742c7802e02044e0424b818a07f412587b909320ac635789a084970ac435782c70226031422a81fd1376342c80585710c06092c49e8f2505060a8a163c11303fa395416342b182260ac472a81e6856326e431d80c50ac626840bf8455022644340f389510562226427689ab120a2334447893b1e4a015449181cd023a20343dd87c30a3e146c2408acf0eba1b5c2aa841b06da09142ca42b1852a3b22089c0c502261abc00b83bf0a8a18d40bf8455018a044c3578017056211944dc89770ac612241ca8ec91a720eec26387bf059e2c8c6509118859f0b3c3df439585aa0e540f344658226005c35782b10a3a132c0f342b18a8a044c00b8465018a1abc25e82b103cd12f64bb89510ac6248c0e687628563044c00b84bd0a3a0ac22aac0e71df62cfa2a2c0c502261abc00b81fd072e0efc24c896d1342132c158c2b11231132e4ce860512da12243e789310ce231e42a5446582261abc23281d50225119608980170d5e11944b6851d12ed11960bf81130d5e05dc00b80c509120ac448f89171232248c2af8605087f0b3c3e942b1891211540bf8635008a0ac4169880f087e19c2169c045034e1224563879f022a3b5c6ca42b19a720b4c2e14113818a11540fe817f12f2265c2448465022605dc49281a70d6e02044d18d0b0b2e15b415889ac85a70eec0f485bc82ef0b4c1ca411383fa25e423280c5132e12244dd845502fe18d44a98113124a1f3c6f486b7031a02044d687b91a1634e435483bb1aa605dc2634113818a07f44cb8489034e011407384cb0226020438a89c1180a45443d744cb932e1ee4685880c88cb07f435b808102890ade4cb8b5112a503160fe817f018a2a7415b8081058f1abc0a242b7818a05fc54e86b703ab005c0f34127802e1d3a091c18f0c51031615b845502fe18d4062812308ca170a091c1270246151400b80c5221a132c22a817f009207541ef84e700822752062c45502fe18d4062818f214634e2062c545002e048c09384cb0c7a115435880c4856f05fc2a2812708aa18d40c785c10b860adc5188559193618a416b42b789c6151422a817f0c6a063c8bb806f0b8607a41e98123002e049c265863b0c7a03741638555056e16ee2dd8950856f0ccc8b682b68aab235442f889d1226243c9b88555056d151635b8123824e132c22a81fd02fe18d456f860d05a21abc49285d520161514091460d8d5e18d40bf81fd08aa049c56f84cb127a24942ea900b031a25e22eace231a72170c4bc83bb03d2011424485bd87f614f65258214824f132c22a817f0c6a063c0fe80db02060b5409380810d5e24f44bc818d135a34e42e183e708ca22fc2b080111462080495941278d6e18d422a810319a20b54265817f031e049c4bb893b031a26ac69c85c307ce02ac07c92352565049e265860505aa115408180db0a7a01bc90281270c0a198c1b28c1314dd14f631a845502fe063c24a412780de0ccc09386171281132e0fe89bb002e14f40fe87de88ab07f42de84cb0d5e1152265c1fd0995152e8d28cee85674114522854a83fb2c3c0bf8639010217548be86970c9a183435982b326521bdc29988fd110e231432286470b52012437a805709da264457d8de9055e402c0fe87790fa2211c5ae856d0a3e411457841fd83ae126457a87bd1ae2084407281fc8deb18e434b860d22fa407c5d98db305623dda359c7a9245e4312326c0810dee1a5c8be817f0baa14cc32286470c7218d41ca82d305aa25346f487271b6619345dc45d581021bdc28c8a1c82ff175431c85d50c8a191c8be86b302fe02042e786970b96402c37a87cf1bd247e4144872783ae23f444388c50f5225349178849109a1fe460286d7061e187a37bc63913391bd64ce853317651ace2ea8a1d02fe020431c87da8bab1754357817e8c33269431b89a68bab26ec2de85cb2016180c2e7897902fe02044d184890a3226242ea89250b2e265c69b8b39101117563e785d48a8b25e430185450bab063449e454589c625e424487cf124a0b6402283bb07f630dc4048d3682ff03c40bf419d8a5e38f40ce417f82fe14f667789b882ff17542e5910d0a7a05fc0eac1d50a8a14744cc818d126107564d58977031a24ea0bfc5d50b9614f431e80c5a21a03144478905134226ac4bb8519091219c44c3880910221f3c57a8c370dae329449190271d36075428f851b02fe454a062c2951946147429485270a461f3c478887b12da266448c84890ce2069c0228809100e1c4c54f86191a5603122ead17d08aa132e2de8017099618dc67745bd9c8226d22a4c9710c6e25ca29ec5cf08aa45f429e89bb002e33ba29ec5cf08aa45f431b89b5002e132e28e899a88ab26cc31b89b8847f172c11f44278b96167a20bcea5080718a406a843307ca420c1c3438b93d22cda161c0c3000a0b0a124c3ad0ba213b420d841708da1152102c3a70b49070e1ef81c280cb019431389fe838717342e281c31c9d02ae27584d90ab216ac3528c0d08ca080405680aa835b06b4498840312760e2c49c8249126a01244868927040a18d428c892d0cfe20a4410882d180a27ac55d920b023a24bc4f88549084e)) (q (ReplayFast.packedGroup 6 0x444404040738c520a042e8828300e64dfc02480b300aa07f405740b389ce0f5c3b340af87aa1c2c05940738ebe18749c0859f1a960eac1d08087012a0a8a02ac073015e174402a814b033a168409d8193050649b40a2419380e602bc2e88055033a16840e3859f07420eac0a5893d0e6201bc38883011e82029c1ea83050325067605780550c3a1ada0a5c5d10d6e1874577413b815e01cc72a9120815f01cc0a584ed135a06744da80af127a075c09d87e70e0e296209dc9ad015e24f40ce89b503ae1cdc3a882111a1a07cc09d806e833b01cc2e780af0d6e052c44c819d1d4a01bc147849507b2393a0ced09305823f120a5c0af0296451a0c9c93d124a051427b806f060209c436a416187b21252057c0af00e6173c08ac28117e618a2057c9ad1212224c46889b50ade0a0414189530c560f540f987590eae301455487ef0ef23e6c2db8bbb08ce016c30f4073822a24f403980af132e0a040b0411580e602bc14a811514f60514890811789ee029c2958080822b0154039892512f2011408b8193138218740ce81a70f421c6439b86d7022a409c14b8b5c8327045c0398925052a25e402280af032618040ce87a10e6e077c4da81c10512451a0efc5cb0d5216840f48212833b01cc4928979015e265c2448ff9033a36520c9c68d022e25e40398925015e265c0c9879f0912077c7fc8d950286067612589b483271a3408b829512f2203c0ef89ed028618d49268208822f01cc4928979135a075c81382d30e6901ce08b895300e61f3c49e84f1015e25e44cb89091126234402a8489032626d419381f3078a0ec44d68229023627040ce88270b4a082419d83891a16117c1fb4229935a17742fd819d056e38720cec1c7106208442fc8af50c6a11020c9c05500e61f3c49e84f1062a160c36d8ea500de044e24a80c1896e12cc06789e11ffd01ce4c480af022e254c0848979132e2424449805502261adc0ba89ad00e614644d184f700de0f548a382950a4214940c98acf14ea1ad411886e50e02030404e8b7d0eb21d5c602877900be34da0c9c9791212224c46887550eee1e64403838f166234dc0f783c10c5d045e08b89890cca25e408b848900aa2f5c4e08175028a13dc0ce860103460ed40c9419d8ce2202415f82811279064e114914682eb172c3f441178f9e0a2420540af82ea13ac1318989015e036c0ce40af92a633440ba826313121f3c49e84eb022e270402a85dd032626d41d889ad0bf602bc9a983b2876307cc0eb83b11b9d0c9e0378301242d064e02a87cf127a0c540eb812b00de06461ea87c4825713ac8bb828f07ca3bcc5938e4f03261a145c4860b025632bc06789e0822f05d413189890f9e451c08b817504c626243e7893d09d61b6411f9176822f05d413189890f9e24f44a984eb12f226d408b89ad03ae15bc1d8872f0fd60c9c5f1831307ea314a08bc17504c6262425f81911f8e318408b82ec84c7129402a826302890ece05785cb0c3a1fca131c4f7014e100c8a34175876624944c48979008a242444988d100aa12248908101135a01cc8238d950f321e8461b8acf0e321cdc36b88090d6a05d410a8e9b1e6a098c2348dbc876725e4492804509c60ecc26d8ef301ba14b40d38b430e261f4456d43b78f421c645a143b3924a25e402283bb12f224947e38c61071202d41fc87a10e322be21cac4e31de6136c0c983b2862b24f44d685cb0a850ade1d384948383254c4cb81c1132e254c1e281f316ae1f0c3ae82b6854717e42fe8477086905fe31a81fd0892170209fc62d0cdd04960408055018a14644b685d10f06251c1e18cbd051a07a42e2820b07760fa44c5411f8092092202ac13f0d6e262402a8125137626d42bb8081018a0a8c4cb87b91a16047c60c8978823f26ec062817f062a26b4428811f14010a8e4da8577054605fc16389ad062b180c8808471127a0a044a942c78ba20eb454e811f1ea505fe3e7817e854726d42788979008e254c0cec40f096504964c480c5124a0b1c4c48055018a26ec024812502ff24f41248f94824b0a0c1408e5680ab262402a85cf12f212242e589ad19a202044d18909112623444dd80c51e6a0634403880f127a1fdc3ea82830f9e28a41be806f124a087410f8421062a06744cb4055810226ec06281250f722a740bf8054824b04940bfc177124a0a8c4bc84ed1bf22bec0bf89ac862b015c163c97905473cd40e9c2d3101d04960e98a9d00ab04941418bdf00aa0f5449280571d3625e4169877c824b2a74271893d05ae423c08189ad19a212cc3368125022e12da092c3af146215840c481251395074e4a989a3132e342c151893d211e26b40e9889902b20b5a0e9c93d132e242444988d112f21aa479a81e91012147c28d8af50eae1ef41088e951c0207240e9803e85470a0c3e782a284970e24213417fa11e24f209fc4a5027e02048904113814e0512062c0c503fa044c4cb911d022603140fe8997002e0eda089c2c7002e05fc1ca824b0226115472a8f251996347c28e893082ff05fc163801704961a3408980c503fa0e5472a910d19de18f431d851d0a52149c25a887b1172251c48c83c708361a4418a8b3f0dda0cf45a68c310ef1106e41c883f0eae1b5c2aa831516b90e56163824b002e328a166c0870106086c85742c797ae092a0bfc455022605fc31a82cd0b81) (ReplayFast.packedGroup 6 0x2344048c0170d5e024445c4193806e00cc01c863f0b72287c10a40918a3a2332047c5ff0b8e17e2046c0af09ee4a62036c9950ac625dc24482cf098d01ae2978c9e80d316ac84d4021803e008401986e280a318dc782404f89760e9c314404d96f60d62014c45706b1007e046806900d6013c036804d00a200a427c801f120218fc6538eba811b01a4035804f00da0134028802909f2007c4808193120a023446c830d04d207cc470828911b9023614a801f1202064c482806900d6013c036804d00a200a427c808d011e024433d8241105220b46028aa90dae19c410a889f06d618440f681f3060e076c1a5876b0e51064e346806900d6013c036804d00a200a427c808d03260a9410a829f06e50a9600f8a4912010a7e14088d88327007c480806900d6013c036804d00a200a427c808f012219f4414882d0482301455486d703ae19bc338829f113e0dac31b83010c360d2c3b887fe803f0eac48283410052007c05388f100d201ac027806d009a014427c863f1d7620145348be8803f0ecc47283ab120a01a4035804f00da0134028802909f20a9447884b5010218fc00f824f11ea2384710819320050a96152832c831313c46b2873f03122e22152c3b311ca01a4035804f00da0134028802909f20ed447682a525b50ed61d988e500d201ac027806d009a014401484f9075624140468091076a0fec1dd8bd311ba0fcc1a043b5811e02443d08b230e6e1f4c14f856d11ba14b46b2432d87662394034806b009e01b40268051005213e4046808f11aa11ac47684e309660cb417687a101ba10521d9c3ab120a0d0434b801f11ea0ec672a8072803f01a4035804f00da0134028802909f218fc75d880917622bd42c1856f17762374140801e87571a3428e80d911e10dce0f988dc865b1c1c76c429f80d201ac027806d009a014401484f9011a2e62014c373120200a4062832d11b2013c036805100d601340348a33211e0a7c47a88110b961b5c44f830111c20a3c144830b09290dce19688d9009e01b4028806b009a01a40148a33011a02441b9867d048220a441681c7180a2aa436b86710cde085444f86010c6a07a418085a50b9223841c08494865b00a4141828111c223741968901018a023c1998ebb18260daa196c28111ba0a0c19688e086eb0e9c5e6432d811e0ccc196836a86e701b4035806900a2013402787ad1d722b845fc43418d5e242218ac6af00e50a7e0628eba805300a4482829f062a227c183828311c10c360468ecc853f23640148905011e0c4c18a836c848319ec52b8dc280530c3447a829f0c3a167c12080290e85090614f830d11ea0514025813a828b18743af86af068204ec418824113ea05140398174868318742cf875f050644443a942418c3a1d7c09d88310bf227d432b824106b21662120c61d0b3e17141ff8240861b0d0418a889f05fe0c3218ac29f011a1de43bd8af5180a0c52186c28311c2023c04886950c0219c440886d706d60ccc18643418b06024400f8aa915ea1dec404889f1c7219c218acebb1f420852186c28111b90a7e18a8901009e0144034806b00da013418687ad011e0a7c00f873515522bd43ea877b10120dcc1a08904853f0c54480804f00a201a4035806d009a0c343d6808d01220a7c0f482150e6a2aa457a87d50ef620241ba8ecf12090dd604783418d5e0dac75d8d270d32015214fc3151202173c472808d01220a7c39a8af50f3e20241fd83bb0b9218d475d429f862a2404027805100d201ac036804d061a1eb46e1828111ba173c3148341164630dc3e9880906e6241435786831a4e0154193829e86e70244767434185062384472808d01223b641fd858b077617247d680550c6a30ba18ac04f00a201a4035806d009a0c343d6831505fe19ec55e889e864f0f942e484d70ba6136a18ac3150122084a18ac6010c221a54482430d8b9617344728901011a024433f8829180a2aa45918dc307fa071c1c48c410b490c2e64b8f1284d309a454442f3878a345a160c5730ec90afe2b7898c84d3098c34686ba84c709a41318a9f17061844665426384c609a60bc826884c7147415f894704c61a340f384e309e20efc8c38918857f1a340f38a0f05670e9c1ac426382f22b4c186826305361a3474581e6853f14e44764297802e22e2138c3751b7d09a600b805484c7005c02a804a8497458c6c2851484630c2c8f4422987523a22111ce510436143a109c67914c219c2104c3d11aa20e620fec5751025077e242863b176d070641686d7157e3d9c19a863d043e09a20cec5710dd21b943a086c506e60df42f6863d0445064e215862305e5052e12a816b00cd04961048017024a1adc25b81650d2905160df80ad096d049610493810856005c35b868324da272c0df9304815f1a6c057869c816749f432783410fd902be25383c280e71adc2e8805500e602bc059813b028a052c3c183f1024a250c19f83f3041626020a5cbd905120b5a0a2c0550ba201cc05780b3027607f46858145029614644c5899d0eda0a241e3414b8432260c43988b1125a25ec48a897d0f66069c159851f1096213414f87d50dae15b45ae84cd061e4a7a0a2c0af1a1601542e88073027607f41f88783210e21244268c050dae04944a1833f099904ee3af861d1062167c36f85fc816701cc20540af882201ce2e8828300e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c48c85cb008a102438a8b430bf60a041e3401d823e015435789a1003a05d44c54095823e1d3c02a400f8c6a003a00ec18910721d2c04a801d128e047c02a86af134221ec29385230a52312c0bf4189812a246400e8947023e015435789a110f60c64294852703ce148c2788df102fe1de45d1849500dd05fe134870306261d2c3ab87bd1e920a6474a80c30392001c050803e812b00744a3811f00aa1abc4d0887b0212069c291897d02fe262c1e38ac106760cf404a831913ae14a429383b50c02076c18d83b3061a25b42b683c10fa21ef47854095823e01543578095134105fe08f80550d5e26840bac52312fa138c0ba88390e963a2c7a4417589c6152c4eb8601096631846f883af05460714056401d823e0154357801d1316079c08f80550236246435789a10092301c124812f8efa0b4c4b6411b8f0633440c4812e803b05d44be82b302ea25f408f80550d5e268400e85cb084e05dc300891913ae025641f86d7180d00760ba897d097e047c02a8677012a246408d801d12da313c6fc411b8c6a0314012811b05124b8200ec11f00aa122435789a1062631ec300801c812b266c08f80550d5e26843c1896d22de2674012811b05121694037809504c617e4403849082eb047c02a86af0a4626820acc94707860a3208fcb0f023e0a0c3d5817513162b8c42686d700de3a6c48c937f0f9e25b40ac824e82eb047c141806f0d2e0ec44b6824f018a05643e7810082b3031431f81751335047e34b8931023e056411f896d1e6a204436b8e6300de05fc4cd83f30512251a11fc2c700e505fe08f8159126225b479a88110dae398c0378289047e12520acc0c50c7e266c2e5813a823f047c4cd85cb02b218d40628cb30c3a05fa0acc11f13361a5c685869b1092301479a896d00e609240ac8048823f1a5c685898b0c7e0fcc5f5894712da01cc3c1811e852744e459b421b810e020c10d421f8526168210ec21f043a107a289c9411226461c4b543298a5a144c68542ed86520bb2317ccdd1aee350a316c0530f190b8617082ec8c5731847e380b524fe0bb230fcff501ed090612087fd0c35185e4328560858f092416380488a071224281460d8aae3112305c07d096d17ee3e7832b89c60caa2f6c087010644a22ead1d513c1174e0438fef1d5116f648b8b9d12d511864a4890f0242411c4a0413fa4060ae442f891903d207bc16d85c3060618d407b813e86ab266423089488307060c49342c7858e09221a9c35306a916e60b285a48b4f0eb416e4597819e05b2214c1a706d614dc1b6432f9262092e141895a828f0314214404b8506165c0a380810095051e2cb84950036051c197824b09650cbe943865109e239442cb8495010a314425d832f00c241322cbcd5d092910a631c89b6865f006c041823b1ca212ec432842920060cba2cac993217614bc00b899e8b17142c203851f03d915ee95984d88ad306940cf881503250a1e1a082e2833b01546859257108e1ef410c85690e4606748eb8519050e266a0cec05500e61b74019856f033915a602a83f3131d0246048896a805b0c44016455d993a260215fc2bf131d156619681928aab0a940c9419d8432220c3d384bd130100ce1f989a4803f007c019819c8a8b00cc00f86a68397007c0e5441f803e00cc20f453b8066007c29d4543803e00cc30f453780661e12164c01f0591145e00f857a8a2b007c330450f803e00cc6fa450d803e00cc3cd44cd806614da265c01f0066145a264c033003e3ce225ec01f0066143209cc01f0271094e00f8252807f00cc00f803e81ef00cc07b44b5803e1c32253c0331709119e00f864888cb00cc00f86a088bf00cc5124455803e169a224c0332521110600f8033254d10ae00f803320451086019801f25d1106e019801f17dd1056019801f1a5910460198a94881f007c3b44407806635ca1ffc01f00663bea1fcc01f0dc10fd60198d7887d3007c6be43bf8066377a1dbc01f006637da1dac0331cd50ece019801f1c210eae01986c8801300cc004437380661b1a1a5c0330d810d0601986c4865b00cc4fb430d8066007c4e642e38066007c37842a5803e00cc376429f8066007c36642978066007c37340758066007c03a4269803e1b2a120c01f0dd1014e00f805283db007c37241db803e1b0a0c9c01f167d055600f86d2821b007c50a4103803e274207ac10d250102462038912807301bc6cf80f4806f1a3c4d5403585c60ba40aa8e12806700d4464867b10522aa401b8033042900d601a8abb020600e445a4035820622d401b80350326229415e8757108e024458188d0807300d401c84cf1f1214e40f641938e1e064c46081db115a00cc01a826911423c94120426984d222c438781db115a064c46080351efe0c1444e42698e1e064c46081db115a173c019803502ee09065a1889c83b7076c4688103116a14e401c8103116a00d426787bf16460fc469441db87e2040c45a80350072005c45c84990a5e13240ed87be83db0a5c46841038326230401b8033006a040c06d88a5042a2b3415e4103832623040818033006a22741db8d2883b72c8c6944193806e00d40ed882113d615740c982811141064e0c988c90b5200dc01c8c6b0cf622f4411882910421fbc4f592790b7215a42bb8635118a2b4c144835911520c042be89c91421076e70281938326) (q (ReplayFast.packedGroup 6 0x4ac3578953068e0b5433b813b028e1e4c0758804824b005c35b803989e212dc00b82d5010209e42ea82ff0346031c1478039024a2b5c3d24179802e13dc4a98179127d04ae5778072815f251c34b84a317f2084410b894d03d2010c09585c30c6a02ba100c48905a6203c33840fd8866405c25d824d070210c40084001800e000407e4107905a1b5c41089eb067a041c1b341d58a8a05ce1b2817306d9068695984de8317208c569829b105a1b5c41089eb1eb60aec1b181ed013a39320c4cb790ce1057e2b5836d02be13320bbc65b0b55054e25d80b504fd050e04e82ba81fb18b41cd40ab86aa263204fc3e70596137a034c0a709ee01a2035c09f02a604da034c14304ee450c21340418c8e07bc65e403787321642014c6b700d200a472a81d4805301a40558029008226cc01b86430c820fc40ea84ed15f603f2020c069002e068401480ab0d1601044d989ab03120b5a020c029015601a4279868b05aa05da01bc041005200da020c9ab005226cc035856f015601a400b818b0402158c4ca823903ce13b460b8afb00920eec20c804120ae0cc41a688a6847313cc8174201815601a400b81e7178240dc273860d083207361eb8358831726ac01489b30ade02ac0348017003a12642498995130e2f04273860d206e0b4420c893b23120eec6b387eb031501ae034801700d6068627681e680d700a4055910d018a26ac4d9837715f61672014c069005202ac18281a100d607520d0c0170ca6170c2e083dd07b21a8c036c26f034101ae03480291e4a39540364029815601a408a80690472248c00b899503ce01ac329802880d701a400b81e711320b5c0348899206e0abc036402980d213b40558017003a170c2e081e9077601ac0148950815701a405585cf136617444d5817703130a0c4a881f300de48847de417792a226cc0f989ab0ade223c49d91890372084419286410e5e1cb455490d1159e2b4c51b89eb0ef62f3c14c829d0b6e0af45a6861306220dc404e8454806f25444d989ab0ade00dc0dc896505064622055c28100d2173c4d985d107e202ac320864301fb03f4144896481fb24ec4d5918905be0c0468688a70e9a2b4c19b8aa90eee0a9410b8b5d1d6102ae034893b0ba226ac2e7888f1a8a1854144806f114e0c046868337066a1d345698c050eee19bc1b681a5076901b6062837680d302ac4bb80690912005c00e81cd00da265424c817680db005c034806d03ce073405585a912ee122410081890cd2203c3ea856d0a5a05d47e38ef305160e0407e4189a21a062432c865b00220b847e3418983124432100c0c50c6a06220bbc56305262652055c97700d201b44d589230912005c00e80ab1372031488686690237201c40787f70faa140c1be40ab93660754034806d1356005c3298ca5080a3f1c2b14069802e079c03489b3002e007405589b9018a15dc08d8563132a494424c8c16823701a44d980ab137215dc0628977091205dc08d804712a105de4dc8577018a443433488090fc20c245af40ab80d202ac0bb8fc7080a0b840944177815613c4034811b0f9e24ec3558df1092902ae278897700d226cc00b801d132a3e7c3df8b230e0e300a034c97703aa01a427889ab0f9e24ec0c689b90ca61014259406d802e248c0e6806d00d2079a036c9770912005c00e89b308d6079c4ca862b1f8e1c541c491f680d325dc24482b10b9601a435481e91aa60e240368923008a14f46ca406d8b9601a415886a91aa60e9c2f681e912ee265400b801d0932158c244893b111e05dc4a885990b4218043d7806d059e202440783bd1f122bd43ea80ed042238f428d850e80d30ac449d85cb19a2138c33684d507760f948bb806f060230f405580692566080432f8c0c8563005c0ea87cf050217ec21642a39aaa06fc2d1428d80360f8c440427782861302134c2690a3a007205fc0b9017e1562134c68d01b109260fa898e824b050c09241f58a7214bc02a80170039079641188210c4227ac20d41cb87c2320a0bfd06f0cf505660eb8a84825f00243c641118c6e33ac6c981cb022102ce2a2866e803b02cc158868d03ce00744cc8d1f12621f3c00e89991a3e24c43088919025e0c1c0bf412f9b5a1a42059c6b703ca251c14480550f5601bc0f28947003a266443d812f133618fc0598bfb1092213460286d70cd619bc30a80f6825f01543d5806f003a2664097882f126104be0ac897d0f9e0b4448c8899025e3a6a0f2c055067e05644be81e50ef21dd43ab8a6916061a7c4c5852d1f8e31843178ef30702335c03741e580aa00744cc8e59133a05644be8e9b06ca246417f84f104ed056602a801d133221ec124894703ea14940ac828300de0d14134828d1d360b6c48c82ff05aa1a5494b8625019a0792146c20b068a1dec3ba8c0514d233743438ab90aca0a941648670841740fc6a48b4c82b300744cc894710f624c40eb815907861fe417f86950416180425e85670aca46c41b54269803a266472c899c8417251c498801d1332075c25282190956082c6e884eb0f61098e18883b4849301541408289098908fe8628cec83930a044984189880a3f1a0bacfc705da318204ac6af1a15007600e896d1caa025208fc281128d007600e8931012a1f3c48c8045023e01540ba899b0d5e2684140894703e63dbc0bfc28300dd05d600e8931012a) (ReplayFast.packedGroup 6 0x4e62fc801d133e04944ad82350cf620844f5887b05121ab44a3852d0b5601c409c898a80a7014c0eac2ff0c021a544d0405383aa112c02941d5803a267c33e882d0dae06941b64053803a267c43d80530cfa208c56981d503ba0902029c01d133e19f44118ad310f6014c0eec2470531014e0298d88811f328c189801d133e04944ad811710462a7c56989d70c02023c550899883ab15bc0eb8b6e83a704540d1cf6b12d905e6092817883370a3c4ad41918512256c09281c881c7066c071810e8193115c0644179892a256a0b4c4570c15057655d8e01078a3a9c26786410995055e24e8764828f03b41fc413b867a0c32095cfd7057104961808117105a1b5c1b68567022e208c09581250666251c16f87ab13460cd419b8ad31682071c180829b105a1b5c4108abb105230143a2887b06da055c0d38c4b076a19bc33886010276266c101898b0b4237f42e6844b12da38041db413b98960c0414d863703aa190437f873b08420b0a095c01d133e0c046c88998817b057405e4125822e29ac4164117803a19f44cf41158b9a04542e683ad0545032625984b70752032403340579bae1252022c04501ea13bc27080eb1042015a075c121002e1f044a2894701d6243c01c894f002e251c55d8f8901c203947ce87f507e2253434b88670cf6069c415882d0faa1b5c22e856d08520dac1b682ff0d2a180403a863d04c23d442bf85ea80eb01d484c40fd8c7a0c3207ac9410072253c07e890f034e1a04414882b105a30143ea86d715b614b407a8f3481fb01144a684e50242251402b8017128e146c4108abb1f12250400b894710422aec7ce83c110561f544148c051282219c3c984891c7a2b6c31e84f502e2155207acb6d06d502be35685f905ea17e42fb92e3038a02641d380b109bd023e15b8a10808b023c4a48017128e02bc00b8947011e252407a89410072253c24480fd09ca243c022867f10522c8c6ca83fb07120eec2cf85a50bb2071c32985c903d22a4a07ec039129e04844f480170f8225144a38f9d230a0eec32981470b9103d601c894f10ce13bc1d684e1121e2514340882910422aa455d80e51f123e7407080af1ad216944a581c70a820f2c0aa8210817b0ed42b640af8c3a03aa047c017128e00e44a7886701fa19ec4118829104220ac4168ad3180a2aec3ea86d7011e13bc270890f128a04845ae81a71d36039428f82ff0ada14dc49f86950c020a0c335892704ce31241da408f8072253c33d8821157620ac2c18017128e25042ed808f12963e7c4a282d309ca243a047c0170ca6232c036808e80af3a3c01cc03904d2254201cc12500ae04ac4a88697015e251c251884d0dae2124602894b0c7e00e443c890e815f015c4a5812b12a218fc05e8949015e00e4040811709da12cc1d480f5124e0b5c880868b0c0205a208bc0bd015e015c01c8175022d04ae05e80571f9903f62f18950817b02bc02b894b0072243c72a8941017a005c4a3846b02ea251205ec0571296254c31f80af0072243c4a08045091202f40ba867305e6251205ec0391282254c0578057129605d44a2812117ed02be09580578072243c07e8941017a172c4a480571286148c09d895080af02f42e5894901fa250405780570072243c271835b05a60804823877d186614b416c8e9b214a0f948bb83d4817b05e44a180bd01fa250401c890f05a609a43be89511d360a0c35783d482f302f401c890f01fa250429189510d5e0a0c4a983d505563a6c4a484090ef502f601c890f01fa250402280af124e0b5c54e8943017a077454d87150812252207ec0390b9e1dfc057c0af04d217a2057c179015e03f20bcc121128605e427b83ee82f3254c01c890f127e0f5411f40fd92a6048401c890f01fa0a0c1ea90c519c5045e01c846081fb00e423082d7113101e62d780fc80af00e4024890f04d2254403c8943022e015c44c86af128a0b5c4a98283127e0f548628e5e822f01e44a18117129200e4487894108c2411c271852d091e136203cc117129209a44a88039121e01e44a0813b85560496357895280f3173c0928079010e195c13582731446238c1e9827b1e2e17fc2fc83d90436171c2548510824b02041f7411784d225442e58145010202bc1f78942815f172c1348951028a031472a8039121e25040e98792807302bc01c8926815f1f3c05740eb8a3a254201cc0390d0a02bc27880eb10a2399c4a581170d5e254c31f8793100a29a425187050039045e4a885e30d6d03ae4a480eb1a3e254201cc0af09e200e434540eb9292045c14a86af03ae03ac05784f10225045e4a680c5211d02be4a1812512860fbc05789430a4622444a089510d5e045c4a484f7010224fc20b895312861224433894514a2397c5fa88491096149460287d50a7e14ea08bc0af1286148c4a88837022e0fba095c943024b029c1f740af928602bc1f740eb924e064449f40af85aa05e44934039824a16ec01c80eb0cee0b5449386af12a6252409d812b015e18d431f894b0b86051e03685f8815f19dc16a89270d5e254c4a4813b0256251c0eb869505fe02bc2a68ef9108d02be17f82d5124e075c35789531cfa02d41508ef90e9a1de44238a071552398c057806e827725340a3908e825713c42ea40eb89e21abc4a980eb0c0218745518291129a033c1d68c6112821d244a240eb8d5e))) (q (q (ReplayFast.packedGroup 6 0xa0c02b8001066206443578d0b03061abc02a82890d3e211c3ab874b06de00e494b8e210111060e0c38b8909e206aa044c15102da165c05a903b23be0aec0c1851b0536022414e824503da0d0407680df122d06be1a8834f0061068e357819b8a3a00a20c8c057031305cc01440d982520d7a02bc05701b105e6134802882e71474000415b89ee055e28c800082731c8c9974125833e0d0c1b3411f99261a6a08bc36d177a0c3c2aa40e380de258a065c333168e38a45d640bf80aa26fa05cc5670a1502ce31e866a814b38cc65681928143075c43481590532056c1644093884a0db40b981a5076a02ca047c641187500761528d3c801f055c1fc400180021a5c00e86b8800f4acc5934001800224c40038999011e256c4d182810c52251c049800f1231024e1ba801d133e25f4199836f10f619ec7f08829104220b44cd8c05164627ac55d86d718ca0b6c5a6802f03d207bc0f58303076a19bc31a8ce520d617244b6898b04320eec1c8803e801f00744cf8681105a1b5c41587d5105230140d3801d133e21ec82c8b5d066214dc2b6800f0cdd023e00082831261001e000832f003a267c0038679105a1b5c16d894700020722003c001000e328c0478303065d023e00e899f1342000417f86950c02001c4be85210a4a19f44118acf104221ec2078193011e07f42ba8250811f1ce438d801d133e19f441089eb10523014411874510f611242b88191128e0ccc5be8edb044a00d2029c0dd16f9001e0008931000e2684029801d133e001c4d0867b10462a7c308869080a70c1c1254007803a267c4d180011262001c2b7857101960a044cd899d128e0a0c33e862912b6208419989eb05720aec0f4906b1f5a0f1c1c08bcc800f00044988007023d008682c8b5d05fe14dc0c44007803a267c000893110f6001c30080211a0a256a010c6010cf6208c3b2882d0dae20844f58745159e0ccc6328b7d014a00842c882711dc6184c30a81a50ad20b2417481b50659008633d882113d62df40528c65105a1b5c41587d5094a06bc314836f065a014c1648021034a2ef2029c0090df10086052849b094e03bc261834b05920c342428e3a800f00744cf8001126219ec4118765104227ac56784a510f61634138828312b60ccc5be812b014a0cb43c38f6b000b111c1cc4001934600744cf887b011e2684029899b0002001433d897d1042001c0108812800f00744cf867b10462b4c624882b0faa2b1c41089eb105230144d1899b0322251c092895b0ae212540038edb01260e7c0d14093933a06444a3801d133e21ec25d8e89016a0bfc1889297019e24640d380e3076a3c142b684690a190086092895b000e00744cf867310d1001e3008603133a194c82140058cfa208c5698d9b1892001c1c6800507ea0b22003c67d10462b4c6cd8acf18920e340028673092e13242c64005871a2b4c3b285210ae60d5c05f8a808003014c4cd808f1342001c0028999003a267c0e989991546054430e899d022e208c569897d0a42312c4be801d133e266408b882314ea064443d819302f20dbc000832d04b6086400e899f1ed6070c4b640018172125c2578f6b0001001600e899f00a6266c4cc89a3011e268408b882315a621ec04980a1087a04e44be819b061e0014010419b822e208c569829b0172312c0104139875e03a634a82ff1d110286092900712b5024e092819a800f014c4cd8999134604944ad808f1342064414a8601000e024c4ce86090c0e066c010c295024a256c0c88093133a045c41587d510522aa4602882315a603a405081790272097416690af1c4641ac296896d03d22b6c79a8215033e069431d8020827322041468381002228441a882ff10ca1ab2050c99d022e20ac5638829180a208c569812512b621ec31a865d0cbe00446ee836f014225f46cd81ed0682096c10c83e50b56137c06e80f91efe2462074c0e9237e08ea074c2cd215e1c5c1f284d122ed024e329814f195e17e411b888108e633ec6a58064800f1804092895b0322001c4ce8653029e32bc2fc823701360e14440400793321804049887b0c12181c08b882310522b4c3b28c050bbe0014050897c800b001c0028d9b17221192050c1151e6a25b2049c01d133e04944ad80a1092e12544be80930409014e00e899f024a256c029867b10521fbc14490eb128d014e00e899f024a256c4d1887b00a619ec4118829104220b460289eb0dae4ab409c8331069e0d441a6802d11e6251c22d82bb05723d6c06e81f901d207543b28253131641fc24a41d58af216b41968669090e064a074c67b104202940748813076a16b47824139934600744cf812512b6023c4d0899d00a619ec4118acf10f6075414781dd02720c3c1888b910c3a188c31289990ade16341c4876504e2080424e84970136262c4be81cb141a23cc25d8235112e0bf2100c56f0b1e07442c6832d088e064a09cc1dd003a267c33d8823159e383c100821b12fa02e422089990c3a04e210dc01d133e3884744899907122932100c151252d077600e899f0cf620a4602873283ab00744cf808f13422674029867b10523014399812512b60c84092895b05de1bba029c08f00a625b40ea801d133e19ec4d08b79003a267c092895b1342400c21e882315a621ec14c81dd045225f20eec24710462b4c4108d9b032609042b781d10891) (ReplayFast.packedGroup 6 0xa04054800103ea12fc018803901ce247c05d807308dd02ee2e5804f0c520ab41d385a280e7180c062866b00e62022054c28100023e243e1875d006201bc5be8038812b138c1938628811b00c420540578c7e093a023c03100de19dc74d8b5d06720c1c023404b9e2a00e2023c059005100c601880c5012a012c02b8c550b060a240238039011a443404082830002468c24c8a98812b015c0258031135e031484782831269015e33b8057017e01de357808480af012c1448047006200e434b826900520204141819d008e012c018828900720cfc88588471762031489782890072011c025833f2216212460280570062031402589a51caa1baa02bc269005200c404080010932011c025828900720cfc88588470eae1a5c685867705720aec0fc820f08cd011e0238031018a015c01480810002012c144803900ee015474c8eef207101de02b8076808f011c01880570052012c14486af1999015e02b8031008e333c04a804b217e0a2401c80550b66333204ac031018a011c0258289007202a42918095005102a64c0897f002611c204ac6af09ee0004249804b008e00c485f8289007201542998674808f025427b81e7012a0c540258031018a13dc0008289007214644c090e1008e25a204ac4e31be20a3c2718095015212da04ac4e3009628c426d84791caa0faa025c08d0c02025402582b7084d025604a808d0c0200c4667869500510256018808d012a333c014828900721abc02a80c501020004299869b109a1b5c17f833f06c9025604686010506012c08a85cb084e16841d783a7029609540f18c61043d0236018808d01e20002046c1a300aa00c40628533023d021600b818880e71ef424c811d0e4615c448f404b82b613dc0008031051200e4141804b00aa40e44248c05018a339c03984228097012c03bc6af0051012e27b8172806724b40a6802d02860d8c0618d6d01e500c60c8804b097e00c4141803309ee000414480390d2a0bfc19090030d5e10f402a833f00ee1a7431a82ef1e2d01de42686d7108e1d5c3a5833f0a3e1464439892d029a3d6c085829b024a076c3848e80809700c4144803900961a5417f86af00aa0cfc58a8f551099016635780be809700cc27b809480630a3c4f081510c3a1804141803309ee000414480390d5e015424a804b0062021c05d810503960f842a383490772220492b84e7108e136c3ab80dd01ae0532025c495006613dc00086af00aa0a2401c89e102a218744fe8601050618d42f885f300b2185c03b8085238e0364025854707761a6c4238bb101ae3adc4bf408587ca27541dc838680ef0a2401984f705061abc24a85f10c6a000402a828f0c4601dc04688470f7a02141dd8cab03c102161c38efd1c9d0166042847d08f619540258076806327840a8861d0c020a3c0198059046a00c40b78495020b1abc14184f7051202ec06c83e51101036600080550a6600e492b884710921f843ab8c0501ae21cc496897f130201c45b9863f076a19a206bc00109261c8c98580d7134a220c25e40d78ade09b205dc055000201dc01c88810776078419f807e80ef067401c4059806613dc00086af00aa0a2401c89fd051e0a0c35186170bfe10741c2805905fa04b48ae82191a16142c3b088451629016627b82890072016404181951102067202cc03900b217240ce804b89ae137c275848e8067125402582fb006617f41c18e2b00960bec01985fd07060a0c06b40338506012c01984bb0966058c05d4033873e00cc4f0817880af005c0b94033806617c4300804b01b218d414480391e1e01dc09e84f102520154685869b109230144f68090809700cc02b84950506012c2f982fd04b227f408283a3074e18ca082c4bb096605ac05d404b892a012c0b384bb074604140334167892a012c141904d09e2059c1178aa500cd059e2fe83830965012e025816b0305012e24a804b070612ea025c5fd0096000417786950335036614480d9092a138c2598063073e0e9c1c091d50729036624a80d900ce0e8c7e340d981b2138c2598105892a0e0c8bc40d989c600cc02b85f31b5e125417e807713c2138c259838109ae05dc35b407780c201da019c28901b208bc24a803309c603040be806709660e7c1d38381072a033c73e40c1939212ca019c0d905de060c06c82fb092a015c02582350512061c0188033070206bc35789e10ab612ec0608167020a065a0d7c49500660e0406c818705060a3c1178289097612cc27684f107da413403186330d060c2a019c0d90096062424a80d90bea34d411783870746019c1c48235030e00c430082fb00ae012c14480390d5e0ca402a855b018204140cb8167096e1a0c789803324ae211c3f087bd0b1a293433991ec818313c40604187830e12540d78381097506be06c85f5092a012c69a8387073e0e8c0d7868d080906be01486af0ab645620c3c0d90bea0bec24a82830096000414480b5035e1abc30e86230652156c02a8187070e11fc1cf848a830f00e41dd83e324ae211c3de8cab030d06be06c804b0311061e497898f131a0afc0ff41838d2a05e2025c2350096004417d8f2c81b3036402b8283092a17fc1c184b309e2413471686be81b312dc25d84ed056e41ca02bc2f700ad022679a892a80af015c144849505ea02241ad80d90bfe0e142178ef3035e1582044c49505d6)) (q (ReplayFast.packedGroup 6 0x3b942708127025a14d40c0892901930a3c8018fab019104b649a8079002224cc33d88290fde2ba43208ae710c60552093cae90c822b9c0cf8154824b042c0cf81a502470a9408fc2c90f5d041630684e106a603243568625045616aa07bc01700224c2c03c89330cf6208c3b28499125e124c49684a1126a188441587d510521fbc43180dd01c20eec5748ae704ca190407b8105124e0734495810b8a022b6a082c2b51fc103de0cf81a7020612d2070c4df14822c9c296892b173a2432042c01100f227c48b38f748093154400b404389320e2a008c079126a005c021892b09121a0441488211056301455d87d51f3e24bc0248f350c6a27c42be80110a5a15b428c81a7125a139448640118bf217dc05786ad010a450c00892e2811302642fb4049802e010c495893500f21a044108abb1f3e24bc4148b23180a122408f80891ed60e2431a89f10c020fdc1dd89c90bee113c01e404380f224d44318017020a010c024892f0d0220a4410882d180a2aa455d86d7042a085c7ce8f8903e216c4337866b048e03dc28f817b07690126082807901c2012402189351d9a07cc49380fb039a136a082c10501c301e4340882d0dae20ac3ea8821157620a4554893510c6005c085892f0ee63e747c4854107961c94277890d034e41645ae80e50a3e03842b68e330a6e055428e88b3081d042e00b84e10e49041600b8079020a042c33d8935105230143f7811f0902104c1dd83db07ae2f5449b8039002e387416e80f1037e019208fc6710cde180431a89f10bf220c470e80388217005c03c8105125e19f44148821180a2aec7ce83bb08261204226866f0a3227c42a885a7125904161d68724820319ac222866e807f19cc01f40878cba021a00cc4ff003103ce27f843881e313fc21a40ef89fe10ea001c0030a2d036e0778146810f021c14640d986e2082206bc72b01550006000859481ab000472240cd800248fa062c001225902ee00090128157000444540a9800226da053c001129d025e00089bc812b00044ba4091800213ea046c0011325021600084fc810300044c24079800224e203bc001124101ce00085d880df00044d84059800226a202bc0010bb500fe2b98575007d015641185a903ca0afc3b24011941a2efc11a80110b5610bc23981a080970e7c1c34047998a220201cc0010d7500d600086b88063105403f400180ee000404640298932476a000c0470f9e011c01a804b05aa20dc02b90bf006201bc053800100b2148c24980290d5e01542998d1b050200e202cc035014e000402382d5009620dc02b80c5006201bc04b80130d5e01542998ef68097015c0628035006201bc02580a7000214640f386af012a0152025c7cf008d005e00b8000808f011c35b8085008f1abc1408057010200040238035018a015429980a902ea012a023c04702f2395418a4047806a016448e8035134a00d402b8047135d01661408058808f0314301866b1826011a02cc039006201bc199803900ae00d450187590fde42fc0628bba80af00d4018806f00b2015c1408073130224548e9916d25d901ce01a8057014e055a02bc05709da01a6142816880af016401a817900ae04042eb8c61054e2a7202bc03100de05e4357805500b200d414080390096024402b82488097015401883d508a6012a02cc7cf024e016401a80550f9e4dfc018806f00d2260431f809480d301649bf87cf00d2055a02cc03100aa00d414087cf014e00042998519107a260201ac179006a016431a80c5015601cc2e582d501b601e478b8061019a09f203cc06d20d618a2039c1790d5e05e401a80590c6a03141e98101065601cc03c8000815718d40914059806a01642e580d48153000401880a900dd01fe28d858a80e7100c0404059806a05e4018806f00e6016479280db0d5e00e402a89db10923014335807f08060004054c519012b093c4b4407f8102055c0094059806a05e4358807f01020004018806f0d5e016402a407f806a05e4358807308060004357807980aa14cc0544073806a138c3e78073012a0a0416c85bf01a901ce018806f02f21abc02a80350f9e1ac4040800100b314cc02c880514d22cca02cc66b1e6a005201ac1790cee00d402c40418bce08742f24035850200c40378073067205e443b80390416010401a89171e4a1f3c4b5897b049e0314322852b061a263403c877910120b6c181854280f31f8435a83e8806b00c403780390672010410586971d361e043bc87770eea2bd43ab874514d20e3c6a189db18c62ae40f48635061a170c38e873b0b9e00d44b58ed3204d01ce039807903ce01cc03f8079000200c403780ab122a1abc3c08054815701e40ab40a98a32435a03fc0731e4a0b5403c800103ea00c403786af00aa0a0401c83d519da01fc2c9884710960eec06e87570faa02a40cc875b0b8a07a436840a98ada146488b40798502005c35b8073010212fc314843300f212fc2e9822280f30204219908313a6088a039c07300621f3c07882850c5210cc728807880e700c43e784bf00de00040398281007202a42e58115028a00a4289855f0fb21b5c5d140a9850200e4000849900621f3c25f806f03121abc02a83d515fa211c42487bd180a02ac08e851f10be02a40488ddb039e14ea054c281007200c40378afd108e213436b87570f9e173c09f40738f9e) (ReplayFast.packedGroup 6 0x17741c4805700fa29344b8898f0a5e038203ec96f131a3e7c4d240579c421a5460e83811d1a0a0c0514019802e4a5c0698e2102620a0c09c84bb0702022c6838083035600640b64053850200d434a804f002e02fc1418057213a1a0441089eb00fa0e2460e80c507020b6407a84b1023e02ec352805309bd01f63008681104227ac4148c05097601f43d78a1a82af25bc4758ada80fb005c142807d0d7a114407991451dd9015e1418695009e02fc0668681104227ac3008c1d00360e0402b8e4f1ed6286a0a1c389019904e604884b6817f0a0405f40d181a205ca098c695252e307492f411b80160c7431383af0b7212ea086c43f0ad902fe05f804f006a046c068810d06461a4c3a184ba821b4a5434a8601002e034473e808d0932000402c80a70156025424482830c5212ec1b783891d1a0e04051806f0ade278c1e287c90c8204346f7411b817e00d400b804f014e0a0c071811b00d201dc04684990002207208dc01701c6029c1998077034e0254244811b05fe0d9c3bb877d0e8a1f540ab411b814e4a5c34a80d30c0212ec1c48c1d1d1a0e0405184b700de024408d852d09be022e0458185091d046e04a84890ada05e43e88757186e134c15c40bf828602fc02780d5005602a408d9295002e42740468499014e02ac04a8489164a01bc0ba86350c7a18ec0be82ff063a002c071843d066604e40998131061a46c42a9417d81a21a5405dc4bb183a0e0405d4175893202ac4f68809100e147c3de87f7039e01040ba411b828602fc00b80a700ee046c0468001093220740ba411b828602fc03b80a9002e00ac027805900d202540b1811b0c6a18a40bdc057031d046e08d89ec80d313840344179812a122440589ec82eb0a0c071404f809e0a0c0698aa325021a541d785b882e70ea4116416b8ade190452d41698a6a0c3209dc33b0275059e41686d7005a062a0b1c0a9005601bc03b80950c6e27b4403880f0fee1f542818cea823f1a044148c05023e186479a896e823f42fc3408823159e20ac3ea858d00ba047c085801482231a24054406780ce12dc0b5869481fb0e7c3e540d9888e0362077c2350cb617e204bc6790d9e18c4411882903b21fdc60281108077038c4ac8499203500ae054860101fa016401d806f0aee00ac04b863701de058c04a8165014e0eb403785a5038e06e20b2c35900360814140924a82c700ac04b80fd00b2050c05f80ef015200ec03786370aee005c30083f102c62024403880f10221ef43fb87d50dae3e7c046816502ce05140a6c0730299059e24486070c1202ac3008077034e140c2b6851f0bde14d4298869503260bfc152826106d1059601d806f0152058c4048bb10c6e15dc5dd80a682c702a4037815b8c6e3cd20abc56d0a0a0b920aac69502ca12ea0a2cbd323f63592077c143028a02fa01dc15501fa01640a180bf0c0200ac04b803b01de16940df924a81df01842cd8359002e081404040618b420d640df83a503c601844e540cb834e38fc065877d0a0a41b201dc143017e03f402c801700760454040403b82aa029c0a180bf0056025c03c80fd00b202a400b8601012a051401d80e30d2a400c18f83af0b4a01940dd801b01de19742e4847308da1162077c48d01de10da01dc333060239847ee877b0bc200ea0aac0fd00b2180401580970c5205542d282a90d2905561d29280829b0e9c2cf4031844200c20a5c51b0829051e17f83130d2a025a0a2c0170103146404041438d2e00d209fc519002e00d209ec4ef1585012e24a83d7009504b60d2819f0aa903f62c180fc823f180c994409f86a61974844809e81fb02a4301805881bb2644301898c805718140544011802216a403c8863002e00ac07e89330cf6208c4148821105630145548abb0faa047c06e892f09323e741dd8e77126e3eb40f48f9b0582049e7ce8499024e38ec338866f059237b422141279f3a121424383d10f22049628f81da824701b410385f90bfe006c311847501e10376008802b125601e433d882113d60f7c1018927035a03746e3411f802200ac49580790cf620844f5852d0ee60f7c1018927035a13a426e80dd81ba03e415e9053163d03f6008802b1256005c08a8724805701e47b6802b126e01e443180170d0220a44158abf180a1f5407e8adb033e2f8407b863b1e6903f603c8f6b0a6214d403c8681105a1b5c4148c050a3a24ec4318d4701ef182430381a51e6a076c07e402b80f2004401c80f70a5a42947b586010022194c2fc869520ce00aa07bc03900f21a0441587d50022194c2ee85a9002e2b6c28c81a7125a2434070892f1cfa13942ea84b30bf227240e280c681c31a0441587d515b6067c00b882d0dae208455d8829180a1a5c7ce83c100bf1ebc79a850d04ce017a017c02f023d01262448adb1c76067c0914011802201e433d882b0faa20844f588290fde301441189352616218c00b87650c42124c24c84a1125a24bc07b8125077603840248127010a19041ae4085810a0f3a093c499125e3cd408585b1034e0af448680fb124d02163c88795069607dc14f4049802e12644978049092624b404280790cf620ac3ea882d033e14d40858181125624a4064cee509c20322092c017093224bc0248493125a12840428011126601e433d882b0faa20a43f78c05105a24d4985886315d2099432081251256)))) (q (q (ReplayFast.packedGroup 6 0x20ac3ea807b123a14d429881a7177a146c28f84f8802b25cc00a809712e1007e00580350cf620b436b882b0faa20844f588291646208c56980190022005c144801f129225bc24480bf09ca01a42968adb096e12cc05a8389053a383c1fe8361041a0ae205fc96f10fe23ac0ab804f0a6a146c05dc51f022d007e1448019006a007c02ac65302f6125200fc00b006a004400c84a5003e39f405a8158803f035c33d8823002e007c4b98fb50d9e015473b401f802e19ec41587d5104227ac4148c05157e02ec00f894d121e39dc0d3810a81773ddc017c60317c1007e244852d003e2a2c356401f8662192c2c482ba803300640008035011a016400f800b0022005c017806f017602fc06884990f76131c1e585411a1e1d542b780ab07e2129428a8071023a036c09d807703a21e2427785d5000a06f434a40bf806a007c00c808d005e01640378001017e034614480a6817f002c0088acf16e615bc00b8499015602fc7ce8c170f86190c320875d1d2a0c3428d8124817f002c0088acf16e615bc0558017079a02fc03b84ef1ad502fe24c87e301ce146c28f87c303261d741ff40bb80b202a40378637211d00be02c800b005e02a400b808d09320c5c0084019803e0fc401a800b0022005c252867d104602ec00c898d017e00bc4c782bf01a1034e0d3815f0ad9034643b83f1002e1294066c67d10462b4c62487610eca188428d851f0a0e14240f6807f0f1607440028a64805f058401740bf931a21dc5678db1132242dc3b286cf00ab358400284a103a204ba00cc035002e19f44108abb1f12208c56780bf161a00644d2828910422aec2a0849913d6208c4a480711d2a03b402a842b0ec9006601a80bf0cfa208c00f80bb10422aec0668289002e12643b2856f129600648f640cd806a005c24c823c817f002c33e8821157600d400b84990176131c1dd8011003e3e244f5882307e20b7c2d4802f10ae02fc4d3851f051212643b089491d2a03b4062c25b1ac20de41a0850b0e3e04da05fc67d10462b4c624801710561f5424c882115763e2442b85a9105230141f8805d0ae6049a017c2cd002e00bc144865302463eb205dc00b003e00d400880170a5a14bc29a8531131a21dc1f880170176263c15f866700a719f441487ef1046188402e84a1010a014a05dc017005e02ec333402fa14a00bc24a40bb931a21dc33e882113d620a460288231b62264406e805d0d9e358476d84a103a20a1a017c0fd085e192a00fc0350016004400b801f0156025402c808d000202ec017806e817712642448f9f078a15bc14987bb182e146c56786430c822dcc096402f80020a24017405f831a02a2017c017011a126402c80ab014e017c3e887d30fb21ef43918d71180a1b5c68784c71c0203b41e083bf065a04ec017405f8b52005c24c848900b202ac34b84a51c7a15b40cf81a70176177424a836f018a0f0405f87590eae30143bc805e818b12642448ca9174e1efc6028b2307ee16143d740bf802e12641dd83c11f5a07a415c82bd02760d8407683bf154e117a05dc02b01aa1c8c5f0406b8c262e1a00fc035003e01ac43f896f00862632035c00b006a19ec411801f159e00440358b0d051202ea021c0170cf620ac3ea882115763e247ce8829180a010c05140bb8cf620ac3ea882113d620a43f7882315a6005c05d896b128a263c28d8adb189205ac038812c8177005c24c805d1cee15bc070897080d70a2401a82cd001619ec411801f10561f544148c050ec22b4c16f8011002e129406b80bf017625ac2de89450a36122456d8c4902120cf419d80030a3e0d84024819303da383c33784630e36101c035850a817716a433d882b0faa208455d8829180a02ea05fc0d70cf620ac3ea8821157620a46028017094a02fc4b589450a36059c17f8f6d0d2902fe2d480bb802e3e741dd80bb1f5a0a3c10340bb802e3e247ce849901ae028c73b897281472b6c07083c10f5e05c407b401f801600d433d8829180a208c569882d05be004400b852d0a5e14d4298887712d62634624801f057e263c79a86350a8a4c84321904b0e760b8c09082270c421d94250840702060744379401f802e14bc4b58489131a14b41448121003e0cc485280a30d59007e33d882d0dae00b400f40a3932218d45db401f8cf6208c569898d189220844f582df002e0ae40f4801f0146429200fc98d10ee19ec41089eb10461fdc5678991216e037473b83930256128400f40a3892a3eb41f1864a803313bc00c408b979e01ba026c28b0099020e17181d1080d01a626b83e522ed00a615984ba803304f42ea900680170a0405f80190016046c01480d1006a427434088290fde208418e82ff00d21774041808b128a0ccc4ac408b9576005c297807d066625047cf80e0810702fc999801880fb005c297886b127e25540ae80e080d3034484e868110462b3c7ab81a904ea050c5b04029850200a2027c4830a6215b2014c019063a02fc17f8f57104a2212010c95f0042247200cc029252e034c00c84bb073e18a2014c01900d21a541408035009e005c05f89e513d61a04411807d217e0a0c014876480fb00d400b8019050618a407e845101e611d423b937a80af247c8bf899080a7040c635401980a600d402b82810031015e84e80cd00a6388434a8601017e00d484e868110462b3c4108abb002e) (q (ReplayFast.packedGroup 6 0x3400f877700b6010c2728d65028a17540bb80c080b70a2c270810502ee237c094404396ba01da011c13306fd0036037856f060202ac04684990eca1bec3bb87eb140e0034021851f16e60ed401186130592076c1528545079a2ba2011c56f0eca008a026c009004a0164037800b006a004400a80e300563e62012c009001600d4008801501c6007c3978059005a080c02d8653004a075c10881e9009a3eb202dc11100b1010e19a8364805b0024005803500220054071801f0eee0c0416d80a6803f002c01a80110012005407181b700b1002600a800b006a004400b84a50d1a007c016895d134a0c0402185dd0cf6383c4118829104220b456987450c4230143f789eb15761b5c5a0800d00b6018c0048b5916aa091c1218335034e023c17382970e063b2a004cb41016a0c0443f801700d20d640048ee71236139407d8d08801306cc004834b0ffe151433581010c3501a60d9887f131a14bc7ce8dfd07f20cd47304063801a0c0443f805d084a1284031840700be0b8c123808e80c706c428482e680bf0d2c049405b8352280c4a44043801600d4008802d002a2574180801f134a21fc00b84a5217e269c02184bf00b6186433d8e0f2036208c414882b0382128424f8055180a1fbc3ea833705f23cd45ea83bb010a2f4c29888eb0179016e01a800b002e004400a802d003e42fc4ae81a9151201563a287650a122eb2027c407082a1cf411881ec805b007c0058015006a19ec4118acf15a62c34027802d0ade4522027c00b006a005c0088015003e013a024c56f0091013e33d8823159e2b4c624895f0ade2c3441587d510521fbc3b2849912b201540e881f702fe1384027405592be15bc33d88230eca12843108acf15a62c3419680a080933cd43218048805b00441808017094a2b4c3b28c4916820a6c250849f03a2101c1b98703005a19ec180882b105a1f5436b800d06ce0cd417185310179013e4aa8049891201ac0b5805a805b06941ce401f8016005401a8011002e16a400f85dd005a21fc4ae83010092080c4c6867d093214bc411882115a61d9455d8b41053606cc7ce8dfd06f60eac2c04049801600d4008802d002a25741808017094a06a44a4887f009100b601a801f001600540168203002219f4411882910422b4c5548abb1a1a005c4ac8f9d07763eb40f484ac805b007c0058015006a3164016805f016202b400b84990ce61774008867b104620ac4168acf15a61d143ea86d714aa312402a8a531cfa013c1808b4103a2101c39e850923d101566868958805b007c0058015006a31642ee8011002e00b402f809b0162294c02a404f927e2554488806b005f12240d38bbd009e00ba02ac67b10462b4c6248a550e8a307c3b2857308220eac3a0805510462b4c6248a5512aa018c2c38f6a80c70c4428d8192805b007c0058015006a3164008805f013600b202fc653002e07148788f170bfe018c23980f0805b19f441187650ae6307c5698c490e8a035c2ee801707561d0401680558602052c8f4402d8cfa208c3b2857301ae307c1b9872108222b4c624882b0faa208455d89eb10521fbc3b085dd002e256449f807d0a5e3e7428f8e9507e2029416281370171007e0058015006a004400f8203005a25740d483011ead012e18080498cfa146c0b3402d8022005c252867d0096127c250882315a6295441686d710561f544148c05000a258413a83010059001624f84a10d9e077c7da860303a202cc203832d05c61e1c29a8049000900b6016836308bd012e33e882315a6295441686d70e8a1d9473b857312c209d4180802d06c62eb409a845e803f005400580350022005c252801f0085006e00d8358808719f44118ad314aa20b436b882b0faa208455d898d12ba269c297851f09322d04180881301fe0a6c0d98dfd065a1bf406181a716aa029200fc00b002a00d40088017003e19f44118ad314aa20b436b89591b6226445a0800d06021d940e081df0105007e0058015006a004433e88211576005c7ce852f10462b4c52a85a9094a010c00f8d0d12c1007e7da81df01b1006600b852f0085005601a8019003e00d400c804b051e015400a84e50baa35640038b050702155c2bd400789ca001c26b81771391016e096802e802b00d400c804b00aa0054037809509120164055800b0022005c03b8289034e029c02d87dd0fca1f9c51b87d50dae05ac28f856d0a3614d408b405b814e0164037856f00d62dcc045860100b61e743e8405b834e1224055851f009e076c0178147027607ec40f404b802a025401a80590016017c008402f8a3e15b40ed8168802b00d400c8015003f0324772860d002e03cc0254015802a00d4005867b003e20b436b882b0faa20a460280190022005c4b78f350c3201a405f8a78802b007c0058019006a004400b805b00d20a2433d8823159e2c34252802f002901a62728112805f19ec4118acf161a20b436b882b0faa20a43f78c0515a62afc85f8c4900d600bc79a816b0c8618dc024812d129a14d405d402f805e26ba02dc289006a002c33d8823159e007c586882d0dae20ac3ea8019097e004400b805b1282244c4b8856f01a6014e29a853100a5016e33d8823159e2c34415801700b60b4c487405b8cf6208c5698acf189220ac3ea88290fde01a42b7816b00b601ac096810b00b901a633d882d0dae) (ReplayFast.packedGroup 6 0x15744c08c4900921d94066849900a5000e33e882d0dae20ac3ea88230ec22b4c56780090022005c0168493128625fc28f8c49093e124c33985010a12141c93d807f03da000c0e8878b005e00da016c0170a3200244a1897f002219f441686d710461d9401683c912ad00b600b80110ca6147c016400783d2001a016c67d104227ac55d882315a63124016897b0a3631240c9841102b2027415e828f03d241ac04d402d9d2a147c28d803e805700d400b8519001a00d40088017000221cc4c1897f005619f4414882b180a1f54002402b930639dc4bf40298aba0172012c53102d100360068023806a007e00f8016801b0a04006400f80020eec01a80170a5e21cc2d480a30cd625a431a85cd0b81003601a80170a32000401a800d001e187401189810cf620844f58283256d008e329814f0bf201b47d683850c51003e01a80170a3200044c1867d104620a44168c050dae003a009d0eb1301003e3b08745000200d400b89430a3621cc141895723a6358400785010a12141c2a7803105d1003e01a80171ac21d1412d876505b60bfc1818695082a180499b82e8801b0a041418035001a005c0008519002e250c4ab867910421dbc4f58abb130231940f48fad07763e7484f897a801b0a0401a80170002003c01a80170a32000433c882d0dae20a46028823159e21cc4c18013128615c40ef80b30506255c199800d0a8500861448956803f0004040400f8a3225fa006c60f16b2163a005c61d0bf217dc41891431c39002606b8862800f45a41084001806a001c004800b00f20004006861d075a22ac2fc81291c3a071c31a816f001e029c1448154801f045403780ab03e60844397872d15ea2b4c4f588090532312c03882630cdd003608a806f002e02ac01580a90aee18dc7b48809100e20443de8bb10fee1b5c87585e7014e059402080771d0e3a6c046826101ca2f5474b800e8003001c00480350016003430e80210046007c0008007001601e401a80170012003401080e3014e00b42728c59004618747108e7d18e2031c033803d013246a2000c0070016002401a800d0042008c037861d00020252011c01701c6187403c8653009617e410181c5014e316401680ad1cf9008630e8021029a1252000c017011a000424c8b370f7e2c8c601838900e6167a010c0ef0ca6012c5068bbf0406011a006c007012a00d400b800b00f200ac054802101c6009403785770c6e27b440387450fee008c28f800c804b002c0038021005600240128028805b0ccc04a8489019601da014c07901c60c0404a84890ce2204436b82db02ca029a012c00b000e01e401080e3060200ac0048035012a1224012820317a2029a012c001154601e40718301012a1224338810d1022069c36b807705b6033c01480a6804300d400b8007015200ac04a8009004201bc5928163011a13940a440218012002c012869520060ebc1478064803f05341ac4007801600d400886970012007c00383ad022a008430e8e1d1156071c2fc867b0c6a04a44118829105a05bc5698c0515521b5c52a8b4112be19ac3378211090a07c40f980750c3d008600480071d0e00240058035002e004400f8007022a0eb433e8823105220b45698c050fde1b5c52a802d06020a6c05a84b909de363c6b080210c6e27ec2bb901b05f23d94250805e805b257c01d8960800f007c005803500220024021861d005a19ec4118821105a2b4c4f586d7009a001c1808a11074e0ebc1ac8045007a04640444045808a13941998a0304ad001e33d882b0faa20a4602861d12aa3cd431a85f90bee02bc0e280990a5a2b6c0d380e9000e2442026c67b10462b4c4108abb002e01345a081c700e61d7a026c14112bd012e32985f9029e3b147d68831009a01b2021c01f001600d4008801700121294016867b104620a460280430602383c05a8029009625c44b989410aee0ccc02a404d840a0d62025c3011c1e19ec411874500462b4c52a882d0dae20a4602804b1e6a18dc2a28b5d129a340c37f8eca8097009c4a5404392be25540ad8960805b010c004801f001600d4008802d006a080c00580110cf2208c4168ad30dae012c180829b016a12dc1e48044809719e441686d710462b4c00f800b006a004434a82ff053602d473e8232805b19f44118ad314aa00b484983a714220c044aa801912b100b633e882315a6295441686d7002e129402580190059012e4ac83c91289010e004801f001600d40088017094a010c1018f6d10de00b2021caa3008600a484980cf012237c2021c67d10462b4c52a8017094a3db4016c9551282009e199804a803f002c01a8009004e007c0084027801200d40168e870cfa20a4410882b0fde2b1c0134041875a13bc1484027822a0eb46fc84bb09de02d414480eb00ae43ac013898e805b002400580350022007c004800b006a004401680410cfa208c569869520060ebc039815280830b7c7b6860110de25c44b9867d0a9215dc02888231052121c3fb8c050fde0be402089fa805b00d40058009005a009601a80091546189c012401f8c3a007a020c6011546179c0a8825f0e72064a016c011003f007c24a4025802e0a2424a83a7010e37c425d80f3019e1af4048401f874e03a200ac0b701be043a006c0ab005602a431b804080130024012802d001600d4008801501c60c0402c8017009a))) (q (q (ReplayFast.packedGroup 4 0x14bc2a0811d1bfa0072004c0030002001433e88290fde004c4c182ff1c41001601a80170a32000400680350cfa20ac3ea8821157620a46028003002e21cc0028203001225ec29780191f12006c26389690b9a35540308601001d0016000800d006a000c00b8943000a002c4c1851f0029002e001800d006a00043298e2300150056008894310e619f441587d5002e009c4ab8015092a021c1f2801f02de067c471810b0b9a25a200fc67d105230141788873002e19f441686d7104227ac4148c050a36045c0af82130cde1824658812c802b250c439867d10461d9433e882d0dae20a4602815f0426177c3374007834e00545de834106960b8c01284850ad9001601a800110e619f44108abb13d6208c3b080030b52005c34b839712f614bc28f80191d2a3e24263896901da0eec2e685c10b8a194c0f4898318ca0312001c035003e04fc000867d10561f544148c051046000c4bf8007000200d400b8873001a00440028ad31892127c3a2828912ae2d040e8851b009d001e0008029027e0004001800712fd002634b8203072d001e000800d006a19f44108abb10522aa400b8009000e3eb41dd8f9d12f6027c84490a48013260c8b486ce8007003401a80010056004400b80090006146433e882b0faa20a43f78c0510462b4c567894312fe) (ReplayFast.packedGroup 3 0xc040104009800226040068ad3006a00448ef80171216260c87085b505f23abc6b084a10512255c1808f6500bd001e00280011302003401a80110cfa208c56991df105a1b5c41587d5158e208455d89eb10521fbc6028003002e250c0388013130618740048e0f0532041c0e3875f001e06cc70e8579000e24540058033002a0ccc07789568017147c0054015928625ec01985ab06621ab431a81291e6a03e44b48401081a136a007c003000200d400b800d0022001433e882310521fbc5698943104227ac4c08013130600240838e0f0c3a20b436b805d09322844019833312ae003c24a86351391003e86c85b48017)) (q (ReplayFast.packedGroup 1 0x14640068001006a004433e882315a620b436b88290fde30140028003000e002430e800b0532071c70e835913920e8431a8422801700d400680110002) (ReplayFast.packedGroup 0 0xe40118035002e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  intro h20 h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h113 h120 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,Z937,Z1828,Z2753⟩,⟨⟨(R u71 Z310 71),Z3926,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 (R u89 Z1246 89) 121),Z2011,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z521,Z4009,Z521,Z521⟩,(R u32 Z1482 32),(R u46 Z2277 46),Z3415⟩,⟨⟨Z709,Z4117,Z709,Z709⟩,(R u65 Z1670 65),Z2511,Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3858,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1022,Z1866,Z2786⟩,⟨⟨(R u1 Z377 1),Z3947,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2083 57),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z569,Z4029,Z569,Z569⟩,Z1517,(R u48 (R u46 Z2340 46) 48),Z3446⟩,⟨⟨(R u32 Z751 32),Z4138,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1722,(R (R Z2589 u113 113) u122 122),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,(R u6 Z1915 6),(R u56 Z2812 56)⟩,⟨⟨Z442,Z3967,Z442,Z442⟩,(R u89 Z1350 89),Z2181,Z3319⟩,⟨⟨Z613,Z4065,Z613,Z613⟩,(R u32 Z1543 32),Z2393,Z3524⟩,⟨⟨(R u65 Z830 65),Z4167,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1751,(R (R Z2641 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3904,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R u7 Z1971 7),(R Z2855 u120 120)⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,(R Z1449 u25 25),Z2251,Z3372⟩,⟨⟨(R u70 Z661 70),Z4085,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1590 32),(R Z2432 u112 112),Z3591⟩,⟨Z889,Z1783,Z2704,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z947 u84 84),Z1835,(R u56 Z2757 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3930,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u89 Z1255 89) 121),(R u56 (R u48 Z2028 48) 56),Z3098⟩,⟨⟨Z527,Z4013,Z527,Z527⟩,Z1486,(R u46 Z2283 46),Z3424⟩,⟨⟨(R u71 Z721 71),Z4122,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1693,Z2551,Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3862,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1032,Z1883,Z2797⟩,⟨⟨(R u65 Z396 65),Z3951,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u89 Z1300 89),(R u46 Z2124 46),(R u128 Z3247 128)⟩,⟨⟨Z578,Z4049,Z578,Z578⟩,(R Z1529 u96 96),(R u48 (R u46 Z2345 46) 48),Z3488⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4150,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1730,Z2594,Z3697⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3884,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u6 Z1077 6),(R u6 Z1924 6),Z2817⟩,⟨⟨Z454,Z3973,Z454,Z454⟩,(R u89 Z1360 89),(R Z2192 u44 44),Z3325⟩,⟨⟨Z625,Z4070,Z625,Z625⟩,Z1553,Z2399,Z3564⟩,⟨(R u20 Z847 20),Z1758,(R (R Z2646 u113 113) u123 123),Z3749⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3910,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1132 u24 24),(R u7 Z1978 7),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z486,Z3993,Z486,Z486⟩,(R (R Z1454 u25 25) u61 61),Z2258,Z3378⟩,⟨⟨(R u70 Z673 70),Z4102,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u32 (R Z1611 u24 24) 32) u64 64),(R u48 Z2444 48),Z3602⟩,⟨Z898,Z1794,Z2723,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),Z1846,(R u56 Z2764 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3936,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 (R u89 Z1261 89) 121),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4018,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u32 Z1493 32),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3433⟩,⟨⟨(R u71 Z729 71),Z4127,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1704,(R (R Z2565 u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1041,Z1892,(R Z2803 u120 120)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3957,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R Z1321 u122 122),Z2158,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,Z1534,(R u48 Z2384 48),Z3510⟩,⟨⟨(R u1 Z798 1),Z4155,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1741,Z2613,Z3710⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3896,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1093 70),(R u70 Z1941 70),Z2832⟩,⟨⟨Z463,Z3977,Z463,Z463⟩,Z1405,Z2201,Z3333⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1576,Z2421,Z3570⟩,⟨Z854,Z1769,Z2687,Z3760⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3916,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u71 Z1994 71),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z495,Z3997,Z495,Z495⟩,(R u89 Z1460 89),Z2265,Z3385⟩,⟨⟨(R u7 Z691 7),Z4107,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1644 1),(R u57 Z2493 57),Z3612⟩,⟨(R u20 Z905 20),Z1799,Z2729,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,Z1850,Z2771⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3941,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u57 Z2076 57),Z3231⟩,⟨⟨Z557,Z4023,Z557,Z557⟩,Z1499,(R u48 (R u46 Z2330 46) 48),Z3439⟩,⟨⟨Z739,Z4133,Z739,Z739⟩,Z1715,Z2580,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R Z1902 u69 69),(R u56 Z2808 56)⟩,⟨⟨Z431,Z3961,Z431,Z431⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R Z602 u5 5),Z4060,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1538 32),(R u48 Z2388 48),Z3517⟩,⟨⟨(R Z814 u25 25),Z4160,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1745,(R (R Z2619 u52 52) u59 59),Z3716⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R Z1952 u110 110),Z2846⟩,⟨⟨Z471,Z3983,Z471,Z471⟩,(R (R Z1423 u84 84) u96 96),(R (R Z2219 u105 105) u123 123),Z3341⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4080,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1582 u96 96),Z2427,Z3577⟩,⟨Z863,Z1775,(R (R Z2698 u84 84) u120 120),Z3764⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3920,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),(R u71 Z2002 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z507,Z4003,Z507,Z507⟩,Z1468,(R Z2272 u112 112),Z3405⟩,⟨⟨(R u7 Z701 7),Z4112,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1653 1),(R u57 Z2502 57),Z3616⟩,⟨Z913,(R (R Z1823 u44 44) u52 52),(R (R Z2748 u113 113) u125 125),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,Z939,Z1829,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z311 71),Z3927,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u89 Z1249 89) 121),(R u48 Z2016 48),(R u128 Z3095 128)⟩,⟨⟨Z522,Z4010,Z522,Z522⟩,(R u32 Z1483 32),(R u46 Z2278 46),Z3417⟩,⟨⟨(R u71 Z714 71),Z4118,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1673 65),Z2541,Z3625⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3859,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),(R Z1874 u5 5),Z2787⟩,⟨⟨(R u1 Z379 1),Z3948,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u89 Z1296 89),Z2086,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z574,Z4030,Z574,Z574⟩,Z1525,(R u48 (R u46 Z2341 46) 48),Z3467⟩,⟨⟨(R u48 Z752 48),Z4139,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1724,(R (R Z2591 u113 113) u122 122),Z3661⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R u6 Z1063 6),(R u46 (R u6 Z1920 6) 46),(R u56 Z2813 56)⟩,⟨⟨Z443,Z3968,Z443,Z443⟩,(R u89 Z1351 89),Z2183,Z3320⟩,⟨⟨Z616,Z4066,Z616,Z616⟩,(R u32 Z1544 32),Z2394,Z3531⟩,⟨(R u89 (R u65 Z832 65) 89),Z1752,(R (R Z2642 u113 113) u123 123),Z3724⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3907,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u7 Z1974 7),(R Z2856 u120 120)⟩,⟨⟨Z480,Z3988,Z480,Z480⟩,(R (R Z1450 u25 25) u61 61),Z2252,Z3373⟩,⟨⟨(R u70 Z664 70),Z4087,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 (R (R Z1608 u24 24) u28 28) 32),(R Z2433 u112 112),Z3593⟩,⟨(R Z892 u84 84),Z1784,Z2713,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z948 u84 84),Z1837,Z2758⟩,⟨⟨Z315,Z3933,Z315,Z315⟩,(R u121 (R u89 Z1257 89) 121),(R (R Z2061 u112 112) u120 120),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z528,Z4014,Z528,Z528⟩,Z1487,(R Z2302 u61 61),Z3425⟩,⟨⟨(R u71 Z723 71),Z4123,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1695,Z2560,Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3863,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1034,Z1886,(R Z2800 u120 120)⟩,⟨⟨(R u65 Z399 65),Z3952,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u89 Z1301 89),Z2126,Z3257⟩,⟨⟨Z579,Z4051,Z579,Z579⟩,(R Z1530 u96 96),(R u46 Z2354 46),Z3501⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4151,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1731,Z2606,Z3706⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3885,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1079 u24 24),(R u46 (R u6 Z1925 6) 46),Z2819⟩,⟨⟨Z457,Z3974,Z457,Z457⟩,Z1365,(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨⟨(R Z627 u69 69),Z4071,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1560,Z2401,Z3566⟩,⟨(R u20 Z849 20),Z1760,Z2675,Z3756⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3911,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u71 Z1988 71),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z487,Z3994,Z487,Z487⟩,(R u89 Z1455 89),Z2259,Z3380⟩,⟨⟨(R u70 Z676 70),Z4103,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),(R u48 (R u46 Z2450 46) 48),Z3606⟩,⟨(R u20 Z900 20),Z1795,(R Z2724 u61 61),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u20 Z975 20) u28 28) u52 52),Z1847,(R u56 Z2765 56)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3937,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u89 Z1263 89),(R u57 Z2070 57),(R u128 Z3199 128)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4020,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1494 32),(R (R Z2326 u110 110) u125 125),Z3434⟩,⟨⟨(R u71 Z730 71),Z4129,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1705,(R Z2566 u58 58),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,Z1895,(R Z2805 u120 120)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3958,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1322,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨⟨Z596,Z4056,Z596,Z596⟩,(R u32 Z1535 32),(R u48 Z2385 48),Z3512⟩,⟨⟨(R u1 Z802 1),Z4156,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1742,(R (R Z2615 u52 52) u59 59),Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3897,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R u70 Z1944 70),Z2843⟩,⟨⟨Z466,Z3978,Z466,Z466⟩,Z1411,Z2205,Z3335⟩,⟨⟨(R u6 Z638 6),Z4076,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1578,Z2422,Z3572⟩,⟨(R u20 Z856 20),Z1772,(R Z2694 u120 120),Z3761⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3917,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),(R u71 Z1997 71),(R u57 Z2926 57)⟩,⟨⟨Z496,Z3998,Z496,Z496⟩,Z1462,Z2269,Z3386⟩,⟨⟨(R u7 Z694 7),Z4108,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1647 1),(R u57 Z2496 57),Z3613⟩,⟨(R u20 Z907 20),Z1800,Z2730,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1011,Z1851,Z2778⟩,⟨⟨Z368,Z3942,Z368,Z368⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u57 Z2078 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z561,Z4025,Z561,Z561⟩,Z1506,(R u48 (R u46 Z2331 46) 48),Z3441⟩,⟨⟨(R u32 Z745 32),Z4134,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1716,Z2583,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),(R Z1904 u69 69),(R u56 Z2809 56)⟩,⟨⟨Z433,Z3962,Z433,Z433⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R Z604 u5 5),Z4061,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1539 32),(R u48 Z2389 48),Z3519⟩,⟨⟨(R u65 Z821 65),Z4161,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1746,Z2626,Z3718⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3901,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,Z1958,Z2847⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨⟨(R u6 Z650 6),Z4081,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1583 u96 96),(R Z2429 u112 112),Z3578⟩,⟨Z870,Z1777,(R (R Z2699 u84 84) u120 120),Z3773⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3921,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,(R u71 Z2003 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z510,Z4004,Z510,Z510⟩,(R u89 Z1471 89),(R Z2274 u112 112),Z3408⟩,⟨⟨(R u7 Z703 7),Z4113,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1656 1),(R u57 Z2503 57),Z3617⟩,⟨Z916,(R (R Z1824 u44 44) u52 52),(R Z2750 u125 125),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,Z942,Z1831,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z312 71),Z3928,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u89 Z1251 89) 121),(R u56 (R u48 Z2019 48) 56),(R u128 Z3096 128)⟩,⟨⟨Z524,Z4011,Z524,Z524⟩,(R u32 Z1484 32),(R u46 Z2280 46),Z3420⟩,⟨⟨(R u71 Z717 71),Z4120,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1679 65),Z2547,Z3629⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3860,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),(R Z1876 u5 5),Z2788⟩,⟨⟨(R u1 Z383 1),Z3949,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u89 Z1297 89),Z2117,(R u128 Z3245 128)⟩,⟨⟨Z575,Z4031,Z575,Z575⟩,Z1526,(R u48 (R u46 Z2342 46) 48),Z3479⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4147,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1725,(R (R Z2592 u113 113) u122 122),Z3665⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3882,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u6 Z1074 6),(R u6 Z1921 6),(R u56 Z2814 56)⟩,⟨⟨Z446,Z3969,Z446,Z446⟩,Z1354,Z2185,Z3321⟩,⟨⟨Z619,Z4067,Z619,Z619⟩,Z1547,Z2395,Z3539⟩,⟨(R u89 (R u65 Z835 65) 89),Z1754,(R (R Z2644 u113 113) u123 123),Z3735⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3908,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u7 Z1976 7),(R Z2857 u120 120)⟩,⟨⟨Z481,Z3991,Z481,Z481⟩,(R (R Z1451 u25 25) u61 61),Z2253,Z3375⟩,⟨⟨(R u70 Z667 70),Z4088,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),(R u48 (R u46 Z2437 46) 48),Z3596⟩,⟨(R Z894 u84 84),Z1786,(R Z2721 u61 61),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z954 20),Z1839,Z2759⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3934,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 (R u89 Z1258 89) 121),(R (R Z2062 u112 112) u120 120),Z3158⟩,⟨⟨Z529,Z4016,Z529,Z529⟩,Z1488,Z2317,Z3427⟩,⟨⟨(R u71 Z726 71),Z4125,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1696,(R (R Z2562 u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3864,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1889,(R Z2801 u120 120)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3955,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u89 Z1303 89),(R u46 Z2135 46),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z580,Z4052,Z580,Z580⟩,(R Z1531 u96 96),Z2382,Z3508⟩,⟨⟨Z792,Z4152,Z792,Z792⟩,Z1733,Z2607,Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3886,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),(R u70 Z1935 70),Z2823⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,(R Z1373 u123 123),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨⟨(R Z631 u69 69),Z4072,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1573,Z2419,Z3568⟩,⟨Z850,Z1763,Z2676,Z3758⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3912,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨Z490,Z3995,Z490,Z490⟩,Z1457,Z2263,Z3382⟩,⟨⟨(R Z682 u110 110),Z4104,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3610⟩,⟨(R u20 Z902 20),Z1797,(R Z2725 u61 61),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),Z1848,(R u56 Z2766 56)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3938,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R u57 Z2072 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4021,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1496 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3436⟩,⟨⟨(R u71 Z732 71),Z4130,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1707,(R (R Z2567 u52 52) u58 58),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,(R Z1900 u69 69),Z2806⟩,⟨⟨Z421,Z3959,Z421,Z421⟩,Z1339,(R (R Z2165 u105 105) u110 110),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,(R u32 Z1536 32),(R u48 Z2386 48),Z3514⟩,⟨⟨(R u1 Z804 1),Z4157,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1743,(R (R Z2616 u52 52) u59 59),Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3898,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u70 Z1947 70),Z2844⟩,⟨⟨Z468,Z3979,Z468,Z468⟩,Z1417,Z2214,Z3337⟩,⟨⟨(R u6 Z641 6),Z4078,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1579,Z2424,Z3574⟩,⟨(R u20 Z858 20),Z1773,(R (R Z2695 u84 84) u120 120),Z3762⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3918,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),(R u71 Z1999 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z504,Z4001,Z504,Z504⟩,(R u89 Z1465 89),(R Z2270 u112 112),Z3388⟩,⟨⟨(R u7 Z695 7),Z4110,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u1 Z1649 1),(R u57 Z2497 57),Z3614⟩,⟨Z909,Z1803,Z2736,Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1013,Z1852,Z2784⟩,⟨⟨(R u1 Z370 1),Z3943,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R u57 Z2080 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z563,Z4026,Z563,Z563⟩,Z1514,(R u48 (R u46 Z2332 46) 48),Z3443⟩,⟨⟨(R u48 Z746 48),Z4135,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1718,Z2586,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1055 u69 69),Z1905,(R u56 Z2810 56)⟩,⟨⟨Z437,Z3965,Z437,Z437⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R Z2169 u110 110) u122 122),Z3317⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,(R u32 Z1540 32),(R u48 Z2390 48),Z3521⟩,⟨⟨(R u65 Z824 65),Z4165,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1748,Z2627,Z3719⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3902,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u7 Z1965 7),Z2849⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,(R (R Z1427 u84 84) u96 96),(R Z2221 u123 123),Z3352⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4083,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1584 u96 96),(R Z2430 u112 112),Z3579⟩,⟨Z878,Z1778,Z2700,Z3775⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3922,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),(R u71 Z2004 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z516,Z4005,Z516,Z516⟩,(R Z1478 u125 125),(R Z2275 u112 112),Z3412⟩,⟨⟨(R u7 Z704 7),Z4114,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1659 1),(R u57 Z2505 57),Z3618⟩,⟨Z924,(R (R Z1825 u44 44) u52 52),(R (R Z2751 u113 113) u125 125),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z945 u84 84),Z1833,(R u56 Z2756 56)⟩,⟨⟨(R u71 Z313 71),Z3929,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u89 Z1252 89) 121),(R u56 (R u48 Z2025 48) 56),(R u128 Z3097 128)⟩,⟨⟨Z526,Z4012,Z526,Z526⟩,(R u32 Z1485 32),(R u46 Z2281 46),Z3422⟩,⟨⟨(R u71 Z720 71),Z4121,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1687 u105 105) u113 113),Z2548,Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3861,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1028 u5 5),Z1880,Z2796⟩,⟨⟨(R Z391 u25 25),Z3950,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u89 Z1298 89),(R u46 Z2122 46),(R u128 Z3246 128)⟩,⟨⟨Z577,Z4048,Z577,Z577⟩,(R Z1528 u96 96),(R u48 (R u46 Z2343 46) 48),Z3486⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4148,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1727,(R Z2593 u122 122),Z3670⟩⟩,⟨⟨⟨Z163,Z3883,Z163,Z163⟩,(R u6 Z1076 6),(R u46 (R u6 Z1923 6) 46),(R u56 Z2815 56)⟩,⟨⟨Z451,Z3970,Z451,Z451⟩,Z1356,(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,Z1549,Z2398,Z3563⟩,⟨Z845,Z1757,(R Z2645 u123 123),Z3742⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3909,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),(R u7 Z1977 7),(R u56 Z2862 56)⟩,⟨⟨Z484,Z3992,Z484,Z484⟩,(R (R Z1453 u25 25) u61 61),Z2257,Z3376⟩,⟨⟨(R u70 Z670 70),Z4089,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 (R u46 Z2439 46) 48),Z3599⟩,⟨(R Z895 u84 84),Z1789,(R Z2722 u61 61),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u20 Z972 20) u24 24) u28 28),Z1841,Z2760⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3935,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 (R u89 Z1260 89) 121),(R (R Z2063 u112 112) u120 120),(R u46 Z3178 46)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4017,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u32 Z1492 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3432⟩,⟨⟨(R u71 Z727 71),Z4126,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1701,(R (R Z2563 u52 52) u58 58),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1890,(R Z2802 u120 120)⟩,⟨⟨(R u65 Z405 65),Z3956,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1312,(R (R Z2141 u44 44) u58 58),(R u128 Z3291 128)⟩,⟨⟨Z583,Z4053,Z583,Z583⟩,(R Z1533 u96 96),(R u48 Z2383 48),Z3509⟩,⟨⟨(R u1 Z795 1),Z4153,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1736,Z2610,Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3895,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1091 70),(R u70 Z1938 70),Z2824⟩,⟨⟨Z460,Z3976,Z460,Z460⟩,Z1404,(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨⟨(R Z632 u69 69),Z4074,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1575,Z2420,Z3569⟩,⟨Z852,Z1768,Z2681,Z3759⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3915,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1148 71),(R u71 Z1993 71),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z493,Z3996,Z493,Z493⟩,(R u89 Z1459 89),Z2264,Z3384⟩,⟨⟨Z686,Z4106,Z686,Z686⟩,Z1640,(R u57 Z2490 57),Z3611⟩,⟨(R u20 Z903 20),Z1798,(R Z2726 u61 61),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),Z1849,(R u56 Z2768 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3940,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1286,(R u57 Z2074 57),Z3211⟩,⟨⟨Z556,Z4022,Z556,Z556⟩,(R u32 Z1497 32),(R (R Z2328 u105 105) u125 125),Z3437⟩,⟨⟨Z735,Z4131,Z735,Z735⟩,Z1710,Z2579,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R Z1901 u69 69),(R u56 Z2807 56)⟩,⟨⟨Z424,Z3960,Z424,Z424⟩,(R (R Z1343 u25 25) u28 28),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R Z601 u5 5),Z4058,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1537 32),(R u48 Z2387 48),Z3515⟩,⟨⟨(R u1 Z811 1),Z4159,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1744,(R (R Z2618 u52 52) u59 59),Z3715⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3899,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R u70 Z1950 70),Z2845⟩,⟨⟨Z469,Z3980,Z469,Z469⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2217 u105 105) u123 123),Z3339⟩,⟨⟨(R u6 Z644 6),Z4079,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1581 u96 96),Z2425,Z3575⟩,⟨(R u20 Z860 20),Z1774,(R (R Z2696 u84 84) u120 120),Z3763⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3919,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),(R u71 Z2000 71),Z3052⟩,⟨⟨Z506,Z4002,Z506,Z506⟩,(R u89 Z1466 89),(R Z2271 u112 112),Z3390⟩,⟨⟨(R u7 Z697 7),Z4111,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u1 Z1650 1),(R u57 Z2499 57),Z3615⟩,⟨Z911,(R (R Z1820 u44 44) u52 52),(R (R Z2747 u113 113) u125 125),Z3803⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z1019,Z1860,Z2785⟩,⟨⟨(R u1 Z373 1),Z3944,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1294 u25 25) u58 58),(R u57 Z2081 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z567,Z4027,Z567,Z567⟩,Z1516,(R u48 (R u46 Z2333 46) 48),Z3445⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4137,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1721,(R (R Z2588 u113 113) u122 122),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1056 u69 69),(R u6 Z1912 6),(R u56 Z2811 56)⟩,⟨⟨Z440,Z3966,Z440,Z440⟩,(R u89 Z1349 89),Z2170,Z3318⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,(R u32 Z1541 32),(R u48 Z2392 48),Z3522⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4166,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1749,Z2630,Z3721⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3903,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1122 7),(R u7 Z1968 7),Z2850⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,Z1428,(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4084,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1585 u96 96),(R Z2431 u112 112),Z3589⟩,⟨Z880,Z1780,Z2701,Z3776⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3925,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),Z2005,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z519,Z4006,Z519,Z519⟩,Z1481,Z2276,Z3413⟩,⟨⟨(R u7 Z706 7),Z4116,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1661,(R u57 Z2506 57),Z3619⟩,⟨Z935,Z1827,(R (R Z2752 u113 113) u125 125),Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
