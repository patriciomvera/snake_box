import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (lf 548883) (lf 11879686315) (lf 120960776315076) (lf 3391797)) (node (lf 1812111379) (lf 846777897163456660) (lf 995415378645057692) (lf 3391859)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 13355929156955920744490) (lf 14362402902)) (node (lf 12013838499) (lf 581641) (lf 139104060407996) (lf 119858981978166))) (node (node (lf 1613957) (lf 7449600047) (lf 122060287959190) (lf 3408193)) (node (lf 99516071190675) (lf 1515577) (lf 69825364418639) (lf 3359103)) (node (lf 120409073868947) (lf 4228309023) (lf 8389500973) (lf 12080783412)) (node (lf 15369347237) (lf 7315497029) (lf 3187075) (lf 117661971955796))) (node (node (lf 1417361) (lf 1466419) (lf 12765561280206010400794) (lf 3473749)) (node (lf 47832447000599) (lf 11584834534455804051498) (lf 23623073824) (lf 12214255621)) (node (lf 4228128799) (lf 1144019320927797406) (lf 7449960495) (lf 2031633)) (node (lf 8486322024707295297670) (lf 7449731143) (lf 3162383) (lf 15436824666))) (node (node (lf 1695889) (lf 1482805) (lf 68725718605909) (lf 3440993)) (node (lf 7895918115861830975622) (lf 1548349) (lf 125909249589412) (lf 16912449541)) (node (lf 1318945) (lf 5704818755) (lf 679987) (lf 138548666662936)) (node (lf 102815948431523) (lf 6107603027) (lf 3522841) (lf 16913465468)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 1761367) (lf 3359031)) (node (lf 10403094675) (lf 11437260579666835947542) (lf 1826911) (lf 3539315)) (node (lf 50031738724379) (lf 139100905971869) (lf 131407411962059) (lf 1867911)) (node (lf 15235080355) (lf 58829979639883) (lf 210015244501054) (lf 16644489270))) (node (node (lf 581639) (lf 16040468655) (lf 119311441764505) (lf 3547567)) (node (lf 117110136283283) (lf 3825639449) (lf 140202699612367) (lf 3473791)) (node (lf 6241361947) (lf 69823216705591) (lf 139104127639757) (lf 12483436602)) (node (lf 1368103) (lf 13758980293) (lf 3260675) (lf 128657088397396))) (node (node (lf 1417373) (lf 3557187603) (lf 122610245001371) (lf 3408215)) (node (lf 84023517438318590189256710) (lf 105016045559979) (lf 15504023779) (lf 14227767301)) (node (lf 6375596055) (lf 3825606689) (lf 131407411994799) (lf 17046683665)) (node (lf 96768164659336) (lf 14027448519) (lf 3293455) (lf 139652607492186))) (node (node (lf 1433759) (lf 11363464596172608782356) (lf 6241820701) (lf 3539297)) (node (lf 18143619768341) (lf 8389107771) (lf 127008828350631) (lf 1187975)) (node (lf 88521290514576) (lf 116561924366468) (lf 16711884985) (lf 116560312827956)) (node (lf 129205167055019) (lf 5839151171) (lf 3277083) (lf 129205167055019)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 1540282755446358038) (lf 3506487)) (node (lf 12013756563) (lf 105015777091735) (lf 6376087583) (lf 3219847)) (node (lf 10404368998033204142098) (lf 1135011022429847708) (lf 1071986469458690218) (lf 2031623)) (node (lf 1351717) (lf 129206509478091) (lf 17114718399) (lf 117660227125306))) (node (node (lf 1630343) (lf 12819226791) (lf 136354006220952) (lf 3162443)) (node (lf 117110136348821) (lf 16711622839) (lf 1144036915530088654) (lf 1089543)) (node (lf 6241624093) (lf 105015911309471) (lf 1135037413930598604) (lf 14362484822)) (node (lf 15503515811) (lf 14832771277) (lf 3514795) (lf 119861129461846))) (node (node (lf 253969) (lf 12148170915) (lf 120960977551514) (lf 3539287)) (node (lf 100615985504407) (lf 103916399583387) (lf 15504007331) (lf 14630469637)) (node (lf 12819112095) (lf 1441185969377509408) (lf 140203773452463) (lf 102264782405656)) (node (lf 1400875) (lf 14966972615) (lf 3211543) (lf 16913301628))) (node (node (lf 139273) (lf 101716973740181) (lf 121510733455565) (lf 3457387)) (node (lf 10330428900450345582600) (lf 4094074925) (lf 127008761233574) (lf 12080701492)) (node (lf 2885984291) (lf 5839052867) (lf 208915598770236) (lf 15436513332)) (node (lf 1417261) (lf 1531274456545771588) (lf 3162407) (lf 1417261)))) (node (node (node (lf 565253) (lf 7449485359) (lf 122610110881943) (lf 3440955)) (node (lf 46732801122323) (lf 855785096552530070) (lf 8523604047) (lf 3441021)) (node (lf 120409073885339) (lf 4228341807) (lf 1941613) (lf 17046683655)) (node (lf 15369281699) (lf 128656686547147) (lf 2081020) (lf 128655343566906))) (node (node (lf 368657) (lf 401455) (lf 52233044189211) (lf 3539279)) (node (lf 7822230220957885309060) (lf 136901614280857) (lf 1144036915261587614) (lf 10200743941)) (node (lf 12684861589) (lf 140200551833775) (lf 1135037413527748780) (lf 1867921)) (node (lf 100617059360931) (lf 8707854109071898132676) (lf 3195149) (lf 16644751446))) (node (node (lf 647199) (lf 12282388627) (lf 6241869901) (lf 3490139)) (node (lf 118208171532435) (lf 855787295844221082) (lf 125909316706469) (lf 1884165)) (node (lf 12819095703) (lf 6644342851) (lf 892977) (lf 15302066200)) (node (lf 58827831861283) (lf 114912791199888) (lf 3408153) (lf 16913318012))) (node (node (lf 1319057) (lf 846777897163571364) (lf 139103053766813) (lf 3408241)) (node (lf 119309428007061) (lf 68723570810925) (lf 59930565173291) (lf 12483354682)) (node (lf 6644097059) (lf 117661570228358) (lf 1711436585126035516) (lf 139650057355316)) (node (lf 4094042157) (lf 121510599237829) (lf 3391789) (lf 4094042157))))) (node (node (node (node (lf 9518817198302440767492) (lf 11611234469) (lf 120960776315028) (lf 3424565)) (node (lf 3422724115) (lf 1499191) (lf 1135028616763703452) (lf 3424627)) (node (lf 7969822190145161576584) (lf 139100906021037) (lf 131407546245323) (lf 14630469639)) (node (lf 15235063971) (lf 180324605132808) (lf 2089087) (lf 15302311990))) (node (node (lf 73735) (lf 11879702699) (lf 118761685827734) (lf 3440961)) (node (lf 117108257235091) (lf 3825655861) (lf 122610245099727) (lf 3383707)) (node (lf 837756402579759250) (lf 8523341879) (lf 139104127639781) (lf 12214255633)) (node (lf 15369412773) (lf 7315628109) (lf 3195139) (lf 119860995244116))) (node (node (lf 1679505) (lf 3691421747) (lf 122610379350219) (lf 3490133)) (node (lf 47832446984211) (lf 11584834534455804051482) (lf 1859683) (lf 12214902838)) (node (lf 6375612447) (lf 4228358177) (lf 8523735119) (lf 2031761)) (node (lf 12416508069) (lf 7449862223) (lf 3211535) (lf 128657491050586))) (node (node (lf 1302663) (lf 33538661834773) (lf 51133398294557) (lf 3473761)) (node (lf 7896026205551489900678) (lf 4094124085) (lf 1062975421309026468) (lf 16912523388)) (node (lf 270367) (lf 46734412128323) (lf 203416228479026) (lf 139648178307096)) (node (lf 129205167038635) (lf 5704933443) (lf 3162395) (lf 17047683198)))) (node (node (node (lf 1335431) (lf 12685025453) (lf 52232641372183) (lf 3408183)) (node (lf 12013707411) (lf 11437233557518980268054) (lf 6376087639) (lf 3252619)) (node (lf 50031738740763) (lf 851282596235411612) (lf 131407411962027) (lf 1884167)) (node (lf 12013887651) (lf 58829979607107) (lf 1720444884026638398) (lf 138550679928886))) (node (node (lf 1122439) (lf 11745452199) (lf 136903762043033) (lf 3375433)) (node (lf 99516339658901) (lf 12416639157) (lf 140202699612319) (lf 3506559)) (node (lf 2214830101) (lf 69823216672799) (lf 139104127639725) (lf 14227767313)) (node (lf 30239724199971) (lf 14832738507) (lf 3416479) (lf 16644735060))) (node (node (lf 1679517) (lf 3959873587) (lf 122060556427466) (lf 3424599)) (node (lf 87421443301523) (lf 105016045559963) (lf 15772459235) (lf 14228168788)) (node (lf 6375858207) (lf 1441185969646010416) (lf 140203773485263) (lf 17046839422)) (node (lf 101166211170440) (lf 13893198023) (lf 3195157) (lf 1884388))) (node (node (lf 1695903) (lf 11363446580124630417428) (lf 8389369933) (lf 3359083)) (node (lf 10330428900450345598996) (lf 33539064504365) (lf 131407143297191) (lf 10200743943)) (node (lf 88521290481808) (lf 125358017388676) (lf 16711876792) (lf 117659824472116)) (node (lf 129205167022243) (lf 5839151123) (lf 3522847) (lf 129205167022243)))) (node (node (node (lf 73733) (lf 15906349229) (lf 1540278906820018198) (lf 3522871)) (node (lf 801725406134829203) (lf 100617327796375) (lf 6376054863) (lf 3375485)) (node (lf 120407194837147) (lf 1135011022027194524) (lf 1071986469458493610) (lf 2031751)) (node (lf 29140078338083) (lf 129207314784459) (lf 17114587327) (lf 119859250413626))) (node (node (lf 1122313) (lf 16040452263) (lf 136354006204568) (lf 3260747)) (node (lf 6641530511650192507012) (lf 136901614297241) (lf 1004422578034032798) (lf 1106053)) (node (lf 10537361557) (lf 140200551866551) (lf 1135037413930598572) (lf 14630469649)) (node (lf 12282355879) (lf 14832738501) (lf 3547567) (lf 15302574166))) (node (node (lf 385041) (lf 12148170899) (lf 122060489179290) (lf 3359067)) (node (lf 118208171548823) (lf 105015911276699) (lf 15772442787) (lf 14630821978)) (node (lf 10671579287) (lf 1441184869865881632) (lf 1076488969238724782) (lf 116558433779736)) (node (lf 58827026571307) (lf 16040714439) (lf 3227927) (lf 17047519358))) (node (node (lf 270353) (lf 103915996995733) (lf 139103053766869) (lf 3506539)) (node (lf 101715094462613) (lf 4094074909) (lf 130857387475110) (lf 12214255623)) (node (lf 6644080675) (lf 5839118407) (lf 208915598639164) (lf 128654940913716)) (node (lf 3020251173) (lf 1531274456545771540) (lf 3211559) (lf 3020251173)))) (node (node (node (lf 1122437) (lf 3154468903) (lf 119311441649815) (lf 3522875)) (node (lf 46732801155093) (lf 828762948696850582) (lf 8523603999) (lf 3473789)) (node (lf 102815008776339) (lf 4228341791) (lf 8389501035) (lf 10200743953)) (node (lf 125905692565667) (lf 128657491869899) (lf 2081016) (lf 16644522042))) (node (node (lf 630801) (lf 401453) (lf 52232909905995) (lf 3375445)) (node (lf 1237015) (lf 16711622809) (lf 23623090268) (lf 10201636888)) (node (lf 14832345237) (lf 140200551833759) (lf 1957999) (lf 1884177)) (node (lf 127005338427555) (lf 1695823) (lf 3244301) (lf 138552827412566))) (node (node (lf 9961593105864873607174) (lf 12550824099) (lf 8389369947) (lf 3318163)) (node (lf 118209782145171) (lf 855787295844155546) (lf 130307497435301) (lf 1884293)) (node (lf 14966579351) (lf 6644359235) (lf 202317522370608) (lf 15436283928)) (node (lf 10994736874783114616866) (lf 14027440272) (lf 3424537) (lf 17047535742))) (node (node (lf 1450129) (lf 846777897163571348) (lf 139103053717709) (lf 3457393)) (node (lf 119307817394313) (lf 68723570810909) (lf 13355938164705535475786) (lf 14227767303)) (node (lf 6644129827) (lf 126457663250566) (lf 16980484317) (lf 102266795671606)) (node (lf 7315267629) (lf 121510599237781) (lf 3440941) (lf 7315267629))))) (node (node (node (node (lf 1204357) (lf 12684992683) (lf 118761551593620) (lf 3506485)) (node (lf 1812127763) (lf 93694038668630720082395158) (lf 1135028616763637916) (lf 3473779)) (node (lf 7969822190145161560200) (lf 139100906021021) (lf 130307900334251) (lf 14630838362)) (node (lf 11476983971) (lf 1663051) (lf 210015244632158) (lf 15436529718))) (node (node (lf 188423) (lf 11879702695) (lf 122060220711062) (lf 3506497)) (node (lf 99516339626131) (lf 31339772813337) (lf 140202699612375) (lf 3408255)) (node (lf 981871590655615122) (lf 8523341871) (lf 130307900350669) (lf 12215001142)) (node (lf 125906229502117) (lf 12249124504285601153092) (lf 3219847) (lf 15302557780))) (node (node (lf 1286277) (lf 3959857203) (lf 122610379350171) (lf 3539285)) (node (lf 47832447049751) (lf 11584825526706189451290) (lf 7181459523) (lf 12482723845)) (node (lf 2080595991) (lf 4228325409) (lf 140203773485287) (lf 16912449553)) (node (lf 828759099600830600) (lf 12322920488879339946054) (lf 3244303) (lf 16644784218))) (node (node (lf 1433735) (lf 29140480991253) (lf 6241820749) (lf 3490145)) (node (lf 7896026205551422750854) (lf 4094124077) (lf 129757741613220) (lf 17046683653)) (node (lf 270365) (lf 5704884293) (lf 1859763) (lf 100067638165556)) (node (lf 102816082649251) (lf 5704933395) (lf 3195163) (lf 139654889193596)))) (node (node (node (lf 1335443) (lf 15906250925) (lf 1540282755446358086) (lf 3424567)) (node (lf 10403111059) (lf 11437260579666835849238) (lf 6376087631) (lf 3449251)) (node (lf 50031738707987) (lf 1135011022429913260) (lf 129207851638955) (lf 1884295)) (node (lf 15235113123) (lf 12175328513094859710530) (lf 1720444884026638398) (lf 139650191573046))) (node (node (lf 1237127) (lf 12819226795) (lf 136903762026649) (lf 3408201)) (node (lf 117108525703317) (lf 136901614297269) (lf 140202699579599) (lf 3539327)) (node (lf 6241394717) (lf 96114251522628260181950494) (lf 139104127590605) (lf 14228267092)) (node (lf 1324083581831888902) (lf 15906480331) (lf 3449251) (lf 138552693194836))) (node (node (lf 1679533) (lf 12282405043) (lf 122060556427418) (lf 3473751)) (node (lf 100615582834835) (lf 103916399648939) (lf 15369789603) (lf 14362001413)) (node (lf 86441664369572614550798358) (lf 1441185969646010400) (lf 140203773485231) (lf 98966247473176)) (node (lf 101166882275464) (lf 14966972619) (lf 3227925) (lf 15705342058))) (node (node (lf 1695919) (lf 11363464594523139899412) (lf 8389369885) (lf 3391851)) (node (lf 10330428896601853558792) (lf 68723570860085) (lf 130857387704518) (lf 10201653272)) (node (lf 88521156264080) (lf 125358554259588) (lf 2072701) (lf 119858847760436)) (node (lf 837765199746654370) (lf 1744981) (lf 3178789) (lf 837765199746654370)))) (node (node (node (lf 172037) (lf 1433647) (lf 1540282755446259734) (lf 3359035)) (node (lf 1220629) (lf 105015642742935) (lf 8523604055) (lf 3391869)) (node (lf 102814874558611) (lf 1564735) (lf 1062978719843958954) (lf 16912449543)) (node (lf 1315075282931302404) (lf 129207314800843) (lf 140203706269886) (lf 15302344762))) (node (node (lf 684626317392527492) (lf 16040583343) (lf 1794139) (lf 3375437)) (node (lf 7822122132367603810436) (lf 12416622745) (lf 1144036915530088606) (lf 1089553)) (node (lf 12684861595) (lf 140200551866543) (lf 1067481769849749676) (lf 14630920282)) (node (lf 15503581351) (lf 15906480325) (lf 3383707) (lf 15436791894))) (node (node (lf 647185) (lf 12550856883) (lf 1810525) (lf 3391835)) (node (lf 118209782161559) (lf 105015911211163) (lf 1053968771944571042) (lf 1867781)) (node (lf 12819095707) (lf 4765294659) (lf 1144045712696787118) (lf 117657945423896)) (node (lf 58827831877675) (lf 16040845519) (lf 3277079) (lf 15705358442))) (node (node (lf 401425) (lf 103916265447573) (lf 121510733455517) (lf 3539307)) (node (lf 119307280507017) (lf 8389107765) (lf 1071983720075411622) (lf 12214919222)) (node (lf 2886000675) (lf 47834057990211) (lf 1711436585126035516) (lf 16644472884)) (node (lf 7315234859) (lf 1531270608053633044) (lf 3309863) (lf 7315234859)))) (node (node (node (lf 1220741) (lf 7449468971) (lf 122609976533143) (lf 3309887)) (node (lf 46732801187861) (lf 855785096552431766) (lf 52232909938767) (lf 3506557)) (node (lf 120407194820755) (lf 8523341883) (lf 7315742797) (lf 10201735192)) (node (lf 125906229436579) (lf 1679437) (lf 2064632) (lf 138550948364346))) (node (node (lf 9887797121271134814212) (lf 11879702701) (lf 12765570287955625001034) (lf 3391829)) (node (lf 30238247673875) (lf 1116994424628740248) (lf 193520355475488) (lf 12080021509)) (node (lf 14832607389) (lf 860289795624386718) (lf 8523735147) (lf 1884305)) (node (lf 127005875298467) (lf 6375989323) (lf 3260685) (lf 139652339056726))) (node (node (lf 1302673) (lf 12550824083) (lf 6241869853) (lf 3375457)) (node (lf 118209782210711) (lf 846779546229620890) (lf 129757741859012) (lf 2031621)) (node (lf 14966841503) (lf 6644392003) (lf 811091) (lf 128653061865496)) (node (lf 102816082665643) (lf 14027423888) (lf 3473689) (lf 16644915306))) (node (node (lf 1712273) (lf 828761849185206420) (lf 139103053717661) (lf 3482023)) (node (lf 6789122479188201341064) (lf 103916399665325) (lf 13355938164705535475754) (lf 14228185172)) (node (lf 11208532131) (lf 126458200121478) (lf 16980484285) (lf 116560447045686)) (node (lf 7315365933) (lf 119311307415701) (lf 3522861) (lf 7315365933))))) (node (node (node (node (lf 1335429) (lf 15906218155) (lf 120960574849172) (lf 3522869)) (node (lf 10134659219) (lf 11437260579666835947558) (lf 1135028616360984732) (lf 3506547)) (node (lf 1269787) (lf 139100905971885) (lf 130307900137643) (lf 1867783)) (node (lf 12013854883) (lf 58829979623499) (lf 210015244632126) (lf 128655075131446))) (node (node (lf 319495) (lf 12819243183) (lf 136903762043093) (lf 3522881)) (node (lf 117108525670547) (lf 3825655833) (lf 122610245099679) (lf 3441023)) (node (lf 1946378261) (lf 8523341855) (lf 130307900350637) (lf 12482723857)) (node (lf 8412526040113556504708) (lf 14027432139) (lf 3227907) (lf 15436775508))) (node (node (lf 1417349) (lf 3557187619) (lf 121510733373595) (lf 3359063)) (node (lf 84022336846697872777953286) (lf 11584834533905444192282) (lf 7181459491) (lf 12483338298)) (node (lf 6375596059) (lf 4094042145) (lf 131407411994831) (lf 16912621692)) (node (lf 101166882275492) (lf 14027448523) (lf 3260687) (lf 138553095848026))) (node (node (lf 1695879) (lf 11363464596172608782372) (lf 8389369941) (lf 3514795)) (node (lf 1253401) (lf 4094124061) (lf 131407143526599) (lf 17046741118)) (node (lf 270361) (lf 125908377247941) (lf 1851570) (lf 102266661453876)) (node (lf 129204361715875) (lf 6107619411) (lf 3244315) (lf 129204361715875)))) (node (node (node (lf 89070240841860) (lf 12684992677) (lf 12617996332616565440534) (lf 3473719)) (node (lf 12013723795) (lf 11437260579116744491030) (lf 8523604059) (lf 3187075)) (node (lf 10404224882845128286226) (lf 1135011022429913244) (lf 1071986469458690250) (lf 15704342535)) (node (lf 8338730055520019054755) (lf 120410416455883) (lf 17114718431) (lf 116560715481146))) (node (node (lf 1368199) (lf 16040452267) (lf 119311374647448) (lf 3457353)) (node (lf 117110136316053) (lf 12416639129) (lf 140202699579551) (lf 1105925)) (node (lf 4093878293) (lf 105015911309487) (lf 139104127590573) (lf 14362001425)) (node (lf 12282290339) (lf 14027432133) (lf 3482023) (lf 139652204838996))) (node (node (lf 918828892453732484) (lf 12550840499) (lf 999920078253801626) (lf 3490135)) (node (lf 118207768879251) (lf 103916399648923) (lf 15772475619) (lf 14362386518)) (node (lf 10805829787) (lf 1441185969645944864) (lf 140203773452495) (lf 100065759117336)) (node (lf 101166882259080) (lf 16040714443) (lf 3162391) (lf 2031844))) (node (node (lf 927837191354318982) (lf 11363464596172608667668) (lf 68725718556749) (lf 3441003)) (node (lf 10330428900450345598984) (lf 68723570860077) (lf 130857387704486) (lf 12080021511)) (node (lf 2617548835) (lf 1630279) (lf 208915598770268) (lf 15302295604)) (node (lf 1053937981860438178) (lf 51132995624981) (lf 3309861) (lf 1053937981860438178)))) (node (node (node (lf 303109) (lf 3288719399) (lf 122610110881991) (lf 3391803)) (node (lf 29138736029715) (lf 855785096552530086) (lf 6376054815) (lf 3416479)) (node (lf 120407060603027) (lf 4228341815) (lf 1071985919098699946) (lf 16912539772)) (node (lf 12148056227) (lf 119860593524939) (lf 17114833145) (lf 15436562490))) (node (node (lf 237585) (lf 1450033) (lf 52233044189259) (lf 3440973)) (node (lf 7822230220957683957892) (lf 16711622837) (lf 1144036915530023070) (lf 1187973)) (node (lf 14832345243) (lf 140200551866527) (lf 1135037413930401964) (lf 1867793)) (node (lf 15503646887) (lf 15906611405) (lf 3178765) (lf 128657222615126))) (node (node (lf 385055) (lf 12282388643) (lf 6241869909) (lf 3440987)) (node (lf 100615985488019) (lf 855787295844221098) (lf 130307497681093) (lf 1867909)) (node (lf 14966579355) (lf 5033730115) (lf 1144045712428351662) (lf 119856968712216)) (node (lf 58827831894059) (lf 8781650092566125297862) (lf 3375385) (lf 2031846))) (node (node (lf 1187977) (lf 103915996881045) (lf 139103053766861) (lf 3285391)) (node (lf 119307280490633) (lf 8389107757) (lf 1925227) (lf 12482723847)) (node (lf 3422871587) (lf 127008023109831) (lf 1711436585126035516) (lf 138550545711156)) (node (lf 3288703013) (lf 1531274456545656852) (lf 3309867) (lf 3288703013)))) (node (node (node (lf 1351813) (lf 4228243495) (lf 122060287959238) (lf 3375425)) (node (lf 83418980732527781374738436) (lf 855784546461073558) (lf 69825364451415) (lf 3539325)) (node (lf 120409073901723) (lf 4228309039) (lf 7315742765) (lf 12080021521)) (node (lf 12148121765) (lf 5167996997) (lf 3162371) (lf 139650460008506))) (node (node (lf 1286289) (lf 97318457409680) (lf 12765570287955625000986) (lf 3424597)) (node (lf 30238650343447) (lf 1531963) (lf 23623090208) (lf 12080685108)) (node (lf 8117414157133615939732) (lf 1144019321196232862) (lf 7449960527) (lf 15704662122)) (node (lf 127005875364007) (lf 6375989319) (lf 3293453) (lf 15302606938))) (node (node (lf 1433745) (lf 6863008549520194945170) (lf 51133398294605) (lf 3408225)) (node (lf 6715326495144419672198) (lf 855786745484361882) (lf 129757741858980) (lf 2031749)) (node (lf 8191210140627843104918) (lf 1613893) (lf 811059) (lf 16644243480)) (node (lf 129204361732267) (lf 5839167571) (lf 3490073) (lf 139653681234026))) (node (node (lf 1543675923) (lf 846776247694688404) (lf 1135028616763703500) (lf 3359091)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 13355938164705535279146) (lf 14362001415)) (node (lf 11476967587) (lf 581701) (lf 16980353213) (lf 117659958689846)) (node (lf 90673421238059478307651620) (lf 121510330671253) (lf 3375413) (lf 90673421238059478307651620))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c0208523099614542b38255122b095c0f649138e96122425d865d0b6a1a8445749118b0a243e35085b50cba12ea486c1670979242e04d826a92130c8c4578287120f1a9c306c68d0c192416267850e920700fc35b80d501b602d2480c043007e121a47fc2e3058523f632786670c21135600684d4904f1ba435b882691f71d0c030805d008600fc25c8597090d23e604a809b04f61c8247bc4dd0e7123d6060841091e70f7c1f848f180f601dc477c2b1116123b629e858491d70ac414d48e987be0fca473c5970e8523960de84f491c70e642294857863a215a470c31d11bf059c1a6462789aa159a2d9c5b30c4d237632e84be91b714f446b48d98e96235e24a858491ab0f7c23383f3112a15da469c24b05112346156824d04f1233e0b380ea919b0304465c317051123261288253001d182630486a30bad231e29d84ec8b471a442d148c582ce0d4a461c8a10b2916e62dc805a83ef07dc1a548c186de104a45fc0c1082522f6121828891770adc0e748b982ce12fa45bc2e3069922d60b380ee8b6f16dc01e463187be168604d83f28b3f16842cf410d85ea15ca084c1d503b210fc21e8109021a0e2c1c388068b170c742c5430f8d1e18c2186c30f00920c32459c08f01bd22c60db81cc91370ecc1b448938992138243cc7bd084e1eba407c453089610940468479024519ae23c880e887715dc34985b50cd619fc27d843b0ac521a60d7829a8c5f19f431748118a321372370c1b70535190e0d482868c7b0ca4444462d84320d42205c48909790fd619185868033006436e83f5081516c6300856e87eb0a842d786b90b621b342b5842d07ea1b2431e85ab0cbe18b437085970dca204424a8345097d18b617a88788c03211c34945b18b5e225c35c440b8dba006415086bd0b5e1ae42b5842b08161b321fac42d112509be28c855a80331b741fa862d0d7a16bc35c8017002a180421686c910d2006444d86430b561b842d8865f0b2e1814372826f102212541a184be8c0315ac2d782bb0d7116b624a88ae87eb1b742d786b90d9a10ac2d6856a8033006400b80150c0218f41fa489b85ea119c00b8015113516b62d786b9085618b435e80bb002e005415986c1048609ac2ff86030b6a16b435086990842122445786e50b2e129437086d105ea210a457c3230b1122b644488ab907a1032454c68d0c95191e351864690f718fc43d84ba8c5b22a4205c5af0d720ae400c801311561b942cb86e10ad610b4364886908ce18f42d5862d0cbe0e0c20584ba915716bc35c82b9017622ac2b58811885a1b244348811111122ae18a832310ce1b02454c6cd0b5e1ae4453c2b9112f10ac2b5485f8996159a2d7c5af0db91abe00c801510bd16be2d780c10d8202ec44b86ae91070bb416146af8b5e030405d86c10d5e15a40b38013002a03c42ed85ad0c46175c2da86a1114e219c14c86bd04aa220c17186c4914f0c541a688890dca165c19986e105d21b12357c1670026005407885d70b6a1a8436086af0d7a220c17a82e30dc21b142cb82550dca12542c488a3862a228a357c2ad0ad516be05d85af054e1b0435786d8914b18f434b865e87eb09ac2b083f491470ac414c45dd89d2159a2d7c6cd0176006400a801302ce03c42ed85dd0b5a16bc330862f097e0e0c244836f0849228624484be913f048416f489d84620cfa44dc26f113315cc3f7c7ef0c05225e15486bd107606dc36c487988ce21e443448958fde18fa449c8690d9122462b6888f8b061662446c1b709dd222e12a833305b1222624a858890a306dc4284887897a1614442c8470cb9220e00b8015002603c4137888190ea176243fc23100dd21f631f84c110f716b433048798c8615cc2d8869c9023204435048778c4221d634b86008bbf199c2ef48738c121a8c30f45e38d1e178a1e1c5890786161a438c24f05b1179634885e4878310341e085848a87150c2c2486f8b6a1a842c4486d86020b62434c019002a21a2435c367009d21a61ef83f490cf0934156829890cb0ba42b9486389460e5422948618a5e013a42fc46707ed217634b869490b7116c2d586950ae52166213856a8d5f0ac40db86af0535215e247858890ab12242104853894e1092303c5b30c0d214612682ab0535213e2d88642909b190c333860490971a5c31e4849856e15aa423c6a30d41211625284249087116c2b946af8d5e0044420c25904ae003a30ac5b50c2920fe00b801504d520f6325868d0d4d20ee12682ad053520e612282ed04cd20de2138420906b090c35086a70b6a16b42ff861f0c1a09a41a680e9051120ce27084df076a0da2414c3d3105120c62a883d300dd20be0f58516905b06c4278482b8d4619aa414c23500dd209e268800e904b0eb42284823859e1132410c4cd0acd207e04a83f2903b0cdc257859490370b6440cc15d0899205e090844c902b03041444813899e159a408c5b50c75203e23b804e901b0c14400480b84b6097400745c38a22145c10983ad009d16e62e185a5807a16942dc459f8b3e000a404c4d3001d201e001803d0b3e1a3c2db48058d461822401c36f081920062958529009d1ffe1ca87fd8952112a3fdc5650fd51fe619485868fef0bd42b847f58006016c2d186910b851fce2e1805a8fe315bc3f7c5ad0d311fb606a84228fd706dc27847e9832e09f23f3c1a309c1) (ReplayFast.packedGroup 6 0x23f420a45a38b46000a4c7c45b1275263604a8268931705fc0d34989830e061416b498788b615ba4c2c0c10ea5260e41e88f492ab09744aa4981894a16522e1c3e70f4514ce16f82d7026a170a298c531009a14ca4bfc1b7052d25f61258329058525ee0de829e92ef012c024853492db05640ae883692cf11f423d804e92cb124c25f495780960134185495182ba0cfa4a6c27d04f204e405a494b85d21e62419c833124f0084270491f84960c5c14346818d02158a48ec19909bd21fe017887e92070074010840491f30914121877a91ef109c20148d98e2601ba464c1590849170634785c08b8f00740108406818f016c06385c70cee1752413c3150b29202e12282668d430ccc14f469584862052148c73d05221ce2332c6b70dd22322148c291099e192c081805f00821adc37484550cca1d1c23985230e5a13741ef835f07e218ec35186a10d2a14ec2a288d88d2b133c4a646658522133c08185ab00be017402086b70dd211542b685670cca1d2c2a28595123a210419e4665892a12ec32f86650d2e199c34a86ab0ade161428c853b1299202644a83f08c7f1a3431f47f187e21fc431f4613892a12ea284c2550acd0a4639f82910a121d1c28d84550ad6247439482e90aea1a5434b862112a20c5c47887248a13040c22a85970e9614f424a8910852314240218041052214dc01f848707f223da148c1030c9611cc39683df0e7e017c03085970e96155424a853d129613b2081c6e900ba16ac39887430c26159c1488425020610ac42088b28c2716ac32587310522109439e80610086209c267896a85231ba4030829106f6142626487388523192c2d586b70dd2159c14884531016258a148c64b0a1211cc02f80410d6e1ba4030804307320da4148857b12990a4603080430732140c47b41038e8614242cb87310b561d0c32584210c26036c28488410ace11cc39681030e3a240c3a580bb0afe059c4048315052209ec47c87210552259c07586a70bb71a342ed480980ba00fc35b86e900c2010c2b2896512ee0b5c09146138e9616ac32587310e861424210847300be01743928341064615fc2bd856b0e961c9405d82a110120a2430986290d5a259c35b804306d223da404c7250486092c39087290572255a284c5090e861cc401f8043084e121a284c96d0e4a1d1c39885ab08aa108405d85090e4220242da8729062e25d2480c32312e92026325896d0b561cc4210890100ba00fc35b86e900c2010c49380cf0ace25dc404891f024525de4bb8566924f108402e86b70dd2018402180df010e1014210856712d6132c1b545098c9624043a185ab0e6210844b6805f00ba1ba40308043124e1c7406f88b3011a25ec3a5856712d6114c2848595123a0cf24bdc421011a1c94030804312fa0c54194897b0e5125f6210808d01761d1c392858300be017403080430682059c153897b0e520ba4125834d10e60a224bdc92f05be159c4bcc50d08a525d6121810d054625d24b6c7310e8616ac01f86b70086121c21388370206036c4bc80b3080a25b41b549798c9616ac02e803f0d6e1ba40308043049a24742b3812312ef2024471496580be010435b86e912c925d634c860d051125ce054827a92e318a4309496f899613724a6c5670a22062c4a6496d8d6e1ba40078841104125ae04688e292cf259c2c349698a1a0b7a4b3c53d0e7a133c39f4965831a20240f7496380ba00fc4b0c0910245257e2b388418d6e1ba4420495d8992256e126856692b31adc37488c90acd255e02e86e901be22cc4aac08d05b1254e0b384c092a30a841a6816705761c72325c64b0e71253e0d884ee8c9700fc021864b0909252e2c2836f1155192e3258742928719f433d464b9286192c2b5857b0e7a132427789478386137a4a1c05f00821adc37480610086251c3a1857b1296137c4a183970ace14544a6c80b03d9252e02f80611293165c2aa494780be018426584c90aa52516129856692870184021817f072e14524a0c4c90fcd24fe18e8586922b030415388f5064623f414445c58b8a016a325c735007e010c24084850c9610b43a1464b88aa1c743a184270e62165c3a5848b07ce017c02086b70dd212ec330865f0cca1a3434b86670c96195435588f5087a16144768725070a14ec39f873d099e159c28b880b122924f63338664923b010c01f891d090924ee28d856e923b1ba435b891d123e132c39c491f8b560184021891f125f0484471491f904e1cf248ec80b0acd16d637486b7101516ae2da891f123a122422a806100ba164c25984450e8e24ec25d865f0b561a54497492780f201dc15c842d124d24ee3a3872105ea15cc49cc6950b5624de32f84ba91332264133493582ce23d449684bc92670bb42b94931849e159a497c8650e5221c41708572925b191c32e45b5923a16d4030805d08e612ca079c05d0dd203cc04380de92571a7c30382669253155c2874927815e0412492c6010ae5247648e891f923e1662491c4bd0ae6248642e865e820701e403b80d50566040a48fc5b500c2017423984b6923b00fc02184a511ce1212417c4d3105d246e121826691f713542b345b5808600fc47d85b5094a1202489c50b05bd16d6021803f0902110c3a589010912115448985b50e49246629d8584922f0ac42b545b5897619742da86a1122e23b439f49178e72)) (q (ReplayFast.packedGroup 6 0x12b42a78594877f054c06f414b877e052c3f94a818512087c1454a7f87d20dc42094a7d836e0ac40e54a7b812e0924134486b8806101409e886a916715944594a79801600b253bc42314eb0f441bd4a7387c210fa538c0870165186e30d869e94df213c2fe4a6d84720d2a535c8ed0fa92186296886094d300a4012841294cf15b42cc41b984ae06e2290c5210ae12996490856e94c70ea41b54a61889a297e516840694bb0d7c4494a5b8b6619a252cc4c50b4d295e03f80c894ab10a42014a5388e6100a0edc17b03b529463018268949f1fbc4994a4d8fde09a2525c45b149324e44994a4788b624ca503c2a9140d29161b78a4387be1032520c0d70531200e2fd84c3100613c251fc489089928be517844a947b09642b34a3b863a28e617189ae946f095c51ac4d30acd28ce12b8820946328b42284a2f82ae11420dcc1b9052d28b60998089016528ae30b86209453148c2c04a2787461692512c52309c5281e1228a0693b3074428842ef85de15c40fa82c091bf092c4ec472185d2237a33fc7210012002c33f499388ce264a511c45b091e24cc510c6010b11287e0a28085022128760a584930fe516be005868089f3025447b41db89f2076a009c015002616bc0764a1b8aca13ba1f5c3eb010a10421f2c3e501320fca1e0c4a10781285e2e08a170fe5286629e8772942f16dc1f185a2942b12544fa4a1386be1382508c4cb09bd283e2648832941b17043f985c50b4e16dc4f583e2941706140f64a098c161a94144858901762152503c2e313f128161ef87bc94070c5c3c64a01820e11321f1c3e306c60fc24ffc4cf0a2127f629e87cc93f70f8c26285fa93f3026c4d789f790ee09a24fac3df082127ce1718163069927c6004802e93df0f3446049ed8c361ab24f5c46908ca16924f4c4650975279e39d870b0b71279606a842088b3116425d49e381aa0a622eac0030ba9278641e858493bf115c1f949dd911226bc4edc5b30d592766194828893af0f4c1bc49d5899213b24e9c4c909b9274603984be939f1ecc24587be8e6b1cd4004800b0ca92736122864e9397169c2f349c98df2271e32786a4938b1db4245876a938718fc32b49c18bca1fca4dec9bd137f123c24a87b0937b1ef424587c89377092c14349b988b61f12299c1eb0a6526de18b82c2936b030420a49b388b61f224cfc22f0466063a493c1bb09e922ce28b868d03d91c5e018802d08451c4e22d87c28e031c04386c31d0b111c2637c88ed0f0d1c160ab81228e0322bc3bd46fd803e249a37cc3290b111bd603484b88de3134c25ac2510acd12c625a806b09611bb6033806309711ba60ad80e08dc7056c07246db84a2060e2b3818304f11b4e28d87cc8d8f1d5c06087808d6f062c1cb85168d1f101409d84008b5716ac238868e8d67036c14c46a38fde15c234bc031005e13d2348c50f0d1a14e2347c44308ea013c346c50f040e145a345c8730695003e367800e8d0f1b2c34346858d861a12341c6e30d051a0636f86808cff1afc33f46778d7619da333c6db0ccd196e36b865a8cb31b1c32c46558da61952037c6b700dd194e35b86528057006c0154689803e22ca100c223040100d600d803480df1acc037400b801601ba004c00900dd003e380800e8d0f1bf400746858dea003a341c717001d1a06389800e8cff1bc400746778dda003a333c70d001d196e384800e8cb31be400746558e0a003a329c6e9001d0196032800e80c7018c00740318062003a017c02f001d00ae015800e80cf019c007402d805a003a02dc65b00b516a633b85a8800719dc00146338cee18ca2d3c68b0b4d174e34585d28b9b1a2c2e645cb8d22172a2f8c68f0be1173e34785ce8bf71a342fd464f8d2e1a022dec6970b7918e634b86548c2f1a5c30b45f98d4617e2314c6a30ca507fe31481fe829b18a40a6461b8c52186a2f0c6290bc118de33386588c6b199c32745638d12158a2fec6870ac517ee34185628bf319fc2b145eb8d0a158a1e2c63907890e9631a83a48b9318dc1d241ff8bfa07fa2dec5f903fd16ee2fd81fe829b17ac0a6405b8b92016a01ec5bb007916a62de803c800716a400145a78b4e000a41ac2a5106923ee04888fa9317132c4cf497b84ae25ea436c24f10d920c6018883081930094064409f802a027a0cac017032906b601381ac905b134441648b38406262a100c07b0401226e010889a87b700b4459407d80fa0f6a1bcc03106f10df6018837c86f700c41bd436d80420db21eec07d07b90f6603e83d88167007405940b5803a02d205bc01d016d05ae03c816a82db01e40b64035805600d2414c0311051037e01680de81c300b407040e3805a038a072c02d01c90da601083688173007405c423f80f608fa0b4c07902d1070601781c086d700841b541a7803e069a460c3a907310a3614682890352158446084f28403080411f49b184aa25fa4d7c16705520d324d6c13d090e26ae026831293530ddc27a49a7850e241c2c349a5872a133c2a3850e93470e541eb467d910a12fa338c67d0ce1268642388ec8a0f141c22846038d1a180a336c6970cd9267e292850f075213724cec15705b1266e0f182d68b83170402d4999840e07ba17dc46d05f615ca2dfc03d0cb616fa4cbc49f07ce10324cac51b0ae1264e22d87a28cf719ec33e86629323090c06082a50516) (q (ReplayFast.packedGroup 6 0x259e0028a7890c30014430494d800a2a52435c00510d5240e00289f08a6700142994065800a0192376c0050dd916ae00285aa80c70014031402d800a00b2033c00500cd00be002802e8e2f001438b4031800a00c234bc0050d2d20360028966900300144a6466b800a19aa027c005009d1b9e00288008dc7001440646df827a04dc16d46d7800a00bc018856509e2199a367c3b506d51b2e24f85848d870eb41cc46bf87520e5a102c20515911aee105823e8d6b04d409146b1840607b2343c2b704f515e617a85788d0703040754659949e20e232ac4cf0a922b0a31ac15301c118b624f88ec829b042c18d814c8b8f026c1f089de8b5b037414f44139152285210fc3e7043d0a3611b834a843f127c2084217893e16220bbc3e7091610420b4c46711e505861ef8412829f112c1ea850e8283152c2548594825705040a18588820313ac21240e5844e08fa002c6df000a0ac455e404790ba1882008c21f002101160bb816f04cd004610b834a800f132c5124005800e00140088680803f03044fa401d8c1a22a4146401180221afc36b801d003e0adc13e402188c215ca00dc3e108c20fca008c6c3008e1b9c1918011003616b435685b30d05006e08086cf008e1b9c32c86c28023040436780470dce1254361832300421aec12182a30d6a1ac400e801b00221a1c36f842d0d960f7c022860b0c22183442588750c6a24f431186a7025627d432a89e903ee163405d80c50b4a03f43f981610c590116361824300421aec34380470dce039419182a3008a007400d8289017603f40b08169029e16b435685b30b8d16b636181010d9e011c2d686e68d0f001c0028a7a8cb3183407fc6a70b590396072815100421aec00d801d02b203fa1b0c8470b59039608080210d76011400e801b000a05a407280ff81fe03f42b48686808f040401086bb04c2007400d8007000a0d8432c8687008e1b8c19b89028dc70984002800706c21964343804700421aec00e801b15422a640348005000e0d8432c81010dc6054c55c859495330984002800706c2196434380470202008435d801d0036240e0728aa0808f1b5c023804502d205440a78a988d071b0c01086bb04860a8c022801d00360a2405d868301fd07de17881f704cd201e0da84f28d0f001c00286808d0705840b48151029e171a1b0c0210d76001c00283610d0e1a0c21686808d070014003836112061a1a1b0c007000a1b7c1b0860b10ba1a0a1b0c1010d9e1b7c361831704860a8c003800513760a240618aad07be0b8c35a86b10022119c49986990d261a7c31f86030bf618542d9812b11e6202c0bc82c106ca0d840f988068d07165c55b868295731b5c0238007000a0b7c0f785450ccd171e36182a30dae001c002834d0c620b842e34aab88ce043254cc2d90b2e0c4a53fc1e905bd040601086bb000e0014080842b0d01040601086bb000e00140808a7b8d02008455c4a17846a0d0248ac1e9066a0b7a45bc2f5069521560f782dc900b090c1518321018a0a2232ac4a106e61032318c2a3062e22da2e3c2d90cb10086003800500421a02037c48b11e9008636182430546001c00280210d06052c037868682970bd404d846715a101be361806f06420c7c002800700421a0c17a816705462a64367814b0cc2171c260414b8182090c35a86b10022180c30688a914f6099c1458a7f02de168c50e87f306e626d2037c005000e008434182f502ce1b0c12182a313f20d3434386231532183440a86ce80432afc36182a3000a001c010800f15321b2c0a5824313f20bcc17885970dce026c0b38631017602fc05e806f0caa215425e46558d86090c15186b50d620044330865d0cd218fc301860d108e16cc135828707860d440b78239142d01be35a86b1000e0044002845713d61954211842107a21224253806f042a1fcc25f88850785052e0a586c28c6300140038021001e2a64365809b02ce1b0c12182a301d6175c402828902970c8c55540218d86090c003800502961a1c010865507ce122c48a8aaa82971b0c060816704860a8c35a801101360f7c07585d90bae212c43a88050c8e18c41348289150227d4209846508d20bc40a54ad184d2180c34c810c865703b4304828a82930cac14481490b111486040810e85f30be42904021804200745604acf891e162421f8315020e0b62566c0c508212b2e1bd842493e7122425d4131863627ca095c131069a04b409588e8826304c409788e895930b340f64ac785d215c2562c48b09752b0e0f485108b8f001c002845508ce171c3434ac188e6101a082c323050d0406022801d0036041408080d302d12afe2b48abd808e006c00f86fd8396073c112823e8daf159437e86d695770f6c035837a95730aec35d4ab788ce24ca55ac42b15670aec2b546a38d4609a2558c1670c622abe45284bc955b165c3414aab8b2e1b9a554c69d127a254a553c167154b0bd426089210af12a8e2fc8692954303f42b480fe953f243c2d64a9d879a114254dc15506792a662138902952f296c1a64701892a1c0254ac5270a4a013a549c0af04f50c261838309009d2a4624989b4951f0b6410282de933321c416e822d13312a360d184de95170a2454083210b812a26156883b052e021c19880e0950f0ccc16b414b8052052a542c427083d052e2d2814a909b09a442683f29507) (ReplayFast.packedGroup 6 0xfc54e4ab9807e2ae255bc03f156d001601f800490c300fc430494d807e2532435c03f10d514ce01f8532801700fc0054009807e0022406c03f101919ae01f866a906300fc4184035807e00d2414c03f1051013e01f804e8dcf00fc37346e3807e1b8a56fc03f00ba0024005803109e5087611c821d0ab52b0e01f847508e2013a55ec2af13c516be01f85ae91b300fc25484ab11b12ab61da83b7080d2a8601f81a315592a26191828885ff00fc17f4a87827a0c42109c21304220a0251fc03f0dce1442392c03f053613c439284ee94170f3c4f3c453108a112c4cfc1370e7d037e04380de933b05744ce4967864616320f6c5150a1e08bc0f645cb8b9617424b1c22d03d9257e1e5839692b3036c14f49278332267a48dc5510b291cfe0a9873e91e30574478449b89361fca481c2e90ecd23c60aa844c91cf046416e48ad87be22b22f8c2e9004114862f885ec85ef0bdc11d834a828f110421e81470a410ca606c8062851f0ca4125828e8197032c03148cf8362072a465c70d0ecd21fe3b3824b0ec921061d583988fdf0a8c465474b82b20cf23a3c453089604dc09147438092121a39fc08d02450f663b2874d0ece0f1e15383170e410ec601f800912cd0e9e1d38453089604dc1d88486874f0f1c1d383d88e7b059c55785a08e7306cc14b473581360aa4467473182720c4a396ca070ec11ca611381cc8e4b0564414471d84660172367c14b0e9d017601f805c8d6f00fc257800b00120864017802d053d1ace4c9856e8d630a9c5734695854a1a52241c2590d6511fe23f804b090519fe12a8a888ccb159435b46538db2279a0a5c2a90295192e26889268c6b134c55e41f584aa2a1a0edc1f503b516d61158a0a89af0f2c1bd43bf89ae1b3a102c18b0409040e0bf86b081fb02341df40f3807e002c004866680f7023431a4079807e0024005869680ef06dc3eb405f807e21fa02ec00b1205010e17a80418546246a01fc7390086017456f8041007e017c325858109be159c4ac818106160974329406184b6159a02fc59900ba018439f873d15be017c02085450a2216d4409406180f2239c3a3405d80ba1d0a021c10300860da202ec04302060da4020804301fa14dc2cb874b0e72040c26d8adf00f601dc02f805d00c2159c4ac8241108219fc39280f305462b8c48440798a3601e22dac18b0ca609740f641038e861cf43f7873102062a4c396804100862b7c39c84dd01fa14dc270819100be0174030895f0cfe23c433285b50e4a194c2cb874b0aaa13bc0e1856b0e7e14f4121805f00ba0184021842b082e1c7404d82a504d617fc42388ed0ff2123c394892f0e69257e4a0873892930ae42b547ef88121cf456f87390e86010402184dd01fa14dc03083790b6b1ce402f80611292275207ec7390a32148c07e457784aa0ccc14b4293801a02ca07ec74700f32bb403c8742816f0bb43514079848216d4396846700be017403080b701160974047825304b21ca433f872505da15dc34c860300f21c7404d82a504d101e603c8077154102de2da803f12c602dc030805f00ba258c33f82410b6a1cb417a87f70d32180c07e82a10576052c38e40fd848201ec03c8077039e07340c8826d04ce026c151871d0e4a0a4c07e45b58e8616d4148871d00c2017c02e89630cfe2b7c03d80770ace257c39282a5147e194c0e0825d03921ca40c888390fde1fda51fc73900f601dc0cc81870391288e1918835115d258e39c807b00ee22ea15ac2b504f924ae05784308b6b16d439c856d15be017c02e804100c2010c4b181b70e4a288c1bc84ed0a8a14dc54684df0cfe064412182a31255288e332865315be1024081874315e623da4b1c6650ca62b7c03084ef09e20de420481030e86163c58546658e7201ec03b8199158516d63a5805f00ba018457686650cfe21044b18725144616d43944a2380be0174030857106521a4c51188470e6a22242c48103147d22ee0d188ba8ae30bb42b84b0b91ee021c41b4291885a2aca079c2910912125439888f7084e15ac079883696130c8c1434b07817605da582c3010b012c0e0d7829691a70c5c4694b0184860a2a57fc09505c209ea57ec5ff04cd126624c84be92570bd449587f695f7073c0e6817d034d2be624788ae95ef24f425f40ff915203fa57ac495064623760b3886f11b92bce045856692bf2b7c4af4af185ea2bbe121826895db2b7c2b3446f88de0d941f8430984720c22575c83b06810f06323884707812ba608688950035258e048896304b6194a573c32310292b9613e808710012b8e0d481c88c9711cc3254ae182420b723f8c51b0fe12b7e39c84c90e792b762b481cc95b7011c1a64ad98242114256bc1b706812b5604785668a87211c2a14ad386f213b2564c35f09b920461af88110add2b0e0d881c8957f0c0412782d6957b07ac28a4a9d84fa09e409c8a9c9573093c13c82ff85fa0bfc0274ab784a21334556c27d04f2137c2708139076a2a76109804e9533096c12e8684952b129c08e844c9527109c2004a7b849e2a4a1e1c1b509dd0866392800b00121a12095c587078604ac10c87f294f302a40588124949f2a7422648a5813a27c445288e88c670e3431985e8944b1c7400580090ced0a1e12182a3050d27d6232861293e3059423484bc93bf04e40594309847616e2002c0050611)))) (q (q (ReplayFast.packedGroup 6 0xf3c2ab45078232141c473418f84b6063a62bc22d05b1315618181e3176a159416e434f85c623fc1a781650221314e08388fe9607095c5814c5183660172627c2fd033e093c13c4c4d80ce0e62625c8650f2d239e12788e7009d3096090825d184a218c16f84a703d20022299c4d304b614ca624c25d184907ee56181fa988f01cc03a8350988b00142c04c438cd607ea620c393077130fe0548406987b30f40d2866b145130f6107852309960674002839303d930ee3358580987303340164c3781560a0252fcc2f1586297a61ac9450d0930a60588c2898670bb412282c098632ffc2c44c2f958611325c6cb8d102d2b8612e8ae0985b2c140d2866a985708cc2ab45b18b62161a614cac3080d30761278121183a205a613c1a1158530960908817151e0b642298ac3027a0eac24345af801216ba54cc2551531308e26b8424925710044958406983f2c8c60f4c21951e2b0a3a1c04d0e85307e60b8424983b114c1d582ff183721c416e822d03dd30661078312982f13340164c15863a280a609c603008530460cf827c981708bc6054c0f87aa1552606c8ed1811302e11584f4981322bc3c3418d831a159a4b4c565089225a20f5c25b03d5301e08f82de980b0c0c2c04c0384ba159a0c7c1e1031d300612d8b8780ca019c0318b8694b329642e24bff86461e125fec2f5132907ae0f582de97f708fc0e24bf98f4e1f545f687f08c6b18d4033850f179a155a37ac06d0de92fde0ab840297eb06fc14b492982ae2d44460806b16c9053e5e6814f12512fce18b878497e30024005825e97df1e9c5f6c4670fb12fae13f8279057202d25f4c451145e25825f3c57305d204343b34bad975a26041e9837a97cb0ba417a8766929715cc2b7851b12952f8e5df858897c301741d8829c8e131c24476879897bf02340164a0394061e7a5eec79d08ce1e3a5accb590fc52f6e0a98424940b28143d7413f827e013a0a7c395029d2f6612682ab04f12f5e2268451095223025eac7b511ea1d6a5e9c83f0d792f4618b877c979f021c0164bcd8a1e08bc28a4bcb8f2a1fe43c14bc980d2155a5e3c54d03be144259ac25916692f160cf827897870f3c4604bc186461dea47cc423010e1c5a0f3c4d303ce14420abc44b02ae114243fc8f910fd2eee3db8bbb1111055e0ab8b64977f0c743cb4bbd94c60dac1d9844a97770c743cc4bb98012048a5dbc53d0fa92156197825510a92ed60f18514976714241a04b93868205745c94bb18ace2ebe12e825b0e2d2e762b284d31739268e254854b13452eb6252841e971f093c5c74b6996d2078c2888515072a155a5d5c51b0f0d110e221850f07aa155a5d4c5670de2094c0314ba78f5e1de439e876297072e9c5c1856e974f24cc5d2c93b0ee52e8e1558b7c97432514091461b85da24cc30d82c0973f11cc2ce4b9d8126018a5cdc8650f292e662398598972f0ecc1b54b9584ae09640334b9380d605544608452972328a418183050592013c1d48514971f0bfc13f4b8d80120f3456c4b8b902e2dfc2254b89884a107c21580fc970f155403c4a1994321de25c2c3a906d12b2e1d88aca8e5b1cb43bb4ae5849a2b9414d401380261ae25c1c51b0f3123fe12288fe970301b419e4b7f80ce23025bec24d04f92dee2278b7996ca100a5bbca6308951bb638b86ec96eb0a8c3c44b6581122d925b9c25b16ad2dc620b837896df1b4c3e84b6d866a0cdc0054b6b96b616225b4c235045a14425b3c06b00da0cfa5b2c1330245220e122888296c71e5c3b88a390eb52d863c883df0f1d060e15b818296bf0adc13c4b5d892a1eca5adc4950f692d6624a87b896af13442b348e785fe239a5aac23106812d4e2118a7508412d4652788c108a12d3e47983f107c21ec2467c197119d2d362a2859496872d0c2b34b4b8aca09f25a4c4c9168f06644194b4586be25025a1c25304a200c230ec41f08420ddc06983b0865b18741964b41899213ba59fc4af095a017259ec57d027d2c9e10d84af095a164c2c7885b0d6e159403c485b895e12b442d81bf164e159412b803109e92c9e0df829f164e1074325485b84b200240df89588437086c0068b2310b60ce419d89a890b72c8c12c859509d6256210dc85b0b2a086c4bd803108492cee017829e90b70ce419d859110b62ce60338ade966f186c1614b3584ae018a2ddc6030b752cce22b85a09657101434780b2855f0abc5954b29964612bc5944b3184b20ce40d98958965f115c39e4b2d8676035c14f4b2b8676034414e421b81ba086a594cb23095a0022593c29f12b200b22d6c33b0b592c9617a834c8fd713243f54b1981b62c62557caaf07e52c8e06d8424964312bc06e8100963f0934155897e93530ddc004803090b706f4268800b0a9e26a2390c2e90e42216c3104b1d827602d258dc1cd0396082411f4b1989a200b258bc85d130d0f261e48378944f067413e48b7837e0ce414b421b8a9e15441d8416f86661652096c16f043607cc0964521830e06040e4446188c211020fdc44d089604641c9804e825b06b4290819482570bd431186990d4e22dc1a687f7021a07ec095812d144d2c561a5887704cd266e181899a96270ce448d4b1189de275c27841e783ce002a587c4b30b292c3616e815502492bce2c08aed860a0c0c0274ae7870e16e2571c3230efd2a7616a8962807f) (q (ReplayFast.packedGroup 6 0x219c4c187ca939712242cb8bed0fb224e4625441388261a9a4c1c2b7007e1bd40d1819d0382071c35d823f04f208342b28a8c8abb1d643c183eb91ea23f4466435b95921f4a0bdc17b0fad0b0e3e985230fbd05ee5c88489086a260c2ae855f0e161e9c36c87b50f2e314c17185970fb62efc38688a50d4e1a944548617142a103416182c106b60fac50f817b1395314e3d384890fb22fb45248796939b148c49f81030a21260e5c887b50f4e0f7c3cb8489130627343ed49838f6a1e5c3d383df1306308e2cb87d89837165c3ce4c1585521d3a600c4bf12422b1a5eac2b105392ea633885ea86370c6c47f4b91807e1f5a5b8c09d08d20fca5b0c09d07e51f863f081ed0f9d2d6e2918b90956f097455b485b8672216a596c52b18a92a1e59a8a8688c30f8423049f984b22cb24acc25912b126de2b089b68a0f141c027468b855227e230dc2a30d15150e122861a894312842a14ab78aca3002551c24f1835216e2a8885a8d6f12b435b48a588d222924ccc24f13312a1e12a8c7e92530ffc4944a5188ae2b124f3c4a513cd02de12280b68fdf090c3f74701857e1c02513c54d18d1060e128818291cb13444724927899a249a500c2bf182927b62668c8693d711cc20049c187a22dc24c1c24508ce2a8c499493f8a462842470cb03035e0ce458d4895892e1f9e0b184bc893727ac24d41378302097a01fc137007e07b43e542c785c601020f6c4cb0a4607b201fc8e1156a238444a8137058e0acc3f3803f0f951f9e3f387db176e22543b8879714020c7449f89ed11fd0b1e3f388950fb62edc3cb86d90e161cec3d387b5177e2d6c3ea8785127e0f7c12586a70d4a1aac4548617127a285420689f513e20314061844d020e0b0c16382e503ae076401e865306ea169a01fc1a308962e1427084e50aca14b401f48e1912a1f2c470844d08963254611808d01ba305c63f856691c332cc3f388e113061e7a470c7e70f96225460a87db16d61ab42d98a2707b6238417081a3056e2702513c7e7182a1f6c5b586a70c1a284e3c288cd0eb527061408c9f0899260e3c88b610ea21dec3cc84951306236a4c2cbd50f0923863bf8755054e238245dc8bb0b0204d418548bb875a14d2404c57b101219aa44ac1370cd615ec23b87cb03420da427248098342226c27247e78b2e04da1edcc990ed50d3e51c88730d29084e4c287a0826f04dc1098569191504de2cc834f04261f2c2b5842b026e132c5098ba90ace0f6c5a18844869f1f641098a510ad506760ce8ab686930ecc26e434585460a9c3a6421d862e059c06082a7119a184430685df0c4603bc1a88033046e22ea109c7d90f9610d43cb87a717de1ed41ef889518960d7c34c869d0c7e24f447480950976124c24b84c102ce1d6c10e82b904260d141268cbb04f6289c2658311026a2a1a1a2c785049617ec26187e6843b1ed4625869d127a13040b3875b0d3218fc47480950d3e16cc34986150d36250c44a835f07be1e5c39d870b0ee209141f28cbd0566314c26e88090a320d141a4861b069e08744e04c538aca133433380cd0532024c18a8c52997b1e5c3b8824518961a643da83df0f0a17ec15184c3101107b626e84df170a06840cc81ec997709345504cb9885e212265bc1a3106532d65e681030a2932ce217891699631d4c18e8caf9476276c4444a138996256a404c65910120644509480990122f9a656cb810b2925860178065163504de25a8cad150e2d2c2b2825312c2012c02481370a6e32bc2254a87889a114c3a183ab090e2a1c29b813b04f615941298caf96fe1372656c06b18f232ae2ca8ca982aa2102653c3170e9d32960c084de9753132c5d44841889a21042294ca390e6233612582a7119932764a9875898e3052c3a84a5188561e5c3d38771193a1d6a132c26507e504ae528812a939b1c344e686a49697159c64f8b4b04f6067c6384ca18a76235a64fc089026602d240fc81f04f53276122814a99371d8c503877899331e443d08a070ea9325e3ca876f0fa61e943ac831d140d1a2e3458286992b113422584d7171108c611881c0979301ac5e44c93876e14e225ac4cd0969084e0d28b4b0426138a471c06300ce01944714c5d84a21b6c2b3818918b9304661f8253015230445614bcb97961f4a648c13712c1225647988951895323e2138c8a991b05f40174c8b8842107c26b899f8896267c2294c898b66158a59bc24b05d22b1c18b8b36990f14bc0cd84e2990b0f3c1cc4c8390c21604271820f061531fe4b08b9518fd32060b3875c9747068c5d14c7f80960e62410c821005931f62398c6698f725dc2c04b8180d62e02514ca29089a083c09a804e98f301ac034855294170f4c505496b811a25ac22983ab089931de49d87d48d1b0e543464691872a1a42635c00918d52dde5bb8c6698eb0edc2254c73866e31240314c71826a0c42637c3ab08a5319e633844c98db097422249d985d2217430b8ac7058214644ec4c6b8016196a610c53b02dd11162228c2097731e2c3dd8c6b0ec1238e5dc88e298d7059c3414c69866a14cc0324c6796ca101a4bcc12112f22b82614c04918513196067802c953b164c54e845298c7078c5704c61845606140e04c5f8242019a62ec20f0416071262dc49512cd31661c98aec87eb24fc1fa877a8aaf1b9c2c0423d8a56080411e8a3f0a2a) (ReplayFast.packedGroup 6 0x227a440c6bb039d00fe12a886302422b641cc8a8f007d21a611184dd075a013a431c6d904aa142460b8b3a8447138410884dc838b090c1518ad0829f047c62481eb00c500fe025831280571f2c015814f094a00fc43186d90b2e2ad40e2803510d2220403681c1044522062528acb066a260438e822915b921a636c8a2090c71b642cb84a5066614246248031183d16e636a87070e6e16e2412c3b70a6d2066018802d08491ce6152890a8a5b0354159852d13c51b6626680608c6b315c16e44d781ba0ec219fc25b146908f63c18759047a1dba078c09b01e1071620f842109ae071211ec2430295053e2cc814f007e122419f823d0f9600d40f686a90c691b0e3a982a70ef91aa615b89828c6b1a3438486ad0b6618d43a9877d0ed21e3c0b386308d1b1e7c5018c9b0f5d199e0ee876880bb017458d433f8056053c01f84a709460ac448b841918a20a6c14e825704b2019419f4635977e1d6c3b88a070f2d053e0a785988c0307bc16d414f829e1f2a29ccc81097d134e12a832f0e7108f655a802a83cb16041dc8aec83bb0a8c45e414f829e07743d3414f847a13342b281e5029e00ac215866709a611dc23c866b11362bb44308ae104061392269c121102e2b6425184190732024c02580b8864b068427241dd8056053c11e84cd0e2e048426984a3094e0024244856503ca15ac15082b10576077456c86c306490776335857f03ba2b82192c12115b2160446082e1060a139405c8191012602ec19287790f1a1d8c02088810e690c9619286a70bb614e430082430ee118063b287350e9d14e629c8784864b2ffc19245398c1a2a22269c41f084225ac1e58452847b00ac2b38bb1085608f2198c4790cd62184143c1a109bd08f601a825d04b600bc03282238ad22c6a0e2c0fd08a5053e015814f049e1bc442f8567008a199c6128121050e218c25381c50012285c0f48ae105fe0bf41c982230a250716197833101e506ae11481cc829f00ac0d585990056053c11e84d3006a0db40e285690e2e0484431807d06f61804211841f15c2056c0f483b0838b134c2b2853912c20484431807d0c022b844bc82d90d1208042538b55038918062bf8aed0afa310211ec5390ace096c5d78569006a254434481a7009214ac5da823d147e0e5461581cc8a73095428482b109a6147c241812101b60cc4431852d80be0a6a28fc02d005e0a6a0d5c42b175e159c2698717019e0484211886306f5053e2cc814f0996148c57681ab0b0105a60b48bb48a0f29bc2d0444383462d7a1aac333160500ae01587ca864b2edc2c64287824225e41438452808b093c180804518c6266c017806500c600b4575428787260bfa111c53919262092022c66b160a14a4283402b850e05ec0228355064a00ac0d18044805713340bd8045005604841278b5f056e0bf460e84a90956164c00482df044608ac0e3402b899a00ac01782b703950f0602580490a6d0c96022832502f50d561278347899609ba192c24f04dd0a1e022817b03ca16620a7c4cb0a4a0e4c5e6814f0886114c090863484df0adc55041e5849e0c042cb826f050e07942bd84790cd630b45f5812115c221b40ee8b9309c907961808b0510c214b4297811911ce21b44cc81e510320d02143c26f0602093c156819d04f230b44308119133109be2658523185a137a022c0450f6906ae33581e3176a2da40b4c44705b501163e5817b0f4e0f7c36c870b0e761dc402285970fb22fbc17a80c70faa15cc34c869d0c7e180c49e83e5112a05a429d85410a7e1fcc0d58785048601042fd89fb02e6168a0d5c9f302dd05a60bd87cb0f4e1dc402285970fb22fbc17a85730d3218fc0b4835f0c060f7c0d58785048601042fd8191042b130c27040c789962454063833701e6152c34641ab8ee2165c3ec82f517de1cec38586d907be0ccc06387d517f22ff428d869b0d3a23544a1893d013a225425d836509260c242ad40c7922a050456480f2808b0f7c0bd87db008a06ac3ec8bef021a1a4c42383c11112088406341ab8a762edc26585230a1e14441c981e3187501163ed80450fb22fbc30040458fb6085424a88a50e761c2c36c83df18b60c8c12182a30d4e1aa435586ad0c7e180c30688a9128624f42d98805050e0a2420689f503ee030c01e8045035608e42d3826f06aa23ca022c73b0db200f4206870b0ca60dd44b284bb0b4e09bc1a38044842b1254452873b0e161b641ef878504aa217c3ea88db0d4e1aa435586ad1152250c49e85b3142a10344fa80bb06e62e44184851f042a0c9425d825508aa09bc150886905360a641988b8d005d09be22a834b05c209bc2c04869854221a228fc8a50e761c2c36c86530612147c2ad46a180ba0ec410c8a990d41274652d84c0818f125423383df021a2ac434c86930d3a18fc4548847127a0f945348a15115e22544e880c68d1b1a341ca882f153a145a61dcaed1875312e54781ee95572aac3f24bed863e08e41a84b9182c612fa26ac4d514791806086860111ad289e19b8ac8922b289c12e812112292b2608f81eb144312ac6394a1f8e86324a4e5ca210fed272612589c89023119c425885d102205a24c1c1a3033a25420bdc17b0fad25460e781cb044a0702341c167054e2334304868282f700fc244817b0f4e1ed43cb877113961bd43ed89510e1a1a9c4548a150176))) (q (ReplayFast.packedGroup 6 0xacc2b541b3895212ac2c98be103660a7414b82590dd1031e2cb80c70fb103a617a81c4818f03a43e58597018e03a43e586d9069e1dc417a87d50f0a229428d82a304861a643518603012a099c0c88291006a1d6c4a881670ad20c34552434f827e2b5a186c4550805087662f845283cf29342bc41c194421a82074c29101d2323c074859703821e743c587610f760c5c0b382a7119a03041a78611043a177c077803303ce0c320e0c03501d22bac56b861f0b2a070463c84cb0ace11242298c2f0a060a1a0e0c0e9006a2bac30f859515ae070426581410a9a2fc42b341c1806a1dc417a88e70cee01b41e7844b0e8e1154561800d021a06840e0869f039216cc11b88c50eb519de0d5871d0aa621042b4822916ca072461384028c3f2e0430f8155185e068465484cb0a4e137a30fcb81067a017c0b582270ad207240d08c2f15862de2224c4cb022604744a68ca504bd0c362ca82b7043201a463c8b1b0de2070210cc595035605041e7845311f61d1a0d5c05d0e3a06aa0f3c2b702d601a40aa8b1b185e31740e0416b97020cf402f872881d30a44074413f885a2522074c597091212945818797094a165c24484a90956163c0748b3b099616ac01a8567048205ac1748ad10a32079c288850f03a208041c98449027e0c5c16086150c3e0f1c51286770456022c56e8402827f12ac2548219186a1a145e3830d011604fa59dcaeb16071e743c587610f76059c4668af70c212bae3ca87590f662b2c3c14ad18eb6059c60040e98b2e1f64252859715a221fc3cb877111ce03a45d5851b062e1d743db8c81018225fa568cad115af00d43544ad196de1f643cb8ac70d3e16cc3c283c70eb52b2e65183c68d2321fc34c869f0c0616cc34883d8869f1e743c587610eee0d3c3dd4ac994c62ac42894ab7958e15e43b34ab194c60efc28b4aa1856e313a4bfc28910e62c92341c7590f061e5434187b28d230bd413340e98f2e1f643b880e908aa1e141518b37016e041c04a869081d31e5c3ec82e90ee22f9c34f85b30f0a18c40e2831712ea03a43ad469197ae101a2a4c9ab13c6114a1e1c5490785151e2a3869092cb0de44fd4725836e0ac4392897e8c03146426e8b6e831f00ac030818f09560cdc5a6859716e6047c19b84ab00d22a64127844d12ca1d0c300464b80160de42a8864a831f01840c784a9094a00ac0c28aa10012154419a889504560de4279418589a2096c0058b6d0aa20612550c02b154213242274aa180c2063c254806518d507862c78ade831f01840158a9d03c200ac0308a9d001a048440b800908a60e541c78597031d2a7619a891a83c30784005802b045f13440d889c683c300ac22784c900ca019c6354061805601840f084d1099e08bc08f815d1359139e30681dc84eb0d0454c422f80560784268856500c208bc27383d100622b7c25c8121083a105c31a80930ad609d409c82bb017108be01581e1099e13442b28061045e01b41ea806709e6048456b8a98845f08bc02f823509e508be1178adf09e601941158894845f303c117889500c926b6034806304ba2a62492c9250b0907860158b73180626b4031802b1806078254ccc4b05bd28d6114822509dd26b6030802b13570f441ea84ec93131ef43bc878d0d2a1d8a4b5c9fd0fa520660908819102d25964d6844c925f012c4d5418f8e86121c0f7813d15c101860c7892f00561344033812108a60f2c1e7806d00d601841a081b709e525561e783cb11c924be030818f00da01ac5d9481998de24ba0c7c18f0b3111de4fd805f105213ba0c7c02b10321324267818f08ee24bc51a4819805619565b98654846b08d42aa46559806113e017803109e10796226811f03c300c44fd418f902e00ac0a7c4c914690186015896b031e07940f08c49143e0f240a789a500c1053e015818f03c231241e4896b03ca287c0a7806180c22e1a0a7cc49029e1954005881883c300ac0c781e512d611dc576844f06ee10944aa83c903c1113e23b844f099e24bc1e4444f88ee05a42b3892f04b600c411941e5902e11340f283c989a220620f2c5670a12096c0188b88831f00ac4b2818f0aca134403381211892205c547866a831f25940c7896b03c300ac0f08ab70acd07864d28169143d063e4b2896b0056205c54c806706da0794298818f153a0f241e583b905fe060a0c7c96b0056259454c853106da205c0338ab7153a0f241e583b9089e046402781e105ae30640d8818e83cb00ac4b2881712d6019c1b68aa107920f2c0f289c70afa2622550c81712ca019c54ec82d00552a6640b85470a66019a4b2c9650b3108ce27884ed0466155223cc1b509e106ee29e87a8830b13bc0dd8185180e2b7a0b4c47715da19ac23c86e703c605a2455c4951155208e2b38c43104614ac2c04a5b856226c24b2c96b005625942678a35125e11dc40b4a3589a2196a4b2c02b0ace096c12e8964915722ac62d49fb89e21c7427649f586f220b44b2496b805613244b586d90ace27ce12e881892d7166401584c912d6278c26483310895278e1e783cb09d9271e27783d309e125e62648b490662205c226844b02320e545bf886892d700ac2648b490662205c4b2c379005e13c2473c3451829227e229812105a6227c2b348d580f60a62269c2b109a522f612189c6914b1dc45fe87d4913f1334033489584ba) (q (ReplayFast.packedGroup 6 0x1ff4621857b03c6144a162c59f0b4e16dc2f381d505d6044416244ab81422e8a155c595067619543fe427184e216720cbc2ab00ce065c0d78bd90d76071a186c55302dd09c63eb8271061a12943e7852b0fd612a425588308a57257413842af8fd606dc25482af106112a60db8b4082c300a401281610dfd09c618687cf094a0d3c13884ab09920cc454684a9089912ae2648331089a044c430831100b912a60898860861b12940b5802f061a0cdc3e784c90b2225e403c44778a9e31aa186c4a50b2a153c3e786d904e2047c4d64271899225920b5c4a5005e12a4015847709521294138802f005601a40c7891b067201b41868421085615a401a816a84e300bc254802b00da09c224bc497159912a63eb85510a55129601784a909561294004800b0062192c0158c6b0d0713244fd464b894a23621e1c4cf078514ae0da8b410f9d1296017852b094a12a4138802a8b570ab412688b68a571f5c25484a504e111de034806d169a133c23b43dd87ba114a224c1ef03e910c619b859487f32dd43ba43dd87962102091c04b00c6048a1e4c4c90acd082e105820f039d0c464ab858083cb1344032419b944e16ba0c2c4730a5630120c0c4cd0336137a02ec861009e160410784de805f00bc02e87d681f323ec35a8c7b0e09017602e80f9094a11245a684cf0ffe11340aa847681f30614264805d094a03e40f28181158611cc0f08223133e0fe421041818992159c225844d178606040488c6700622f6a0f2c4c90ace129436c89f281f3061402e80f9089226042648567094a112c22683dd02aa02443258ade818f12941bb834f1646031a0c2c44903ca061402e84a5089611345318c67152a054c1e48853084200c42148c85009a159c1288a5e83cb061402e84a50cee2ef463e85aa830b0174252802f01f2153c40c83c9173e11340f2811f030903e62528a9d005e20742ce8adf08e603e202ec44900ba151426787ff15a5017602e85aa83c313244f188c109ba0f04434405d862213240f0805d005e11cc225843113c6230233bc06b195519562ca8655067206dc56f83cb09e5195619e834f04e1138e2688062889311cc2d54181830232141d684e2886311344958c670226320a1eec44b00da01a44608c66862300bc5cf802f0b3a00bc0f0844b14c624ac226805d16ee22ec035804d0731078625481e104e3154422441e1895612a40f041bf8a36299202ec27100ba08645de805d095212ac4f7818506f227ec264831115b206fa07cc44b102e192a02ec3dd153a00bc2d5847313d61134560844b102e10c408f80f901ee0174325c9e309a2019a30fc1b516810f762d583dd13d516ae017859c87bb00bc218859d08e612a42558185080e028c0dfc58f00ca2b7a01fc4d1129d00be01f802f094a20dc5428377037e0c342678545169a25b402f84ee861b267c1cc884100961cfa0dfc03f094a2a141bb842716e60c3440c8716805f00fc0df802f099e151418685ab095212ac1ee807906f2302c4ea8ab10a2116ae2a28471899e0d3c56943dd805e00fc4098545099e12a425585ab0c9601e4203808b00c90c3601f827190261514267833f04ba1a5a017c1bf007e00bc264856704e20c341a78841012227d2186c4a909562592138c03f0433132432a402f861a09c40178a6306220862017c271177a09c401f8b7314c612a41bc831115b2163c01784f2862311c41b54271861a0aec1ee840108e210143478311061a06fc01f861f069e09c4516884084e309c40548b5711c5187e1ee830d007e12a425582b71656163c004844986f2201a188c30d05760c441ee8401080a025422a89eb16de0c3415081bf056e2cac624831508921e2c3dd87610eee1a543048bb888931e0c0f3876e87f705941a643dd8ad20c32188c30d0ad20aec20082b71656164c6364203849e2e3c17e820305b90c3601f830d062213242b5856707f22d44048844f030e2c42188c30d007e298c2b5842d07f228bc22584a9006a0c42186c03f061a0f74264822309ba2b0c2cb84070a6e0eb40ab43dd861a06fc0a085970fa20f7422a8407012a1a0a1eecb9b070b1a7449e8c9c869f153c656430d82820c3401f8035095212ac188c56b0b1e01740da89c109e50c360df8141006a15ac01f8a9d0b2e2c6c0d8802f04ba048463980e3102e0fec04941e784860bd40f341bf856206fa10cc56917ed06fe01f8141006a086425484ab0b26163c5f081bf14362fd210cc03f162606ca0e0c25716ad031e0638746836706dc58d4141885a15aa063c955189900fe01f84a5084e031c6478333175900fe2cb87d9018e0ac40a0834f006a031c01f84cb147a28dc4b04141818e0ac41a780c7036600fc0638bbd146e05041268c110a3d0506063859702820d3c01a88e114be01341ee837d1346070410c8b351482018a0e0c33b067201720a0c2830666245419f8141038100fe06385970f9600fc519830d049a0ab44ad851f01522df413d81a509b230a4188430d818e0d3c18689170ad206ca186c0c70f960d3c01a89170ad2112406387cb069e00fc48b83f916a2112c54383850ace130c3b8830d0a361f52224ca5f0342073c10684e4861b1fdc34d869f0ce216cc3ea84fb0a76209c5b1403f818e165c1998255061a0484624888b0952111401f8b51187d0d3e0e280c6861b0ccc43141c5885a) (ReplayFast.packedGroup 6 0x1bc3ac44e392be143a26ac0bb10a112ce0f284a593c62b4a0f2c4d109c6079459c449393661f92243c7bb08b61ec220cc6e1089a114420c83cd0439003e22a87bb08b61ec440b800e88ef2dfc376806317162dea238c49511590f46502802f03c30f440f087a0888f280c5008bc088471b1c3d8401b80361f421fac3230f010f460f085c2876324343aa42e985d215d21bdc24308e109d6547873105b108be457832309ce1a9a06cc599010f109c2cb856b156a2124158808701b208bc22a847b08e615fc1bd8565099e13441b58405179e23e441b8377091212dc4ce8275121e30321bdc4270ace0dac202808b16550dd624784ba84eb1d8c3bc878d0f3e059c4e88630845f036455a8597084e15ac1588087006a212454988f714c60ec4117827506ee0dac025804d01662c2c04584b700d208fc2ee81c8864b21fc60686a70d5a18342d98105071d09d6211841f02b60dd2117c36b00960134059800d034d036655a8597084e15ac1588087006a212419284c906ce08bc47b80d9106e108c1e882750342066402780a70e2d09d6264893f09be27bc430852f0762029c1e484b70e2e1484034823e845f20342bd828681b32f3c06f8199045e06c4034893f0aaa2d02043c4270ad60ac41508849156a165c04383a701b223dc0c0c37b01bd036607e80bb101a15fc2bd81a10302137c49f87170aca03641fa863504e90fd61fa87630ef21e343cf81670c6221cc3f743f5976e0fd435386ad0c1a16cc2234325952620342bd832488e30b8c4fb8630810f2ad421388490ad60ac4043444790fe111a229c6350681111e544838f8eca1d3c51d877a810f109c043838f074d0fa624787c08797276c51c43b194a611cc51843a7884e0da21c7c42706ea0dee035815b06f62a121bac0df080611ec1b54087880a2cac043836994ee20da1a7c3eb0f190d264c987c708ae1eb219ec76f0f7e0f84597412b85ea04aa186c4cf0e490aae2b581b70dc203d458d428592d62f2a138c9e3073108760ad8203896600bc25c41ad83c206b41f941e187c20f7c3d841ad9326115c3e3419787c21f220bdc56b0562065c15b82bb02f5065e15b82bb02df05bc3e4417b80c21a320b7c7790ec61ebc0b3845710fa171a0b5c8790ad504763c6879f0ef210241718317023905a6127827b157202c4108804e826f06b42f985f50b46016c1f4849306ea103208ec77913121d8c3068623135d0376017879281ab1e4c2b8876c80df0f9c03740d38b1e16440af40cf805e145c0c588b312c601b40348b0e811f107c21184ad095e023c01683b10a9a1992063c02f0b3501e62648b42805f00bc252816b019e00ac0c780d3018e2d342a284cf062a04744ea898b01aa01e454d874b01ba283c5a1844d08420da40c884550856137428c887f026e05a40b78ac713b21a4431088e707b105be638876682d31e3c36186590ed104de3d6872d0f39047606784a5005e00ac0638545099e2d34069818f02d6047454d844d09de1d0c50f85b50a2104762678079072a269463a854681bb00bc06784a50056031c2a2818f08e1031e25280cf005e00ac069818f018e13240f085670896114c06e8c908227304c34c40d5805e00ac26489c701aa20cc51e8c8c81bb00bc067802b01a6031c0f084c9094a112c2298743104a044c1a4804e81ab00bc0c7834f0055031e06a859101ba00bc25280cf018e01ac01581371082047427187fb0e4904de06780c7005e00ac25284eb07ba054c5ea40dd805e033c06980c700d6063c252879501ba041c4204123862e0a8c14240dd96de1e0c59b87d081ab031c2528676818f00bc067818f005605ac06a859101ba031c56f40dd805e033c015816b01a612941d3818f01aa0cf42c880dd11ca04dc0918b9507ae019c1c78447090e04ec049829509e5048e004884102461d1a09bc02f031e11342258123005e063c155802a82470024091839881bb00bc067818f02d6129406a833d06f20f2c5ca8747133e0ac4067802f00560a6c2748a3c81ab033c017802b02d6129423b859481a7165c067c59d019e00bc2b687e1019e1e6c01787ab02f605ac25280d31416260418a865501ba211459480d50ebe281c0cb877481bb199c32a806b005e0f2c225880909a9034e0bd816b094a16bc13889810aa6034c06e8b2112f627e434040d3894a05ec0b585af04e226042a980cf005e1f3c264856701a61324017884110662d0c08e8136819f05ec0b584a5019e16740b781690406153c3eb420384aa05bc2d7830d03bb2c842d640cf8b3a1e2401787ab02f605ac25281690f9e1b64347864b108a02ec10e838f079e2bb46268bcf13022b8409080cf062a07bc3af82030eea07743048734843b1b6410e468f82f61b64252816b02d200bc2d788190062034e0698844818f01ac1bb80c7071e279a342c1890395199e0358377018e0e3c407465594162e044c0464b87a60f2c44f898089ab13543a3452b8cce1df2175cbd105d510ce5f98b6288630a0c593427182b205541ee88448337047c42040d3883e034c219417b84e2066c017817b02d616742678545139a1f3a175c76914721d4a03ccb4d0a8a133c19d8078833709c40b584a502d2066c2a58395105e114c090868082d30bac2d7833702d210c2175c54b05d505a608f81eb02d2018c285889482d305a441142eb872a))))) (q (q (q (ReplayFast.packedGroup 6 0x198432f863f10ba006c57f802084df1dbc0bf826f00ca165c3bc426f956a063c13782b7055509be55a818f006a1664155824f04de110c0d184c905fa20040e786a9166208fa155c76d0eee19541f086610cbe18fc42e83f10d662e941af851912dd05fe2c1818f02fe123c155876c82ff160c0bf82ab80ca16620bfc4bb0cba211c45787650b121dc418a8a5a81ff063c22a847f00ca165c2bf80ff0ed21db43bc83e1091e12ec32f865d0c72211c457817f0ec903fe155818f08fe165c2bd806508aa03fc1fb835b067a1d5c0b384bd0cc219742ed88470e6a17542c480bb04aa228a19ec18f08aa11fc032857b055603fc2cb83f706b615fc1f0887b09760cf41f8865f0cba0d7c31c884709ba139421f85d50aca132c26681a1020e215416c45d5915e19921fbc7c90ec60dd61ac85c686b7123c3ab809b0f820d641fb835f13a61efa1acc84b0cbe254a07fcab501fd0aae0c787a308fe165c3d7848f08aa0dd432e884715f216143be81bb04aa0d620bfc255159d03fe0c7847f0afe165c0328455137a07840bf8ba701fe0d6c3d187a10ea624d40b382ab0ef90d6e4de865b06b61cf43aa435b86b61aac287c93d14a10d6e10b831506461cf433282b113621d6a07fc1e10ed21d343b6876b01fe059c3b282ab897a09542f9417f831e11fc2cb89bd00ca115415d817f0eda1dac3bc890f15f2085c3b28771062a26c20bfc18f08fe165c4de845502fe0aac2ea835b0f421ebc48788da86b7063c23f859703c226f42bf857b08aa143c1cf824306b6130c2b284c90f7e17ec32b86a7159e1f4a1cfc7b1121e0e7a1adc4bb0cc2197431f884711e623b41ad450f8f021dfc3c6850f09751756155818f08fe165c22a89bd0f821e1433387da855705fc0c7847f0b2e115412a84d30556175427b89bd0f7a243c53545d58f821f6c562850f910a18b20bfc18f03c211fc2cb857f08aa05fc12a84d30a1e0aae15d82aa8a1f26f43e087b50fb62b14487865f0c722b3a1acc30d0f4d05fe0c7847f0b2e26f422a817f0f461df433387ae82ff063c23f8597137a15ec22a83590f021e1c487878502fe133c29d850f09da0eac4af4359831e115423f8597137a0d643d88a9f0f910d660c7845508fe165c07389bd06b224da1cfcaf90f790d66121818f08fe165c0f089bd08aa18e41ac86cd0dfe1ef4151822f0c9e29cc21e8909010a0514064835d02f217521acc2bf031e115423f859703c226f44258b7107ca23cc31c82430c9e29cc21e8359073e12ec330860d11522014206810f06e618ca333c90f15f119963c087650e9e0f8439e433d867a1d6232dc76d0e7a1d5a32ac9530e99192e05380628c13090c39c45f5902e018a0d6c63f035a1e9a034cb1b00d206aa2aec7630a7a1d72256c4cf075a257c25645298cf6156a28fc7d3091e1efa27ac03109ea140c02f451788ae1e02281c15d119112be2b2825104a62e1a256c50309d903565b78b8308b60352240ca130f2d0d0610b883d043d0c061d9813d090908ae254844f036e1fac4148159166a0a6a109c02f042614442878963009a257a109c02f0a4a149c4af89630a2d081e25784ad00110806012802716021bca0bfc78d0d961dfa055c33b001102963d9855d0f29019e036834080cb02ac12780670ace0114006859700ca0c04043817f012a327c05282dd04022a8c37384cf160a1d6c3ed87a70f8211540b383e1091e2aba100c04d040e1204582417f849e0c0434340ab808a019c2cb8065049e0c04055817f062a08043de87b1137a1e8422b83b110de19720b4c2ad04f502ae2cb8045137a019c032824f060205fc18a81690f921d8c1f3816701561ebc22b8935097a1e3433082ad0c7e207a055c0a904f60ab42b4878d0806115449a404580ce00342cb80610156205c56c8c3f008a27ba0bfc067049e0c0443680890d0d05a64de824f042605a4156827b02fe19fa0b4c1e102d21d5c3d180ff0f01084e127820181521a1a0c1c75d0f861e1c1f3893482ff07840b487570f461f0407f8781052a21420b4c2170d4e1aac454893d082202ec52882130f4e21443be406780ca093c1808067160a05a430482b704f602d464f897705ba14142b341699542019c582824f0602147c0b4817f009e02c4343417f876a27ac0c141698402019412783010ad209e40b4803502fe14a40f7822b0399147e0338b050b2e093c1808abf05ba055415b827b02d229e41d683b508962a4c37a83410db6147a09dc8b90eb5019e032824f0602019c550880c80cf019c05a8686815711cc030406782761a1a032c24f06020ae413d80a104f229ec0c780ab0bea05fc031c06700ca018c00445f5849e0c042fa4609849e0c0422145f5961a2afa0c1c24f06020adc0c18bc504f605a405480b10a522664092806902aa07bc55f45f38cbe197431c8847159d1776106823e89371324278400b843e127c4f0400981e6002c00480310d06196a07fc0c101fe285224cc48b126907e624c8323069a0d440fc8bed097e126c26045c3880a0ecc47b45af8f5e119c3f244d7891e1cf2230c24d10a22c64392444f836e13244e384a912b2113c12b897b124e135a1dec733005e1d22000c0010102118453983bd071916b624a848b0f1a00bc3c0455591ee10141b384848aa7116c22b878b010e1df22a3c1c3141d13a6024848489cf) (ReplayFast.packedGroup 6 0xe644f7804b10d1004e022802b0162053c03d80450056004c517844b1356080a058c07b016225dc2c0813508a102c6022802b029e01ec022802f00c22fa42b340a7809625dc622407b808a00ac0178061014e160403d804b12ae02d403184af056e1fa2053c04500560eb403dcc8503ca09c2022c02f08e6011403d89eb15262b0421681570166160407c88610a5e02c40538a5f09121bd460784b309d61f6a07cc07b13d610b401a804508e602cc2c08ac102ae0eb429a82110ad208340e740b380f627ac216803508e601145608569014a02cc61f82730ace1a1403140b388e6055c5168957071d029609c820f04ee0c2a03dc04508e624a45a88a53085a15a401a807b06ce0294002813504160c2a052c47316a200d42c083bf10c2136c2b381170dae061c0e5407b808a11cc5a88a63145e112c07c8473008a24a45298a63089623dc517820307aa00bc5b3848916a210b403d8569020e0fb44d58565077e0a642c082e1005e111c052879f10f20d3c3b1878d136e0a9c060801d0c31029660686a50c2e02943ca89b70f0501160228473005e11dc213842d02322b045308a2d0dea293c25c88f104ba02cc4ef843300920b6c36c81ee84bb11cc006825c886702cc4ef8c7a823311dc216843308e62d4408c812108f2298c225848909ae13ae535813b8d5624f409d44d796e6018a23bc47308022d4408c84790f9611cc2008b51024200bc5b984768867011423984330802294c5a88ab3145910ce0178473084e1f6c5b9843288f30d9c4308af28867018c12ec02f0242097440b8a4f0dea12e44788a98882f12fc49688f487ef0b7431a81ee86eb264c57443598b421d6219ec34511ce1d92192c6610d322f9c16342eb86921db43b486550eee240c490802085cb1d842d087ac858f254c3b041f98a96153400441b9867a1eba0b7c75b0f821e9c374816f08ae0d6205fc087002600ac55a80bf05ce1d6c3e087a703f21dc205fc0bf035e018c12c885f0b2e021c009802b156a1d6c3e087a70faa1f6c0b3848f08ae14f444340bf817e2ad41588035039a2c6c11381b912b2018a05fc087002600ac55a82e705ca02fc3c0874f0eca154c1ba426f899a2d1a05fcab500260b9c1a2826f05ca21fc043802b006a07b405f81911066072426182370ee20b1c36d8751194e0b8c644834a858f059c04d82c706f61e4a163c5c707c229ba05fc2c70c4602fc302884f08661c72163c603017f02fc16342e7956a2b5a172c08700261e9a137c08700262ad43d380870056019413782e50eb509be3b6845704dd0b96043802b0f8207e61f0845709ae165c1fb416f8eb61f0459987708027021c264801318062d2403140138992021c00984f113aa11e441681ed0e0a10940a6cad500c5004e0438ab5099220cc0c881a302de0ddc277803500d20a8415882eb10fe07b429d8013058e242c3b38765062e02fc0178c9b0ce61fe205fc87f12161d9c3b2831702ce1db422b81f90982124405f814d0cd10b1e3a7874d058e1d420fcc87f17a6059c48586bd0e3e1bbc3b387650eda1dcc22b84c108fa198432f866905ca0b9c31f86390b660fc41a88bed06ca1bf4184848d0879004e30285df002621d4310893d109e0bac19287270dee1dec3a8871d02ce00bc0fc879e864b0bac29d859710ea18842ff8847088e326c3fc80d685d71da43c782e305d621dc405416f810e132441981a303222d240318377156a06a40db84eb038615ac20b84f70b2e10242b38c0304820244223884102de212c43a87170c121b0c37683248c131c7435087570eda18243c0471d8f261e3c3a885c70ecd1c5e43c8c9b0f3d05be305862101ae0d14082816e8e0b2cfc60746fd87122b9a376c48f0f451ba63e083e10f4d1b6e3a983e10ead1b363bf83e70f011b1e3de83e70f910f2e22387910eaa1dac3bf83cb115d0d3e3cf834f0ec51af63b683e10ed1085e3b682170ed5024e0498062873311441c7c44d079a0e6206bc38f0f1900b606b802c832f065c3d746b58f0e2be43e146738ace19cc3b281c104b200c43fd46738d5a16cc355893d0ef21da435e86ef0e3e2ad43a6834502ce07e223ec167054e11f231bc6370ce51a8e487870c8d43215c34bc48f0d1f115c48744f7931613da346c76b138a125401787788827104c46d465986de1962341c0350d03132415b81a3151a073c10681a30df919fe06688208cb314ec4ea457d8992068c54688610afa30da128c2510cb119ee1b7849a8cef268432e465984a6018a2bdc035130513de0f6852315da124e07f858088fb2a5c4a9447589a22c421e3c9870587248456241a18f3e132c1f689170f1a0b0c26e84df06ce06440d08199009e018c053840308aa11f43f286590af6124a161c9170f1a1e7c12284f70a320b0c4a687e505da15c434c869d0d3e180c49e85b3078e11d42018095015a09a4249c2a50ec50f1e3f28291078e15ac2138493137a12ea1e3c7630f3e0ac41e3878c8ccb1f4c32dc33f10be18ce12e806280cf01ac033462d849e0b722f9c8bd115d17561d98404865f0cbc53f457b85221eba03cc4570f920fb43bc845519720adc4248461006a13942268b8900f21f4a272c4a3094e105c0d5880700110d6e3bc88a7006a1f4c3bc84c9151a0adc0d1852f039e28d411f433d88ae1f2217ec7fb0dc10aae1f087be8037)) (q (ReplayFast.packedGroup 6 0x113422883cd00110c3e08f881a84f700bc53341a584fa0694435825104f509f6128827c82d309340b44307901a0c1c40681a504ee20341ff89ed00c50b6e08b8566826704cc00642c58a7e0dcc1c4849d07890ab61f5876084f32b6c2b942618506216c35b422b91ca036a109c4a7094600220a9c9070c7900365ef81530019083e17a802081bb026c1ba40018f2e03743bd820f006200040f3c461011905f6158822a80031e5c000879f01ba083c3bd82c502fa1e740ab87990a7a146c0f385b0841f00043cf820f0f1e0b143cb8791092a12ec330865d1152211c521836f0f2a32844ea4001805e1e4c06e877b041e1e3c16287970b2e1e74000848b0f2200c43a889530cbe217414241e7862a113a0bec20f058a07b43cc80130f26123c33b84ba81bb03742cc8795041e1e3c017879307c203743ce82610f2e13240f3854513aa13bc507800102fa1224109859483cf083c3c78751058a1e5c3cc851b0fe2079c1af89410ecd03761308751058a09e406e879084f302fc3ca4261858a09843b388a70f2209e42cb879f0c260d8432e4279841e1e3c3ce8599005e1e4c245800084c32ad43ca820f04c21e7416281ed0026165c3c989bd0cce1e7a130c7950f2e13241218261041e1e3c1628be5054615cc44c8699032218fc270835f156610ac4798790841f1e5c3ca84c905221d44162820f017e1e4406e877b029f06dc25482b1006a053a107c79d058a083c3b3810d0d3a24f4148827882af133c0ab420f8522083a06ecaf502260372107c7970ea2083c3bd82c51092109c3c882db0f3e184c24a86610cba22a442389b50e12235c1b784cf118d083e3cb83110f2e0ab41488035049a09ec5be820f163e039445841bd855a09340de830e86230704031430f852e20ec070c15901c10c2e3788062858b0b14185879e858b00bc162879286170c2c3c7829106161e3c2c187970ea200d40b380d90f22125457a84bf0ef6197415888470366236c1e1879886170fb422b8bdd0f26004c0f687948003115c25d86610cbe18fc42e863900010b6e017879307ce122c49a82c588b6306a0cecba3033a018a15accb509bd0a165f3856f12962e6c0d1851914210a06054885e84f3254c3a840dd81ba1e7a13bc25104fd07f6267812f84a2159a02cc2510569000636283e108ae0fcc2b9812f07e215bc1d0872703fa16dc18785e3087a0d5c49d83e1087e10f4000810f00b20e32135c249013209aa139c4ff0a02150429f8a5884e3160c1e5425f867a1a4212ec24312fd096e151837a824709140914259823626b2129c255065d04962a289048153095c09240638152018a08ac11500c5046e08d806281b7036c03140a38146018a050c0a100c50486090806281230244031408b8116018a044c08900c5049612c8062801b003409240e1801a0382036c24d00da094c14c8483182e256a129c33b00bd01b6129803500da09340d1888104f1094e25a84ab00c5079e153809b03cd083622b87e6819f023c291859c811f14642918045011e033c10687b509161f02119c7c709161eea106c349041a15bc3ec420d869224e2105c5c71096197c1634047808e0f62067cab5008a033c047816e84072a9c3a9408f808a14942658203156a109c48b83a701b2159c55d808e84070a4410184cb0a12033c02285230a32082c3e081870cbe21743ec845b156d080e06780450a46146410582030f81082e3dd876b090e2a9c3aa420387ce122c4c288a90cc2061e2458ac5097e116c069411995961e4c3a8845b02270f9c24c40fb8cca0462079c76d0f8e1e04089857881a7059c3b040cf868e093c12681870a4e253426582b70d52068c2bd856b05ce03ec07a80f705020a442708135170a033c2a6854b01a603ca0f7c3170e4107963d687a30f1e1c843a941a7928a018a0d0c49f15c5061e291859882af28f451b8062808b148c022414f938e01a208cc1a10ef1045e12d863281f3115427c4031856610ac4f287ed06ee00c40ae80f90aca14b2018c483006103e621587ed06ee27940ae852d1052095c12c84f4806300c420e897a819b0c8c4e540b58aca25cc0a7407b856201ea059c3230ef102c63a68af50ed5029e2d6877e811b0ac40e0803500f729f44588209034d01860098045805e1662009c045002619ac030807b011a0c1c0cf82b716be0a041298b1c80f7004c022807b0055023605a8061802619ac22a8045005600bc0308ab5011a1324297889b09b902363e9879516ba1a8a03dc4c90661004e0098045005600bc030807b0382023451e8062811b0acc0178565029e033414c80f9053501ee0098ab5008a01ec04687a507be1eca046c02f008a018403d8795008a00ac03d802f00c21f4c21a84470f9a1e0c04686d50e0e1cdc3d282850f662d7423884130d4a2724351836f06e2031406186170986131c234846504660b143b7806b0a92029c5d0408d8f06092c3ca407b8026011401582bb005e01842be84c904de159c12f809108a202c41cc4013808a00ac0598849056e00bc030801300f612bc0468261006a10bc272844d020e022434382e106b60a1435286170f2a25f43c1408d805e01841568117011a10644244117805e219c41d80f991e2227205ac045005e018464b40b3805e0114030807b192d02c61d6831080f7004c022802b0992159c0488451089a) (q (ReplayFast.packedGroup 6 0x28203cc7af0ec60444015807912a504a63b181290f1a079c015811082531d8c3d7809b02ce096c3cf818f022306e44a940c7802e21741768573018e10d44dc40c7802e031c3e240578e221b743fa4017802e015c42e8a470f7d005e0178057002e1f4a02bc27b10ba24cc11481110f02015c2b68349084e10b42438acb0ead044642e82ed0ae62654140871280af21d442e82ed0ada09142b582a10ae215cc41c82690a3211540c8809509be1324201802b069100f62b584030542263200bc85d021a185c18e888302521fdc1d18c33048a0bbc130887505da005c00a80810b7e00f42db85ef0bee17342f1826d10160aa404f85f107de044402b81db0c9d09b60b88194802f09b400b81710b7e0692130c85d1122291c1de422990ba291a111cac3088a2a3c07e8836841b00bc5cc4205891a12ea0dfc4dd044614da0ddc491041906962f78194827316a401e85e90b4e0d5c0a340d78272024a052c4cb09be00bc06b859908e6294c052858082d702a42b340d7884e132c216803509be32d41c9839507da00bc2cc856908e630f451485670b02122437a824101520814288853b00d206a406b811d02d5035e19e84470b1a1ab44d385b301ad0686090845118b20c3a0cfc5850b0e06841fa419783da02820c4c18f03da004a057c0af034903ee07d87d2830f028c20141418a2214541e78396816f14ec0dd84e309d902860308a670fca02843ed87af002602dc06c86c6816f036414880350f7a26f43b18167082e1e3415880b581ca22c411481b281431f6c3ef801d0fa602fc1f681b9032e1f243a486e50e321ef44de8ac50cc2197c331863f115218e44a18b4f11d210f421f835f06ca0e2409389d30a32156c1bf8309028a103a023c35f13a500760df8047016e067c2cb802f003a02843bf81410ed602d401a86810f65050624387bb0f6e073417a82a304861a7444c8261127a06443d084bb0fe229744e740b5890e1eec3db82b902821e843f8835f12821eca050c01d0a7606fc02380b70b2e00bc05a80a104661f444ea836f030710343e388a90cc22b14079c2910691028629d81bf016e00bc0cf8597003a02d405087c30522146c1a487a30fe20d7c3df88931282064407940a1805e122c22d8ac50cc2197c454885d0c72104420681cd087e02ec1b7810709e6275427681890ede15940508092816b007405b802f033e011c2cb8119016a061c2178349039a15ac15b8ba482331e2c119876101a6105a05ac01d037e011c05b819f0b2e00bc0c381830f861e043ab80b50231060e02380b7033e165c00e802f030e122c22d893b0305061e017869d127a061c34c88a90bb61e043ab8423117e0a9c0b3838101dd007629d81bf008e02dc0cf8597005e06ec1e886cd04c20f9c3e387c305221d5c21182a702ce046405a86990d3a007449e8315118502d65fe89950eda0b8415b80b5126109863db87bb090e24ec34e893d12a60a443aa419f8a7606fc023819f04bf245c44681b701ca10bc2b280f511d5067e0df853b038a067a05bc0b70376011c0df853b052200d43b1816701ca1e3403082098f7a1b1c4de841681cb29f444681b7056222c42b282970412039205bc1bb008e1ef40df853b0f5e166400987c9137a06e456286610fa622a452289d4808f02dc05f81bf008e02dc44b803510b2166401783490432097c3e387ad058e0f84330863f05ca1a04175425f837e14ec02380b70b32086442c802f0692283c0c88897006a252c254868104bd02de0238859112e02dc017859716de0d243e883850add02de0dd87d2808f011c0df853b016e13242a384ee816f0adc18882e9005e011c1a482bb16de1dbc06a80b704070aac1ac40d5909618fc32f86990ade0b1a05bc2030f59011e1748311005e0aec15081bf065e159426484d1066202540448bcf00c620dc2c9826104ea000402380d30eee096c3c5404796de02dc02380d48663109c47b8b9708090cbe18881bf0a7613bc1978837036a081a197c1bf0a7613bc19781b1179d0cbe2138311037e14ec27782e9005e23dc20283b3090a0dac1e0894686231664174c597017e25aa0dfc1bb0fb6308c0dd87db005e0c443ea87c10a360cbc3ad81bf02ce1ed424583e7022612f43c2865f10ba18e417481cd0aea10fc3cb877105c2041c1998870865f06ec3ed802f06220cbc086869d057624f40dd87db005e1f041888ac5112e1ed2197c7d50a3606ec3ed802f0f820c443b882b9114e05043da82c30d6506fe28d81bb0fb600bc1888ab50eb606fc15b885915521aca0dfcab50eb606ec3ed802f037e1f02188c45b0f8107360868bfd0e2506fe22d80e7062207340df8654839b116c18881cd12750c463b9810d039b0aa434e869f127a16cc29d8167164a0c5420585948377223c29e8bb70b0614ec0dd83110aba0cbc0cfc2b1111a06dc25480350aca13440e581cd052e01ec0cf80e4865f160c3c38af501b21eda188c2910377004c188853d176e14ec0dd8457065e1edc562866113fa22a44ea836f132d0cbe0dd801306222edc1978457091e14f4018890f0d690cbe009831103760f8429e8bb70b061574640848f08ae12f439e865d1432211c0328c0908c22eea188c53d0f8501be3b6874d0eca01bc47e881484a7142451b85f50242094c2288a4f001223c44b441e782fa079a187c30f0c6a) (ReplayFast.packedGroup 6 0x3e6034801b0b2e1f1c0a787810486052c3d182a3084e03e449e81410d32180c5788095080611544a94141884e0bd42b981cd0fee11542658519080223dc2b383670282062c04540f985460bd434e86050ae603e4578416b8856245a0a7c7c1099205aa05bc1a3056e072c0e782250d021aec468895080d3223c03482b70f8215f43414069817e1f0426480690a7600744c58523016d01a63e084c90b0626f43d8876d029e0aec559829103c209f444687eb036e08d41e980f500d109f63c083f504860a8c4b388ab0d4e0dbc3068643093508d62648725111a1fac0db825507a60a740f68234829f13243ab8af5029e1e0213bc541030506060c083a684af0ca441b402584ae0092139c427122d02be21682b9015d09b602684e884c3018c201425d91721d5212dc7bf09ce1e0a12cc429008d08a626488ef146a06ca058c0b10ec9084e29484be841f165c00d420d95ea24d43bc845b005e1db20f5caf9120e04120d8c1b108e9066e0d18849056e25041fe827c81570ce4055418d91961de203ec07d0a620ee20aec21307ba2a1208fc6d30add035e08f80d7041a113206bc18d022e05740ad844501ae28ba0c6c11700d6066c0ae811f05be063412c40d7823e0b64547839303d6035c027420982421142101c7b916b2122c01787c48403006c4de8c3104021aac49e87a714a21f02100c9bd0f621e8422b839e83b712043da4003800617a20dcc2f307f5065e3b583e70ed904e6088807880af03c403c4037806e015a00bc017006e04e20c2c037002e09ca0c1c037002e1bf209bc017006e04da095c017006e04aa0bec017006e28320bdc017006e0c220b0c037002e2a2a0abc017006e2872001c017000504a600b85a2823b005c2d34111802e167a084c017006e1fca07dc017006e1712078c037002e170202dc017006e016a076c0370b51038601b85be814300dc2d24079806e16da014c017006e0422013c7b515ea1d6a012c29b01c20a5a011c4d10651005e3888079002e0a44375401780461c6400b86ff092a005c37f802500521054326862f004e1bbc0788706804f00a400b86ff004e26443798029002e1bfc0118719004a105445486a70e161c1c48c84a8804701e400b86ff00460094014802f0e060f9c245840f0c9a194431785e10e0e03c414886ef0dd60aa445a40798e0e1c2c00b86ff0df6008c012802900f20e0c1af89d301421c642cc84130a461c3a050c70b0052005c37f86fb00460284375807907060d7c4e9851907be00bc2cb870306920f1c02a40b5899232da050c01701ce0284150842f0ad502860738035002e1bfc37d870b0e0e028434086ee81430f7c0118025013603b42eb864714d101e6315864700f1005e00b8706807b01442cc4017814202d438a80170e061bcc01285970e3200f4247822f0ddd02d600b87030de602d4150803d0dde0804305885d10ea04341078af108aa13e437d403d856e02d200bc0b5056e02fc38a802f0e3202d415086ef0402182c00b8001007a063a05ac027004a216405a8703005e063c38c86f701f61bbc08886f3051e183c31780f082231c2c05a870302ae09ec009871481f71c2c42c80b50e06063c37b88970dd61bec04d824501f6009c0118025054a0caa05ac70b112e1bac42c86fb0046009405a86410c8a18bc2f080f10dde026c07682a501f705f437940f18e16008c0148b45070502d622b83e10e16171c1f88b450ddd02860be870a807b02fc38a8025084e216448b82a10de6080412189010c160bd422a8875007901b655a82e7056e068c0ce806d15c901e6204816080eb115c3d040738692080a028c053099e151427781b10786014202ac7bb0466060a029c4cf05b50146267854509de13b40178567116612b44af8511009a16d2023c2070c3900ee12a830c80730c8c1a04037808e0144029803900aa00dc01d865280e30a8c12e4047808e223c050404781421d0402a805300a200ec01b803900e21c7c0328727063a011c03a872e808f01cc023867d111101c63a08071016a1cac2b5807301e20aa4151871b0e4610ac0db872f008e0f7c25f86611152103403c8736816b02842c187410522036438d872f006a2bd405a872281e301c4050807301e21cbc02383df097e198433488a90b6628542068c4701760dbc19182fd0e4503c63a0805500a6014401d8037007201d605f85b880e302843a0807500e201cc15082b705760ac438f871b0e460c8c12183510c46176c30686b10e5e021c078872a81431d043a480a10b2e1d12050c3bd08b601cc39b84c10992197c42e810d050a24c438f407986de126c39d4005860e101c1b3800504ed011e24584950779006e00d80a1008e212407d404782f6006e2b487db01420f0c00d842d0ec6011c3bc82a902ce00d41f68879084e06cc58d85990f1a06a4060820916020474308818503f624f4450404782221f6a00dc7af008e1de403c82b70cbe2174094842f032e1f942d788650ae61e7c170824f031e110c00d87c8832f02fc3e94129808e1de415b87db0b3215f43e94047825210ac02386610d32065c3f285af0219065e3de87af14a21f240c781970fa5011e3d7863f0fa61f6c53387e5032e02840c785230372011c5a741298f5e10bc094865f0fa6217405f8aaa80f31de403c842b0f7a076c3e481b91589076e015811183fa)))) (q (q (ReplayFast.packedGroup 6 0xcf40b382f5097e248c4ee865d0cd211ac2368327094216cc07c40b780aa1d3c3c2802f00a21e045d5845b154d02b63c280550e9e02dc3c6802f00a21e040b380ad0f16007c5d5845b0efa2a9421388490ec902de2c180d90efa007c3c580ad817e1e0a02ac2910f060aec3be801f0f16165c3c68785112e1dfc0c487810a2e0154562405d8806100405180ad06ce133402e407f80fe023e3d3801f184501fe148875b0b2e00bc3e087d908b61f644a9865f10ba04343b88c77099601f60478a8c80e7090c540406d80561d4c3be86ed1445016600484b70842037c07e8403080a0c0431a402180fe0a2200fc01f00420fb4018c0590f950086018806d003e00843c2824302962ad43ad406d8062010c07b405f8cbe2942018c01f0ee1008e12d87b2803f00c41f6802300860084533802f00d2119c02f84c901de007c06e810d029a1d5202fca6700a200c40118043004200bc233811f0d321a74454893d04b60ec2011c0310042299c017806907c215b41f6847f08ce014403686d3006a008c1bb836d0736035411e807d07e60adc42488cf04a2025420d868701260bfc5a5402380da00c4010823d14ce017c2a8854f0012081c212802300da00c4010802f00d21e0c498800102261d6202fc03107da299c028806d0da60084017806907c215b423384ed09e615940da801d01aa081c08f86af07e601cc2ca84250d361a7404a876f0a06017c3a58943127a1a1c1dd81bb05fe0e74260855b02ca05ea036c031006a1a0410c802114ce00bc03483ed0ada0004175887f016e1b3a018ca6700a2119c55a804300da00c40778111102224da018c46700610536287869c8223010c3b580f785ea0532036c467099200c649c811e8043299c036802101ee163c01883ed04bd03de533806d004200c407b402180da299c01081110287216c103411194ce01b410d802082070ddc1158424804301b4533802f00d2119c0a780210ade0b8428c81430b5623440888103129615144ff414388ce299c0a7802f00d20ac40a1414f88ce1a7449e80430975050e0108be705c2095419988d5111501b6036804314ce00bc034814f028505360a68a66829f01b40218a67005e01a41f0846707da15b417084bb0cc2197c0d68639012a10fc0b4810711162f920a6c02f00d2050e2338939004101b603687ca828310ac3f68a7513c901b60b58a6700da0fb4533802f02dd04ce1998255056209bc06d8298824f00c40f34045805613240c7804481030204093810e803f1d343b587651022192400f4045808a04cc5c289d2816f0c5c12582bf08ae0a0c1f683e1006a044c13786b9016e0cf43a682e3109a02740a680bf00660c9452480c704f218fc0a1848d0c4211bc0a0414d862e0afc1ed80e714920ab4351820e82270c5c22b83ed006a0a9c3908033029a044c503826f017e02dc3b5414d854e0c5c390803308ae254c32e884715f2165c3e9414182f60d2a08cc45f06ca0e1c1d240d382a6237a02ac6610cba22a442389970cb21b2a019c0330b31012e1cb851280671f44019804b00b21dda025c04b156a1d84017806900661eb41a4820a80971f643dd802f00d200cc3d6834900a203bc56286610c7e23cc1af804a80671f64019829109920462019c29101a6216421382b1056e00cc25f82c70912115441b8403015e29c4264805107820152019c859056e1ddc158878b0522034c33485b30c621e7432d803280ab0a4426f81990282109c02a814d074d05063ec8119805e04640344033852200bc03487d90992012c1b380330782137c02a842702331eec58883e7036e046202ac199099215ac0e18b1109de126c2c78257106100ce3ec84c90066013c28c828680971f6426481bf0c02012c019c01d005e01a43bb87d900660d243d683e100aa2ad406a82e480ab00bc03483e104661eec25d873d0cc21d8431f88f306fe0152019c141005e00cc148803501a6053c11987bb04260f9c11b88ef0231053e264802f084e15540458566828300bc5a481b10522109c14985548267011415a4043808603ca088c1690666222c0998866808709ec02189cf01df066c02c4043891209ec4de80f7014e0144077801d0d1a146c17a81cd0d321a6c301860d0ce20a8c0218af1048620fc0a084fb09fe04b426284c703e60a2c0ca807f022217b20a0c19101de09ec00e80690ada0e2421b838b0876130c26389cf1126137c1e083b5009e07c40ca85ed022201fc0b040f982f60d4a07bc2b1162606dc48b81b3006a10b407a825f0b220a72079c0e70f69029602280a481df1edc073c4950916006c017806880f7070403d40af830223da038c597137901a63df803380661db403480af006a01c415b819d0d5101c6019876d033601a6019876d00b309bc0d18849016e00d407b8058806700cc3ab8069156a1ec2034c0e700d2006c2cb87c705ea053c3c080710d32180c02081910c7e102412180ef0f46078447985fb06be0852077c03305221d5a073c0330eae01a400d859701e501c6019875700d2006c2cb87c705ea03cc2b94033829e1e04034801b0b2e1f1c17a86d101ce059c07c87b1084601c418f8321006615cc17c82fb08d602840ab8109097e0dcc33088a9152100ce034801b02ce090c15185970f8e0bd434c869f0bb6180c30685b301de01041458353006606440d482370391) (q (ReplayFast.packedGroup 6 0x19400680550b2e006c059890f042d009e007818f00e1009608b833f0dc61b9c2b38565019d003e01c800f0a76009419f803b022e0b6c08a81210236142c0fc82d7004e1154170801b137a012c23d89250065012e5768484804f003c19f803b023607e400d82db099e00e40068055023e009a01dc00f004a00ea01cc00f004a0cfc01c8115007500e619f800f004a00e402780db011200ee08b891305b500e619f802503c600e402588f68073009401c8117151d00e601280390606078c026833f059e0164242403983c6045c16b400f822e0094299885f01460b64035800f04c210041b5892f004a14cc2b384cf001a01ac08f803b001e02bc1be8403179e192c42f840106d60ebc051850d00ce07a42cb84b102da0f5c0af8008801f0094299806b023e028c16c803b001a159c2678c6110be07a401a800f00ca1aec34481c8801f009429980a3001e02b4049400f884e00cc02180250a6600ec0338069001a01ac08f80bb01c6056c2ca801b001a015401c800f022622ba035c02501460b6417085330076019c03481e903c6115409e880d009e00cc0358009014e024c06d80bb019608740218595003603f42b940a7807600940f1880d014602b2035c0250a6600ec0f1880d01460b6409e804f001a01ac05380ad861609d2053c0ff0125028e01d800d004a14cc2b384cf18c2217c0f481e3022a0224168804f0d0e1a2405383b3080a10b405140a7804a14cc2b384cf001a022401d81e310be0b44343868903d2318408f8403014700d42b48bfa80cf07a40f180d703f62b0c00483cd041100ee01285330076045c02cc12105bd00ee01285330076012e08b808905bd00ee025803b076e0eac289403b804a012c36f803a8097101c32d8ac880770b6c012804f0aca132c4cd848500b10096006802505a60b540aa833f0242022408a885f014e016401d85970dce11ec033804a8077009416a833f05a6022442f800d02aa029c02c8115024200ec2428391155a144a02ccac9080d00ee006802505aa0b4c19f8121011204540aa80a70066159c267885f0596015401d801b00b2144c28c8aad009e084413f87710a3e033202cc3970d7e0eac2034025867e009201dc337066a0022012c03b004a01a418a800d022e0b6c26780ad0a1a0b7402c810d006624bc1cb83cd0145043617082db099e003402a859715da15fc00d83a9023e2dac203833d0d4e0254058860315dd016608b82db015a143416e805915da15fc1d48a9280b3109c08b82db015a143416e803b004a01644978335040e257c20f40ad85b6133c08b803b004a01a418a800d015a165c01985930147116c0198055021a02545e780a301d220dc3b5868d032e08343a6410d8066015404980bb12ea1dc2056c13505b6045c006806700b22cb440680ad001205645ce864b0dce155c1648512815b08b431a86e30a2501660068067022e00ec0128315006604cc056842712da0162056c0690036010c056845b021a02c2099c117001a028c08f809304da05640998452826b0b6c267800d014e0cdc5e440ff81b6038c21685d5023d036e21385c28077093c006833f12620c2c04981590076029c06d82c90d0d036e3168513155a0bfa053c1f9142d00ee286862d05fe0eac1d48406804b00bc19f80a70b31003601d800d005e00945cc8252804b0184006c255004a0ccc15884d306aa0a6406d8a99001a012409a844881b701a409c8033004a0ccc12a82b1053202ec1aa80db17be30e4021888b05c2116c2b9869901fe1a7209cc597004904ce09e8312804b00ec533803300ca04cc0468024823f10b40c3408d85220232012c133004a299c0198069003600ec12a8917084e10b44de8139023e11542bf880d03c6266c16e8315020e2dac35286ab0c7224f421f83e70761047e01d8a670066095401281330272159c08f85570b02192c1df8406823f00ec48b8a67006604cc2b4842d006a0194269811e82730954313413384aa00ec42f85670992006c13989bd14d60a4409d4025835e00ec5338033010e0ac40e2802481b70cfc06d41138d4e1aac07fc8a9127a05dc1d840fd8d321a74454893d043e0ec2067c505022a0b7201dc18f0562134c089806501fe00ec2cb80fd019e02fc55a8035023e155c2c080490bba2bea08fc3030d762bea088c45700d1033e08980ff0076165c0c780fd122e019426982b104aa10bc08882990f96033c2658b5b09b9044612a80f516360a544cd823f0cfe2bea01dc2b1031e01a412a803b024e06dc52d86e10aee0c5405d801b068204443d041138066007c3d28033003e063c03482b104aa044c1a485730d3222a444780dd066604cc14c8b070f41044e00f82e105ea110c3b440fd803603f405f89bd14d61e9c347806881fb1e9400d80fd00d104460888127003a01a44de87b30d1e1b2a088c25509921c9207ec01d091e115c48840f982c60c9c1a640f780021e6a06fc3170c6228ac47f40dd80361f8a06ac38b070e04e2003c191000d020e1798268800b101c002836709b63112010c083004102de261812e80d301a43e240ad8d321a4c30688470b122622053c473022e068202dc05b065901563c280ad014e01543a7877f016e1e2c0b384bf0cba211c2cb878d11b61c043c38053000102de3c1801f0efa1e140cd876500aa02b43bf80a7016e1e343b2874f0d82) (ReplayFast.packedGroup 6 0x102401d806900560034000801d00aa0a8c1718317001621fc063845b03de09e4305862101d222642a1816305ee05c40968195024617b42e78a56807700bc05f85988063002c00e8055001a000418b8087156a0364019874d005e01a45f2845b08f9008e00e8055001600340008031010e2ad401980d9067a008c3a64031803a0154151800d00020c5c213800b10fe021c01980c714120374017806908b600ec074401d803a012c0a08031003e00cc00e804b0b2e00f2025c127003900c600e8031024e1e9a018c273003900ae0438032803b00c400e87a700620074015806908ae003400080f3011e1a8c00d401d80a200c40068001009e0074030804b01b90076018804f0f42039c028801d0062013c2cc825f00ce1e92027c0310016007c0198065004a245c12f806700f603d44eb804e80cf245c0db82b3099208d44e380f501a206aa032c0311965018665887a080a300c40058769003e00cc2cb800b0d1a1dac0188769001a000400d831d0e1a11c4353836f1152285405d8771009f0ac417e404b801a000401780690b2e00cc0218a4a8063012c00580310ee1012e1488035009500c61488035009603cc018801d01b9012e158800b04520232018c00d00021ed43ad8bbf195d00760068001005e01a42cb8a4b0065002e0058031027e0adc00e885900161e9c005801d004a00f606c804e803b0074005803d001a006c025804d808626fc0098032807b00f415b801d001600bc03485970066010c22d804d033a2dbc58b865f121a1d6a01ec0510066165c01e405180160154006805100010166017806880a31d6c56587b4807300cc01c801f0d85013e0158069001a000400d804f091e115c3a9831d11b9013e01580690036123c006890f17c5013600f800d0002219434e893d0ea6059c02184bc809704ec5f1403d801a006c005844716d61a9c30681da803b0074265800b00f900763e5800b801607f400e400b80162ad401e81fd002601a4005804b001a00040f3859700aa006c3fc848f0d5624f425f84bb02ce115c3a9404b8016021c01e400b8016012c05a87b2809700f42cb801b00160a440d8804b137e018426781a6809700d4006800104ba197442386f90b16015429d80e4807b002c019801f007a1e840cd87b2807b00cc00f800d0002229c09382b710b216643a98bd10d8600bc3908068807300cc00f800d00022f440f24023805e07bc034400b801a0004011803900d2002c019834905862192005c0390b2e006c0118409001a002c073800103c2015405b89c88017165c1268813003600e4034801d09aa002a011c023007307f403040238336012c02a800d0522102400080230b2e006c01c863c804700f4011404b8046133c1488409037a069a011c291004602ec428802300aa03043ac8049899204ba011c06901ce05dc32488a910ba1984353801d0a721b2c06e8597131e00ca007c0c7004d0036011800d001e0372012c01f004d003e03f87ca801b008c0068025001e01542c188910066004c100802500461ed40068055112200cc024802500460c8c5b586a70c1a1a5401182910eb5012603280230ee100ee04a8330804b009401187ca804b009401180bf0066007c3d340258db2009408b8427001e00ec5e784030096012409e83f6809700ec5e7804b084e021c2aa404b807631945e78035084e100c2028025022e008c007800d044605742b38231044e13640e4403b884e008c1b4402580461b645ef83a680470094007802300ca21240cd8033084e1b4c030804300d22c5c22d8936804700ec2cc8025004600ec0198291001a0cf40078055005e01a410c86d3130e1a6434e8603127a012c198809515e1012e22d86548047003c0308219004a0a4401d800f001a00cc03486d3130e008c34c403b804a0a44006833d001e01540098087003a165c00d819f0d4e18340588243020a06a401d84c90936271c1bc403b801a165c00d800f003a004c0cf80398d4e008e4548022804b009400f80330b2e006c012818f001e007400680550646161c34b8068804b063c034800f001a0154012803300ca00743b48243054600e400d81eb03521e9405f849b03c21e841b788aa80730094013c5970065009601287690ada003c3d4818f00d22ff434e893d06922b144a987a1156a1d4a012c0ef0f49003e0128033003e003c01380510f4d00863b482a30a5606e401089af013e172c06440278b3200960078025092600ec00780270b2e006c0068039067e0194170830505b6133c026804b18610136632804c80971a9431c818f00d20034025810714e601b43b4404d88562d4a025c1170172024c05d800d00aa08bc0bf403b841e003c0c7848f00d100e60138409004a0194007818f00d2003402a84550b020b841828aed0b2e0e7400d8323007216242c3853b07d2133c2b382cd147d00e635685b30d4e1834301832308ba115c36487690a56090c15181f7106a09a407c80a10ba2295a013c02500ca003c0c7800d004e00e422a858105c2165c034807500aa078400d88af0d4e22a430684110186031400c86ad0b66180c22b876900820a8c2f98b0902e6004409b40398b2e00e4013800f031e0784034800d00aa0afc00d8243054622bc11785f312121a9c352801902f2180c31c843f087a02140a2835d023a179c0408083021d00e6013800f031e))) (q (ReplayFast.packedGroup 6 0xf84012801f098a131c001c011002e000a00fc5eb0ce2005627e82770a0100261f08249048e098c06a83f313860112003c2bf00b218e4336801514e6131c2448c2109f900060058059000a006c1f08025007a006400f80010486115c004803f01ee0b8c18b884d000e1a2c30586210cbe234c098804f0696081407d80f10476174c01a848b14ad001e0058059000a006c1f0800f007a0064425887507e2001c020403f80a20026005803d00320164002801b07c2007c121800108ae00fc0128023001203dc1718317109a1a2c04c80290c16188432f8131009e0d2c10280fb01e208ec2e98035091603243f7402985c6115c1f0884b0c2e18e402982c103aa07640eb8029091a05f2004c00b007a006402c80050036007c000800f057e002201dc0d5006e00ec1b183e3008718fc2e4403b814203b408485e90a82043c27d8637088100de0118031005608e42a0855a802b0f8442583f307e20f9431c804d07c60052004c02307c2090c22b8025006e213404d8099001213142638011025200ec305865f037608140238409000500ee1f0884b10ea0fc4020835f0322224a001c457004a007401780028013090c1f08457004600dc4268099006200942f585fb0ac6010c33886230cc2181c0dd8205008207dc0f98193063e00240c2403787c2090c22b803f004a0bc402184c5098e00dc204804d0bb2182c310865f0376081401d804907ca18ec32286290c0e09ac02a8387098211041a180850511015607081a4809b0f84425863907ca0fcc08e80d50bce051a01bc3e1004a00740178037037624b424b403788ae000e02f884b006e0f94001404387c2090c22b803f004a17ec2fe85630a0e195c330884f12e206ec10283e507e6010c20480470bca02841c38146809304a4023402d801e002c291802c808f174408480c900e500ee0b3805517da04a401d84be8087115c562801c807f0274179884c800f0d7c003403d80220124007403b891a00f201bc3e1109618e41f9808114e500d64f889e900f100861f0846316c100261c5802a800b0014007800b0012196c008805901ee132c29180190a8a010c28884310792062c00f8035011610a452a804703be2032004c011000a006402b80f700160164011800f00120084218801f007600d618b82e3009a004a010c02f09920164016805c8013001402b8023001e002c030800b001e0f242188005006e00fc10385dd04b2153c01a80210012148458d8329020101862648567005e132402c80a900bb007400c80f705c60094000801f062e2c440d4891f0c3618444b8823b047224f416284590071015e02b80108087132c021403f8a5e2034430803713aa081c01f89a90b2a192c04881511679015e10c800e80ab025c05e80ea80a7042c18d404f863229b201cc039098212fc22e804e80a3014c008404f814200f200bc255002d009e1508001004e15da025c38b071200aa022c5610881010e092854509490016002800e807b1244084403b8852010c406805c806f154430f4005800a12d403140318022003c01d80dd0a3200b40184017806e005a016c045095206dc3f5854f106202ac054802d053d00c6018800f007a007c00082190a32006426480f7062e137c0c8804a809b059c51c847d01be189421c8af680970b8c2ac8b14808b133448e404389920a1a01ec00f04820f24008403b8b06002a01cc16502c6015a01bc0ab0a9e050c08140318a3200c4007401782862a0c2ca891b03ba002200ac015002d001618380048067147408c403189922a32000c00107f100be00082028057000401b4027800201da012c0010db9008e00087dc8043000415e401f80021e2200ec0010f71006e00087aa803300043ba401380021d7a008c0010fad003e00087ce801b00042ce400b8b360006010801101ba002c00085970066007c14887a08003002c010800d0002007400880dd00260b8c02a83170eaa003c4d7400b803a0154009800d0002006430683170d2a002c3ad800b00220374148808e80170034000801d00aa0c5c00982a3003218344dd81a900220374017806907ce039c454800b10fe200a00cc00d0002004406e802f00d2004c17186991086009a008c019003a015400982a3001a000417183170042002c43f87b316ba1b5431e80d312121a9c35286ad018a030c45486170b660b040088175026d006600e8055001a000400d86f900321a9a00dc0210b06010c4de804d0066008c0224019803a015400982a30016003443f860d020a06a4301801900020b8c18b80210df209c4356801b0b660a3200cc01d00aa004c151800d00020b8c18b800b10fe039c31e80d30d4a00644848617058205d431e86ad0b660a8c17180110d4e22a406980c3018a04da00dc00d00020aec0e381911015004e010801d00aa002c00680010d1a00941a2876f05221da400f80330b2e07b400d801302221a8a012c01d00aa002c010876b0d1a0034000831710fe1dbc012801b031a02c448486a7052206a44548769148619ec3b84025801600843b5800d003a21fc017806f052200943b44023801a0294009400f801e1882010c00d0016008c015802100662ad405f8c968043007402a801b001a000422380230812002c43f801f17ca1da436482a3018e04ac30586210d4a0524010402b804600740178597156a00e2011c0310046) (q (ReplayFast.packedGroup 4 0xb8c12280251096185c33685bd07ca0b040c9831900960612009c1bb00a6185432e4007801600f400c800301ee0b8c011803100b2001400d800108ae009400780070c42197c102803f0012013c00984c703b200e400a882b0065002600c82a90011004e22b820505c609141f08025109a013c04c818302fa00ac01a8038800f091402c845707c20094425863900420f940148319030600bc21e4003801601640118031000a006c000845705060f84007803d0032160c15f8007002e1884324865f03760814009801f04760d2c02d822103a6007401384c7057e0164011803107c2009c2628002804f2ea427e401d8abe13f433786750c7e09940ff40138666095400c805905420aa414c8013157a02ec0bb801c803f009c002800b00b200f400c801b00020afc00780170cf2197c0dd8457040a001c01f8041004600c41f08025098e007c2fc817115f9009e002800b00b200f400c801b00020afc00780170cf2197c0dd8457040a001c01f804107c200dc04c8027109900de0118037098a00ea020c55f0492091c01d403f93e200be0178431002100ee011803108ae0f84012803a806b0d8c02140178036016442585c70013004c1578010800f0164011803108ae009417082f305e2222c0fa810703a2001c32f81bb00120afc02c80230062) (ReplayFast.packedGroup 2 0x340008003005a0042001c00b00b2001400d800108ae0f84012800f007a00640188023000603dc12282e30026001c11d81d5002a188432f8009040a213402781090132005c09481930b76099a00bc059004600c4262838b1752140200ac1d50476))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h44 h48 h52 h56 h58 h59 h61 h84 h97 h100 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u70 Z1086 70),(R (R Z2164 u105 105) u122 122),Z3564⟩,⟨(R u1 Z373 1),(R Z1321 u122 122),(R Z2377 u112 112),Z3835⟩,⟨Z577,Z1514,(R Z2725 u61 61),Z3960⟩,⟨(R u65 Z826 65),(R u52 (R u36 Z1809 36) 52),(R (R Z3209 u122 122) u125 125),Z4068⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1130 7),(R (R Z2219 u105 105) u123 123),Z3615⟩,⟨Z450,Z1375,Z2399,Z3880⟩,⟨Z625,(R u32 Z1540 32),(R u56 Z2768 56),Z3984⟩,⟨(R u84 Z884 84),(R u6 Z1924 6),Z3318,Z4113⟩⟩,⟨⟨(R u70 Z272 70),Z1216,(R Z2301 u61 61),Z3712⟩,⟨Z484,(R Z1450 u61 61),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3909⟩,⟨(R u7 Z694 7),(R Z1585 u96 96),(R u56 Z2810 56),(R Z4009 u60 60)⟩,⟨Z950,(R u7 Z1977 7),Z3382,(R Z4134 u51 51)⟩⟩,⟨⟨(R u71 Z303 71),Z1269,Z2335,Z3760⟩,⟨Z522,Z1481,(R (R Z2591 u116 116) u122 122),Z3935⟩,⟨Z739,(R u36 Z1695 36),(R u57 Z2928 57),Z4030⟩,⟨Z1035,(R u57 Z2070 57),Z3439,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u70 Z1095 70),Z2170,Z3572⟩,⟨(R u65 Z399 65),(R Z1345 u59 59),Z2382,Z3841⟩,⟨Z590,Z1526,Z2738,(R Z3966 u50 50)⟩,⟨(R u65 Z834 65),Z1866,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4074 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1146 71),Z2253,Z3620⟩,⟨Z457,(R u32 Z1387 32),Z2422,Z3884⟩,⟨(R u6 Z642 6),Z1547,Z2787,Z3988⟩,⟨Z898,(R u70 Z1938 70),Z3323,Z4118⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1226 57),Z2317,Z3718⟩,⟨Z496,Z1456,(R u121 Z2516 121),Z3917⟩,⟨(R u7 Z704 7),(R u32 Z1604 32),Z2845,Z4013⟩,⟨(R (R u84 Z1000 84) u116 116),(R u71 Z1991 71),Z3388,Z4139⟩⟩,⟨⟨(R u71 Z311 71),(R Z1292 u58 58),(R u48 Z2342 48),Z3764⟩,⟨Z528,(R u32 Z1485 32),Z2636,Z3942⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1741 u97 97) u100 100),(R u128 Z3097 128),Z4052⟩,⟨Z1045,(R u57 Z2078 57),Z3446,Z1045⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1102 70),(R (R Z2193 u44 44) u59 59),Z3578⟩,⟨(R u65 Z411 65),Z1354,(R u48 Z2386 48),Z3868⟩,⟨(R Z602 u5 5),(R Z1531 u96 96),(R Z2748 u125 125),(R Z3973 u60 60)⟩,⟨Z845,Z1881,(R u128 Z3246 128),Z4080⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1153 71),(R (R Z2274 u100 100) u112 112),Z3661⟩,⟨Z466,(R u84 Z1410 84),(R Z2429 u112 112),Z3897⟩,⟨(R u6 Z653 6),Z1572,(R Z2800 u120 120),Z3996⟩,⟨(R u84 Z928 84),(R u70 Z1946 70),Z3337,Z4123⟩⟩,⟨⟨(R u7 Z285 7),(R u121 Z1251 121),(R (R Z2327 u105 105) u125 125),Z3724⟩,⟨Z506,Z1462,(R u121 Z2529 121),Z3921⟩,⟨(R u71 Z720 71),(R (R u32 Z1612 32) u64 64),Z2850,Z4018⟩,⟨Z1004,(R u71 Z2002 71),Z3424,(R Z4151 u50 50)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1298,Z2360,Z3806⟩,⟨(R Z553 u44 44),(R u32 Z1492 32),(R (R Z2644 u116 116) u123 123),Z3948⟩,⟨(R u1 Z798 1),(R u36 Z1748 36),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4057 u51 51)⟩,⟨Z1057,(R (R Z2138 u44 44) u58 58),Z3498,Z1057⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1120 7),Z2203,Z3593⟩,⟨Z431,(R Z1371 u123 123),(R u48 Z2390 48),Z3876⟩,⟨Z616,(R u32 Z1536 32),Z2753,Z3977⟩,⟨(R u84 Z875 84),(R (R Z1901 u69 69) u97 97),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z4085⟩⟩,⟨⟨(R u6 Z256 6),(R u56 (R u32 Z1172 32) 56),Z2280,Z3688⟩,⟨Z473,Z1417,(R Z2433 u112 112),Z3903⟩,⟨(R u70 Z676 70),Z1578,(R Z2805 u120 120),(R Z4002 u50 50)⟩,⟨Z935,Z1952,Z3373,(R Z4129 u60 60)⟩⟩,⟨⟨(R u7 Z296 7),(R u121 Z1258 121),(R u48 Z2331 48),Z3739⟩,⟨Z513,(R Z1477 u125 125),Z2577,(R Z3927 u51 51)⟩,⟨(R u71 Z729 71),(R u1 Z1650 1),(R u56 (R u52 Z2872 52) 56),(R Z4025 u50 50)⟩,⟨Z1022,(R (R Z2061 u112 112) u120 120),Z3433,(R Z4156 u51 51)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1317 u122 122),Z2365,Z3827⟩,⟨Z569,Z1499,Z2707,Z3952⟩,⟨(R u1 Z808 1),(R (R Z1794 u97 97) u100 100),(R (R Z3184 u58 58) u64 64),Z4062⟩,⟨(R u6 Z1071 6),Z2154,Z3528,(R u6 Z1071 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u70 Z1089 70),(R (R Z2166 u105 105) u122 122),Z3566⟩,⟨(R u1 Z376 1),Z1322,(R Z2378 u112 112),Z3837⟩,⟨Z578,Z1516,Z2729,Z3961⟩,⟨(R u65 Z828 65),(R (R (R u36 Z1821 36) u40 40) u44 44),Z3211,(R Z4070 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1139 71),(R (R Z2220 u105 105) u123 123),Z3616⟩,⟨Z451,(R u32 Z1376 32),Z2419,Z3881⟩,⟨(R Z627 u69 69),(R u32 Z1541 32),Z2784,Z3985⟩,⟨(R u84 Z886 84),(R u6 Z1925 6),Z3319,Z4114⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1220 57),Z2304,Z3713⟩,⟨Z490,(R Z1451 u61 61),Z2488,Z3910⟩,⟨(R u7 Z695 7),(R u32 Z1590 32),(R u56 Z2814 56),(R Z4010 u60 60)⟩,⟨(R u84 Z979 84),(R u7 Z1978 7),Z3384,Z4135⟩⟩,⟨⟨(R u71 Z308 71),Z1275,Z2336,Z3761⟩,⟨Z525,(R u32 Z1482 32),(R Z2592 u122 122),Z3936⟩,⟨(R u48 (R u32 Z749 32) 48),Z1698,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4031⟩,⟨Z1039,(R u57 Z2072 57),Z3441,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1097 70),Z2188,Z3574⟩,⟨(R u65 Z402 65),(R Z1346 u59 59),(R u48 Z2383 48),Z3854⟩,⟨Z596,(R Z1528 u96 96),Z2739,(R Z3967 u51 51)⟩,⟨(R u65 Z835 65),Z1869,(R (R Z3235 u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1148 71),Z2259,Z3652⟩,⟨Z459,(R u84 Z1403 84),Z2424,Z3885⟩,⟨(R u6 Z644 6),Z1553,Z2788,Z3993⟩,⟨Z909,(R u70 Z1940 70),Z3331,(R Z4120 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1229 57),(R (R Z2323 u105 105) u125 125),Z3719⟩,⟨Z501,Z1457,(R u121 Z2519 121),Z3918⟩,⟨(R u7 Z706 7),(R (R u32 Z1609 32) u64 64),Z2846,Z4014⟩,⟨(R (R u84 Z1001 84) u116 116),(R u71 Z1997 71),Z3413,(R (R Z4147 u50 50) u51 51)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1293 u58 58),(R u48 Z2343 48),Z3801⟩,⟨(R Z550 u44 44),Z1486,Z2639,Z3943⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1742 u97 97) u100 100),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4053⟩,⟨Z1048,(R u57 Z2080 57),Z3467,Z1048⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1103 70),(R (R Z2194 u44 44) u59 59),Z3579⟩,⟨(R Z417 u105 105),Z1362,(R u48 Z2387 48),Z3873⟩,⟨Z610,(R Z1533 u96 96),(R Z2750 u125 125),(R Z3974 u60 60)⟩,⟨Z850,Z1886,(R u128 Z3247 128),Z4081⟩⟩,⟨⟨Z141,(R u71 Z1155 71),(R (R Z2275 u100 100) u112 112),Z3666⟩,⟨Z468,Z1411,(R Z2430 u112 112),Z3898⟩,⟨(R u70 Z664 70),Z1573,(R Z2801 u120 120),Z3997⟩,⟨(R u84 Z929 84),(R u70 Z1949 70),Z3339,(R Z4125 u50 50)⟩⟩,⟨⟨(R u7 Z286 7),(R u121 Z1252 121),(R (R Z2328 u105 105) u125 125),Z3733⟩,⟨Z507,Z1466,(R u121 Z2532 121),Z3922⟩,⟨(R u71 Z723 71),(R (R u32 Z1613 32) u64 64),(R Z2855 u120 120),Z4021⟩,⟨Z1008,(R u71 Z2003 71),Z3425,(R Z4152 u50 50)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1301,Z2361,Z3808⟩,⟨Z556,(R u32 Z1493 32),(R (R Z2645 u116 116) u123 123),Z3949⟩,⟨(R u1 Z802 1),(R u36 Z1751 36),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4058⟩,⟨(R u6 Z1063 6),(R (R Z2140 u44 44) u58 58),Z3500,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1122 7),Z2205,Z3596⟩,⟨Z437,(R Z1372 u123 123),(R u48 Z2392 48),Z3877⟩,⟨Z618,(R u32 Z1537 32),(R u56 Z2755 56),Z3979⟩,⟨Z878,(R (R Z1904 u69 69) u97 97),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R Z4087 u60 60)⟩⟩,⟨⟨(R u6 Z257 6),(R u56 (R u32 Z1178 32) 56),Z2287,Z3707⟩,⟨Z474,(R u84 Z1421 84),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3904⟩,⟨(R u70 Z677 70),Z1579,Z2806,(R Z4003 u51 51)⟩,⟨Z937,Z1958,Z3375,Z4130⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z1260 121),(R u48 Z2332 48),Z3756⟩,⟨Z516,(R Z1478 u125 125),Z2586,(R Z3928 u51 51)⟩,⟨(R u71 Z730 71),(R u1 Z1656 1),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R Z4026 u51 51)⟩,⟨(R Z1027 u5 5),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3434,(R Z4157 u51 51)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1318 u122 122),Z2372,Z3829⟩,⟨Z571,Z1500,(R Z2721 u61 61),Z3957⟩,⟨(R u1 Z811 1),(R (R Z1795 u97 97) u100 100),(R u128 Z3198 128),Z4063⟩,⟨(R u6 Z1073 6),Z2156,Z3530,(R u6 Z1073 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u70 Z1091 70),(R (R Z2167 u105 105) u122 122),Z3569⟩,⟨(R u1 Z379 1),Z1343,(R Z2379 u112 112),Z3839⟩,⟨Z579,Z1517,Z2733,Z3962⟩,⟨(R u65 Z830 65),Z1852,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4071 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1142 71),(R (R Z2222 u105 105) u123 123),Z3618⟩,⟨Z453,Z1378,Z2420,Z3882⟩,⟨(R Z628 u69 69),(R u32 Z1543 32),Z2785,Z3986⟩,⟨Z889,(R Z1926 u40 40),Z3320,(R Z4116 u50 50)⟩⟩,⟨⟨(R u70 Z274 70),(R u57 Z1223 57),Z2306,Z3715⟩,⟨Z493,(R Z1453 u61 61),(R u57 Z2505 57),Z3911⟩,⟨(R u7 Z697 7),(R u32 Z1593 32),Z2843,Z4011⟩,⟨(R u84 Z998 84),(R Z1979 u40 40),Z3385,(R Z4137 u60 60)⟩⟩,⟨⟨(R u71 Z309 71),Z1277,(R u48 Z2340 48),Z3762⟩,⟨Z526,(R u32 Z1483 32),(R (R Z2593 u116 116) u122 122),Z3937⟩,⟨(R u48 (R u32 Z755 32) 48),(R u36 Z1704 36),(R u121 Z2943 121),Z4048⟩,⟨Z1041,(R u57 Z2074 57),Z3443,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1099 70),(R (R Z2191 u44 44) u59 59),Z3575⟩,⟨(R u65 Z405 65),(R Z1347 u59 59),(R u48 Z2384 48),Z3861⟩,⟨Z599,(R Z1529 u96 96),Z2745,(R Z3968 u51 51)⟩,⟨(R u65 Z837 65),(R Z1875 u5 5),(R (R Z3236 u59 59) u64 64),Z4076⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1150 71),Z2265,Z3653⟩,⟨Z460,Z1405,Z2425,Z3886⟩,⟨(R u6 Z648 6),Z1560,Z2796,Z3994⟩,⟨(R (R Z921 u20 20) u51 51),(R u70 Z1941 70),Z3333,Z4121⟩⟩,⟨⟨(R u70 Z279 70),(R u121 Z1246 121),(R (R Z2325 u105 105) u125 125),Z3721⟩,⟨Z503,Z1459,(R u121 Z2523 121),Z3919⟩,⟨Z709,(R (R u32 Z1610 32) u64 64),Z2847,Z4016⟩,⟨(R (R u84 Z1002 84) u116 116),(R u71 Z1999 71),Z3415,(R Z4148 u50 50)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1294 u58 58),(R u48 Z2345 48),Z3803⟩,⟨(R Z551 u44 44),Z1488,(R (R Z2641 u116 116) u123 123),Z3944⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z1743 u97 97) u100 100),Z3158,Z4054⟩,⟨(R Z1051 u69 69),Z2117,Z3488,(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1110,(R (R Z2195 u44 44) u59 59),Z3589⟩,⟨Z421,Z1365,(R u48 Z2388 48),Z3874⟩,⟨Z612,Z1534,(R Z2751 u125 125),Z3975⟩,⟨(R (R Z868 u20 20) u50 50),Z1892,(R (R Z3263 u123 123) u125 125),(R Z4083 u50 50)⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1156 71),Z2276,Z3671⟩,⟨Z469,(R u84 Z1415 84),(R Z2431 u112 112),Z3901⟩,⟨(R u70 Z667 70),Z1575,(R Z2802 u120 120),Z3998⟩,⟨(R u84 Z931 84),(R u70 Z1950 70),Z3341,(R Z4126 u51 51)⟩⟩,⟨⟨(R u7 Z287 7),(R u121 Z1255 121),Z2329,Z3735⟩,⟨Z510,Z1468,(R Z2537 u97 97),(R Z3925 u50 50)⟩,⟨(R u71 Z726 71),(R u1 Z1644 1),(R Z2856 u120 120),Z4022⟩,⟨Z1013,(R u71 Z2004 71),Z3427,(R Z4153 u51 51)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1307,Z2362,Z3809⟩,⟨Z562,(R u32 Z1494 32),(R Z2646 u123 123),Z3950⟩,⟨(R u1 Z804 1),Z1757,(R (R Z3182 u61 61) u64 64),(R Z4060 u60 60)⟩,⟨(R u6 Z1067 6),(R (R Z2141 u44 44) u58 58),Z3505,(R u6 Z1067 6)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1126 7),Z2214,Z3611⟩,⟨Z440,(R Z1373 u123 123),Z2393,Z3878⟩,⟨Z619,(R u32 Z1538 32),(R u56 Z2756 56),Z3980⟩,⟨Z880,Z1905,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z4088⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u84 Z1190 84),(R Z2297 u61 61),Z3708⟩,⟨Z477,(R Z1424 u96 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3907⟩,⟨(R u70 Z679 70),(R Z1581 u96 96),(R u56 Z2808 56),(R Z4004 u51 51)⟩,⟨Z939,(R u7 Z1973 7),Z3376,Z4131⟩⟩,⟨⟨(R u71 Z301 71),(R u121 Z1261 121),(R u48 Z2333 48),Z3758⟩,⟨Z519,(R Z1479 u125 125),(R (R Z2588 u116 116) u122 122),(R Z3933 u60 60)⟩,⟨(R u71 Z732 71),(R u1 Z1659 1),(R u57 Z2926 57),Z4027⟩,⟨Z1032,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3436,(R Z4159 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1319 u122 122),Z2374,Z3830⟩,⟨Z574,Z1512,(R Z2722 u61 61),Z3958⟩,⟨(R u65 Z821 65),(R (R Z1796 u97 97) u100 100),(R u128 Z3199 128),Z4066⟩,⟨(R u6 Z1077 6),Z2158,Z3534,(R u6 Z1077 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u70 Z1093 70),(R (R Z2168 u105 105) u122 122),Z3570⟩,⟨(R u65 Z396 65),(R Z1344 u59 59),(R Z2381 u112 112),Z3840⟩,⟨Z580,Z1525,Z2736,(R Z3965 u50 50)⟩,⟨(R u65 Z832 65),Z1860,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1144 71),Z2252,Z3619⟩,⟨Z454,(R u32 Z1381 32),Z2421,Z3883⟩,⟨(R u6 Z638 6),(R u32 Z1544 32),Z2786,Z3987⟩,⟨Z896,(R u70 Z1935 70),Z3321,(R Z4117 u51 51)⟩⟩,⟨⟨(R u70 Z275 70),(R u57 Z1225 57),Z2311,Z3716⟩,⟨Z495,(R Z1454 u61 61),(R u57 Z2506 57),Z3912⟩,⟨(R u7 Z701 7),(R u32 Z1601 32),Z2844,Z4012⟩,⟨(R (R u84 Z999 84) u116 116),(R u71 Z1988 71),Z3386,Z4138⟩⟩,⟨⟨(R u71 Z310 71),(R Z1291 u58 58),(R u48 Z2341 48),Z3763⟩,⟨Z527,(R u32 Z1484 32),Z2632,Z3938⟩,⟨(R u48 (R u32 Z758 32) 48),Z1736,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4049⟩,⟨Z1043,(R u57 Z2076 57),Z3445,Z1043⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u70 Z1100 70),(R Z2192 u44 44),Z3577⟩,⟨(R u65 Z408 65),(R Z1348 u59 59),(R u48 Z2385 48),Z3866⟩,⟨(R Z601 u5 5),(R Z1530 u96 96),(R Z2747 u125 125),Z3969⟩,⟨Z840,Z1880,(R u128 Z3245 128),Z4079⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1152 71),(R (R Z2271 u100 100) u112 112),Z3656⟩,⟨Z463,(R u84 Z1409 84),Z2427,Z3896⟩,⟨(R u6 Z650 6),Z1571,Z2797,Z3995⟩,⟨(R u84 Z926 84),(R u70 Z1944 70),Z3335,Z4122⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z1249 121),(R Z2326 u125 125),Z3722⟩,⟨Z504,Z1460,(R u121 Z2525 121),Z3920⟩,⟨(R u71 Z714 71),(R (R u32 Z1611 32) u64 64),Z2849,Z4017⟩,⟨(R (R u84 Z1003 84) u116 116),(R u71 Z2000 71),Z3422,(R (R Z4150 u50 50) u60 60)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1295 u58 58),Z2346,Z3805⟩,⟨(R Z552 u44 44),Z1490,(R (R Z2642 u116 116) u123 123),Z3947⟩,⟨(R u1 Z795 1),Z1746,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4056 u50 50)⟩,⟨(R Z1053 u69 69),Z2124,Z3495,(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u7 Z1116 7),Z2201,Z3591⟩,⟨Z424,(R Z1370 u123 123),(R u48 Z2389 48),Z3875⟩,⟨Z613,(R u32 Z1535 32),(R Z2752 u125 125),Z3976⟩,⟨(R u84 Z873 84),(R (R Z1900 u69 69) u97 97),(R u128 Z3291 128),(R Z4084 u51 51)⟩⟩,⟨⟨(R u6 Z255 6),Z1163,Z2278,Z3674⟩,⟨Z472,(R u84 Z1416 84),(R Z2432 u112 112),Z3902⟩,⟨(R u70 Z668 70),Z1576,(R Z2803 u120 120),(R Z4001 u50 50)⟩,⟨(R u84 Z933 84),(R u70 Z1951 70),Z3372,Z4127⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1257 121),(R u48 Z2330 48),Z3737⟩,⟨Z512,(R Z1476 u125 125),Z2573,(R Z3926 u50 50)⟩,⟨(R u71 Z727 71),(R u1 Z1647 1),(R Z2857 u120 120),Z4023⟩,⟨Z1019,Z2005,Z3432,(R (R Z4155 u51 51) u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1312,Z2363,Z3823⟩,⟨Z568,(R u32 Z1496 32),Z2700,Z3951⟩,⟨(R u1 Z806 1),Z1789,(R (R Z3183 u58 58) u61 61),Z4061⟩,⟨(R u6 Z1069 6),(R (R Z2143 u44 44) u58 58),Z3524,(R u6 Z1069 6)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1127 7),(R (R Z2217 u105 105) u123 123),Z3614⟩,⟨Z443,(R Z1374 u123 123),Z2394,Z3879⟩,⟨Z622,(R u32 Z1539 32),(R u56 Z2757 56),Z3983⟩,⟨(R u84 Z882 84),(R u6 Z1912 6),Z3317,Z4089⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1213 u96 96) u120 120),(R Z2299 u61 61),Z3710⟩,⟨Z480,Z1428,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3908⟩,⟨Z682,(R Z1584 u96 96),(R u56 Z2809 56),Z4006⟩,⟨Z942,(R u7 Z1976 7),Z3378,(R Z4133 u50 50)⟩⟩,⟨⟨(R u71 Z302 71),Z1263,Z2334,Z3759⟩,⟨Z521,(R Z1480 u125 125),(R (R Z2589 u116 116) u122 122),(R Z3934 u60 60)⟩,⟨Z735,Z1693,(R u57 Z2927 57),(R Z4029 u60 60)⟩,⟨Z1034,(R u57 Z2067 57),Z3437,Z4161⟩⟩,⟨⟨(R u1 Z370 1),(R Z1320 u122 122),(R Z2376 u112 112),Z3833⟩,⟨Z575,Z1513,(R Z2724 u61 61),Z3959⟩,⟨(R u65 Z824 65),(R u52 (R u36 Z1802 36) 52),(R u128 Z3200 128),Z4067⟩,⟨Z1079,Z2161,Z3563,Z1079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
