import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2305314 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178761) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 12482723857) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14161584323) (lf 7181475939)) (node (node (lf 647215) (lf 3375413) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 120410416439491) (lf 109411845445267746617638954)) (node (node (lf 10671562903) (lf 3440993) (lf 10671562903) (lf 10671562903)) (lf 417811) (lf 6107586579) (lf 69826572574827)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 12765570287405265141786) (lf 25233924152))) (node (node (node (lf 1597587) (lf 3522835) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 16912449553) (lf 11745419427) (lf 11745419427)) (lf 15369543875) (lf 59930162274341)) (node (node (lf 663569) (lf 3408193) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 136355548954736) (lf 11879686309) (lf 11879686309)) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 101715094462613) (lf 3539303) (lf 101715094462613) (lf 101715094462613)) (lf 1387139474911428628) (lf 5704818709) (lf 140203907735787)) (node (node (lf 10671579287) (lf 14228168788) (lf 10671579287) (lf 10671579287)) (lf 1024061) (lf 6107602973) (lf 208915598770236))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 101716705222821) (lf 116559507521576) (lf 101716705222821) (lf 101716705222821)) (lf 14430101703) (lf 1062977070778040484)) (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 6375989319) (lf 68727060930637)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 466985) (lf 1540282755446358038) (lf 62129722499121)) (node (node (lf 88521290514576) (lf 17046741118) (lf 88521290514576) (lf 88521290514576)) (lf 8523341855) (lf 6376054863) (lf 141304358887615))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 138550948364346) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1044949476048404616) (lf 16712016101)) (node (node (lf 5704491029) (lf 3539285) (lf 5704491029) (lf 5704491029)) (lf 7583703087) (lf 7583965263) (lf 139104127639725)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 33539064487979) (lf 16711885015) (lf 9445818464107210014928)) (node (node (lf 15235063971) (lf 15301640199) (lf 15235063971) (lf 15235063971)) (lf 1441185969646010416) (lf 140202699612367) (lf 3162371)))) (node (node (node (node (lf 548871) (lf 3178765) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 14362001425) (lf 125905692598437) (lf 125905692598437)) (lf 15235342531) (lf 811075)) (node (node (lf 1695889) (lf 3506485) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 136354072559706) (lf 7315234859) (lf 7315234859)) (lf 981897982156300482) (lf 131407546245347)) (node (node (lf 118208171532435) (lf 3539297) (lf 118208171532435) (lf 118208171532435)) (lf 1466531) (lf 14295916739) (lf 7584211023)) (node (node (lf 6375612447) (lf 1106053) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 120410684874907) (lf 141303956185305))) (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (lf 15369609413) (lf 13134568224772871192612)) (node (node (lf 1712273) (lf 3522881) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 139654620758136) (lf 15906218149) (lf 15906218149)) (lf 15906480331) (lf 62129722712165)) (node (node (lf 119309428007063) (lf 3457387) (lf 119309428007063) (lf 119309428007063)) (lf 12416606359) (lf 117112149942421) (lf 140203907735727)) (node (node (lf 14966579351) (lf 14630821978) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 1024085) (lf 17181941948))) (node (node (node (lf 1630343) (lf 3359011) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564253893) (lf 7449894983)) (node (node (lf 14161207443) (lf 3293515) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 122610110881991) (lf 1657386792661942320)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 12819325103) (lf 8523603999) (lf 140754603065534))) (node (node (node (lf 1286277) (lf 3522857) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (lf 1663051) (lf 136905372803241)) (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (lf 7583703081) (lf 16174948559) (lf 139104396091597)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 14564368537) (lf 9445818464106941382832)) (node (node (lf 12013887651) (lf 16107044871) (lf 12013887651) (lf 12013887651)) (lf 1441184869865881632) (lf 1144036915530088654) (lf 3227907)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284316102788) (lf 15301640209) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1613893) (lf 15369789635)) (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 131956697071716) (lf 4094009381) (lf 4094009381)) (lf 5436448843) (lf 130307900334251)) (node (node (lf 1253401) (lf 3457381) (lf 1253401) (lf 1253401)) (lf 3825623077) (lf 14430134419) (lf 8523735147)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 120410617757850) (lf 140754200363224))) (node (node (node (lf 1122437) (lf 3277079) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 119856968712216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1630279) (lf 130307497681093)) (node (node (lf 5570207763) (lf 3490115) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 1062963875027697860) (lf 68726792478821)) (node (node (lf 7969822186296669536392) (lf 3309933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12013854871) (lf 118761551708308) (lf 1144046262788374702)) (node (node (lf 2214846489) (lf 15704563818) (lf 2214846489) (lf 2214846489)) (lf 138551150198956) (lf 8389304397) (lf 69826438225983))) (node (node (node (lf 11342651529) (lf 3195173) (lf 11342651529) (lf 11342651529)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638143175) (lf 196819964149798)) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14966972619) (lf 132507057873125)) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 999917878962176198) (lf 141303419363561)) (node (node (lf 2886000675) (lf 12482723847) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 69825364451407) (lf 141304359002361))) (node (node (node (lf 1679517) (lf 3260715) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 138552693194836) (lf 102816082649251) (lf 102816082649251)) (lf 58829979607107) (lf 1925227)) (node (node (lf 1237015) (lf 3178845) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 5839167571) (lf 9298240007368016167116)) (node (node (lf 499741) (lf 3506557) (lf 499741) (lf 499741)) (lf 105016045559979) (lf 1794139) (lf 679987)) (node (node (lf 2751766563) (lf 16912449543) (lf 2751766563) (lf 2751766563)) (lf 5570601027) (lf 1144036915261587614) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 3154436131) (lf 16107044881) (lf 3154436131) (lf 3154436131)) (lf 11953868503918561476612) (lf 1053967672365564066)) (node (node (lf 1187857) (lf 3309887) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 131957099724906) (lf 11879686315) (lf 11879686315)) (lf 5436448837) (lf 131407411765419)) (node (node (lf 10330428896601853558792) (lf 3408231) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3422855189) (lf 1744981) (lf 69826438324271)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 8389107771) (lf 1024091) (lf 1153058409375531192))) (node (node (node (lf 1105927) (lf 3473689) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218129416) (lf 136349643374616) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5839118407) (lf 130307766132901)) (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 6376005711) (lf 68726792478765)) (node (node (lf 32437673631771) (lf 3375473) (lf 32437673631771) (lf 32437673631771)) (lf 101167016493206) (lf 1761367) (lf 1974385)) (node (node (lf 2214830105) (lf 16644087928) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 6376087639) (lf 1720444884026638398))) (node (node (node (lf 630801) (lf 3211559) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (lf 15638143173) (lf 1612349146315407398)) (node (node (lf 5704425491) (lf 3391829) (lf 5704425491) (lf 5704425491)) (lf 8781505959783715651750) (lf 16040845519) (lf 139104127639781)) (node (node (lf 120409073868947) (lf 3424633) (lf 120409073868947) (lf 120409073868947)) (lf 16711622809) (lf 999917328870719638) (lf 141303419347153)) (node (node (lf 87650737709102135901454371) (lf 14362001415) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228358193) (lf 105785658223678075989245982) (lf 141304291885304))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 129206509478091) (lf 59930564976683)) (node (node (lf 10256524826167014998022) (lf 3277151) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1080961228892078224) (lf 6107619411) (lf 9298226494919463764140)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 6107586587) (lf 1728691)) (node (node (lf 3020234789) (lf 10200743953) (lf 3020234789) (lf 3020234789)) (lf 6644359235) (lf 663585) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 12483436602) (lf 95119098552483) (lf 95119098552483)) (lf 15235326147) (lf 6778806339)) (node (node (lf 9961593105864873607174) (lf 3391797) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 125358956118106) (lf 3288703019) (lf 3288703019)) (lf 129206509461699) (lf 13355938164705535279146)) (node (node (lf 118208171548823) (lf 3473761) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 102157552558725185994768402) (lf 62129856929871)) (node (node (lf 2214846491) (lf 57349) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 122610245066955) (lf 25233924152))) (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 783718705347707014) (lf 16912621692) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907840311491) (lf 1603340847750594628)) (node (node (lf 1187977) (lf 3440961) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 138554572243056) (lf 12685025453) (lf 12685025453)) (lf 893005) (lf 1062978719843958954)) (node (node (lf 119307280507029) (lf 3359083) (lf 119307280507029) (lf 119307280507029)) (lf 1387141673934684180) (lf 1531270608053633044) (lf 132507192090831)) (node (node (lf 12819095707) (lf 14362001413) (lf 12819095707) (lf 12819095707)) (lf 8389107757) (lf 8389353549) (lf 141304224653501))) (node (node (node (lf 1122439) (lf 3244315) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 117659019165736) (lf 128105521160357) (lf 128105521160357)) (lf 118211393151171) (lf 1044961022799544484)) (node (node (lf 14161191059) (lf 3162443) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 7449731143) (lf 68727060930605)) (node (node (lf 10404368998033204142098) (lf 3506545) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466969) (lf 1540278906820018198) (lf 1657386792662171728)) (node (node (lf 88521290481808) (lf 1187847) (lf 88521290481808) (lf 88521290481808)) (lf 69823216705583) (lf 8523604055) (lf 141304358756543))) (node (node (node (lf 1286289) (lf 3408169) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 139650460008506) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1044953874094915720) (lf 136904835899561)) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703017) (lf 7583965261) (lf 139104396091621)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 33539064422427) (lf 14564384921) (lf 9445818464107210014896)) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (lf 1441185969646010400) (lf 140202699612319) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 774711505958748292) (lf 14362484822) (lf 774711505958748292) (lf 774711505958748292)) (lf 14161633475) (lf 811043)) (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 138553095848026) (lf 3288703013) (lf 3288703013)) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 14429642899) (lf 3375461) (lf 14429642899) (lf 14429642899)) (lf 1466515) (lf 14295916691) (lf 7584210991)) (node (node (lf 2080595991) (lf 139269) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 122060489244874) (lf 141303956185273))) (node (node (node (lf 172037) (lf 3162391) (lf 172037) (lf 172037)) (node (lf 31339370061863) (lf 102264782405656) (lf 31339370061863) (lf 31339370061863)) (lf 15369674949) (lf 1603340847750348836)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 14027432133) (lf 68727060930667)) (node (node (lf 101715094446217) (lf 3539307) (lf 101715094446217) (lf 101715094446217)) (lf 12819308711) (lf 119311307415701) (lf 140203773485263)) (node (node (lf 14966841503) (lf 15301640197) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 696349) (lf 16980476092))) (node (node (node (lf 1122313) (lf 3457315) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15637995717) (lf 6644359207)) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 14966989007) (lf 110016824881924623630434348)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 122610110881943) (lf 1657386792527724592)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 12819325087) (lf 52232909938767) (lf 140754602934462))) (node (node (node (lf 1417349) (lf 3162411) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 58829979623499) (lf 16175145129)) (node (node (lf 702645114753925252) (lf 3490135) (lf 702645114753925252) (lf 702645114753925252)) (lf 91882494582086001678942224) (lf 16174948557) (lf 139104396091565)) (node (node (lf 270365) (lf 3416479) (lf 270365) (lf 270365)) (lf 11584834534455803985946) (lf 136903762026649) (lf 9445818463007429755056)) (node (node (lf 15235113123) (lf 16107233392) (lf 15235113123) (lf 15235113123)) (lf 1597507) (lf 1004422578034032798) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 15302008932) (lf 1368103) (lf 1368103)) (lf 55530505150531) (lf 15369789603)) (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 136354743648356) (lf 7315234853) (lf 7315234853)) (lf 5167996997) (lf 130307900137643)) (node (node (lf 13745439023113) (lf 3506533) (lf 13745439023113) (lf 13745439023113)) (lf 3825623061) (lf 14698569923) (lf 7449960527)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 8389107771) (lf 999919527894007962) (lf 140754200363192))) (node (node (node (lf 1220741) (lf 3375385) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145828) (lf 125354526933016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 47834057990211) (lf 130307497681061)) (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 1695823) (lf 59930565189709)) (node (node (lf 7969822190145161576584) (lf 3342701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819161239) (lf 972894631594852500) (lf 1080995317913600174)) (node (node (lf 2214846489) (lf 16107044869) (lf 2214846489) (lf 2214846489)) (lf 138551150198940) (lf 8389304349) (lf 210015244632158))) (node (node (node (lf 6198790635083801870468) (lf 3227941) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 116560715481146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15637995657) (lf 1612349146315407398)) (node (node (lf 1677893651) (lf 3195219) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 16040714443) (lf 139104396091627)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 999917878962176150) (lf 132507192074449)) (node (node (lf 3422871587) (lf 12483354682) (lf 3422871587) (lf 3422871587)) (lf 17114325167) (lf 69825364451359) (lf 141304359002353))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 139652204838996) (lf 129204361715875) (lf 129204361715875)) (lf 12175256455500821782594) (lf 61030211084363)) (node (node (lf 47830433718291) (lf 3277149) (lf 47830433718291) (lf 47830433718291)) (lf 797232803100295312) (lf 6107603027) (lf 9298240007368016167084)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 6376087627) (lf 203416228479026)) (node (node (lf 55528088969251) (lf 16912539772) (lf 55528088969251) (lf 55528088969251)) (lf 6644342851) (lf 778321) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 16107315312) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 11953940561512599404548) (lf 1876069)) (node (node (lf 139273) (lf 3326271) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 136355146301546) (lf 11611234469) (lf 11611234469)) (lf 663629) (lf 129207851638955)) (node (node (lf 10330428900450345598984) (lf 3424615) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4093943829) (lf 5704933445) (lf 8523735119)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 745501) (lf 1153058409375531192))) (node (node (node (lf 73735) (lf 3490073) (lf 73735) (lf 73735)) (node (lf 101716168335525) (lf 138548666662936) (lf 101716168335525) (lf 101716168335525)) (lf 12027664488512300269574) (lf 128108474179749)) (node (node (lf 82814444134824463330082835) (lf 3162439) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243499) (lf 7449747535) (lf 68727060930661)) (node (node (lf 50031738724379) (lf 3408241) (lf 50031738724379) (lf 50031738724379)) (lf 104465954029718) (lf 52232641470535) (lf 62129856946257)) (node (node (lf 270365) (lf 16912449541) (lf 270365) (lf 270365)) (lf 4228341791) (lf 6376087631) (lf 1720444884026638398))) (node (node (node (lf 368669) (lf 3227943) (lf 368669) (lf 368669)) (node (lf 58827026554915) (lf 128655343566906) (lf 58827026554915) (lf 58827026554915)) (lf 15637979273) (lf 136905372803301)) (node (node (lf 1946361877) (lf 3424597) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 14564384981) (lf 141303419347121)) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 4228325425) (lf 122610245099727) (lf 141304291885296))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 10256777031044749778950) (lf 3318163) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1466419) (lf 5839151171) (lf 9298240007367613317292)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 6107521051) (lf 15168323762)) (node (node (lf 55528357437477) (lf 10201735192) (lf 55528357437477) (lf 55528357437477)) (lf 97322144410151951708749891) (lf 193520355377184) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3227913) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 14227767313) (lf 125905424130211) (lf 125905424130211)) (lf 13624729795) (lf 6778806307)) (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 128657491050586) (lf 3020251173) (lf 3020251173)) (lf 129207314800843) (lf 13355929156955920744490)) (node (node (lf 14429659287) (lf 3490145) (lf 14429659287) (lf 14429659287)) (lf 3959840787) (lf 14430150867) (lf 62129856929839)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 122610245066907) (lf 25233924152))) (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 17046683665) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 1603340847750594596)) (node (node (lf 1319057) (lf 3473729) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 139654083887216) (lf 15906250925) (lf 15906250925)) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 119307817394327) (lf 3391851) (lf 119307817394327) (lf 119307817394327)) (lf 1387141674337337364) (lf 119311307530437) (lf 132507192090799)) (node (node (lf 14966579355) (lf 14362386518) (lf 14966579355) (lf 14966579355)) (lf 8389107741) (lf 8389353501) (lf 17181941996))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 101716705222793) (lf 119858042454056) (lf 101716705222793) (lf 101716705222793)) (lf 963883583311200390) (lf 1062975421309026468)) (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 7449862223) (lf 68726792429645)) (node (node (lf 10404369013426501156891) (lf 3539313) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 991289) (lf 1540282755446259734) (lf 1657386792662171696)) (node (node (lf 88521156264080) (lf 1105937) (lf 88521156264080) (lf 88521156264080)) (lf 69823216705567) (lf 6376054815) (lf 140203773386943))) (node (node (node (lf 1417361) (lf 3424553) (lf 1417361) (lf 1417361)) (node (lf 10994736881380318609451) (lf 117661971955796) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1044953874766020744) (lf 15638241449)) (node (node (lf 117108257235091) (lf 3408215) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 12396716465226540220432) (lf 132507057823949)) (node (node (lf 237595) (lf 3219847) (lf 237595) (lf 237595)) (lf 94902964506261946789871642) (lf 136903762043033) (lf 8892402629997261095088)) (node (node (lf 12013854883) (lf 15704342535) (lf 12013854883) (lf 12013854883)) (lf 1441185969645944864) (lf 140202699579599) (lf 3195139)))) (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 1026913085091496068) (lf 14630469649) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15235375299) (lf 7181459523)) (node (node (lf 1433735) (lf 3359035) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 139652607492186) (lf 4094042157) (lf 4094042157)) (lf 1053962173398221003) (lf 131407546245291)) (node (node (lf 14429708439) (lf 3391845) (lf 14429708439) (lf 14429708439)) (lf 12550824099) (lf 14698602707) (lf 69826572574799)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 499771) (lf 122060489244826) (lf 141303956054201))) (node (node (node (lf 303109) (lf 3211543) (lf 303109) (lf 303109)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 130307766132963)) (node (node (lf 1543675923) (lf 3359043) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 15906513101) (lf 62129722712141)) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308695) (lf 118761551708356) (lf 140203773485231)) (node (node (lf 8191210140627843104918) (lf 15301910628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 1024077) (lf 140754468831420))) (node (node (node (lf 9739988966106397196292) (lf 3522851) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277897) (lf 7449665575)) (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 16040730831) (lf 110016824868412175078228012)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 122609976631447) (lf 132507192107241)) (node (node (lf 3422855203) (lf 11274616839) (lf 3422855203) (lf 3422855203)) (lf 17114325179) (lf 69825364451415) (lf 1153061708313116862))) (node (node (node (lf 1679493) (lf 3195179) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (lf 58829174300739) (lf 16712016041)) (node (node (lf 954848892909928580) (lf 3539287) (lf 954848892909928580) (lf 954848892909928580)) (lf 97318524526761) (lf 1080978823360118928) (lf 139104127590605)) (node (node (lf 4093878293) (lf 3441021) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 16711884953) (lf 811091)) (node (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4765294659) (lf 1144036915530088606) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 2751782947) (lf 15704342545) (lf 2751782947) (lf 2751782947)) (lf 55531042021443) (lf 15772442819)) (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 138553766936676) (lf 7315365933) (lf 7315365933)) (lf 630859) (lf 131407411962059)) (node (node (lf 10330320810210796666888) (lf 3539301) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094058533) (lf 14698569875) (lf 7449960495)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 745557) (lf 140754200232120))) (node (node (node (lf 1351813) (lf 3408153) (lf 1351813) (lf 1351813)) (node (lf 10920724715757726105608) (lf 128653061865496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5302181955) (lf 125909316706469)) (node (node (lf 3422740499) (lf 3195205) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 5436465227) (lf 59930565189677)) (node (node (lf 7969822190145161560200) (lf 3211631) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954128038) (lf 117112082825364) (lf 1144046262788145326)) (node (node (lf 270367) (lf 16107217008) (lf 270367) (lf 270367)) (lf 138551150084252) (lf 12839492371139302883356) (lf 210015244632126))) (node (node (node (lf 237585) (lf 3309861) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (lf 14564335813) (lf 196819158614054)) (node (node (lf 46730922074131) (lf 3227987) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 14966972615) (lf 132507057873101)) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (lf 12416524441) (lf 972895731106496662) (lf 132507192074417)) (node (node (lf 3422904355) (lf 14227767303) (lf 3422904355) (lf 3422904355)) (lf 17114325151) (lf 69825364418639) (lf 141304358969585))) (node (node (node (lf 918828892453732484) (lf 3457325) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 119861129461846) (lf 129205167055019) (lf 129205167055019)) (lf 12175328519692063703115) (lf 61030211084331)) (node (node (lf 47830836387863) (lf 3342685) (lf 47830836387863) (lf 47830836387863)) (lf 1080961229026328720) (lf 5704933443) (lf 8855504637150434525356)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 103916399648939) (lf 6376087579) (lf 1859795)) (node (node (lf 3020202019) (lf 17046683655) (lf 3020202019) (lf 3020202019)) (lf 5033746499) (lf 778273) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 16643981329) (lf 11342766243) (lf 11342766243)) (lf 13758931139) (lf 59930162520101)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 138554169589866) (lf 12684992683) (lf 12684992683)) (lf 7315529805) (lf 1071986469458690250)) (node (node (lf 10330428900450345582600) (lf 3457383) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1387141674337452068) (lf 5704933397) (lf 8523735087)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 499757) (lf 6107603021) (lf 2072701))) (node (node (node (lf 188423) (lf 3522841) (lf 188423) (lf 188423)) (node (lf 101716705222823) (lf 139648178307096) (lf 101716705222823) (lf 101716705222823)) (lf 13893165251) (lf 130307497435301)) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 5302214727) (lf 62129722662989)) (node (node (lf 50031738740763) (lf 3441009) (lf 50031738740763) (lf 50031738740763)) (lf 104465551376534) (lf 52232641372183) (lf 62129856946225)) (node (node (lf 270361) (lf 16912523388) (lf 270361) (lf 270361)) (lf 8523341883) (lf 8523604059) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3309863) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 131953878499386) (lf 58827831894059) (lf 58827831894059)) (lf 1044953874766020804) (lf 16175145189)) (node (node (lf 46731190542357) (lf 3473749) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 1712209) (lf 130307900350637)) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858360472) (lf 136903762043093) (lf 141303419314385)) (node (node (lf 11476967587) (lf 14630469639) (lf 11476967587) (lf 11476967587)) (lf 4228259873) (lf 140202699612375) (lf 141304291852528))) (node (node (node (lf 385055) (lf 3244337) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 136353804124246) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 129206375243971) (lf 13355938164705535475786)) (node (node (lf 10256777031044682629126) (lf 3375457) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 483379) (lf 5839151123) (lf 1957999)) (node (node (lf 12684861589) (lf 3473791) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 52232909905995) (lf 2039929)) (node (node (lf 6778331173) (lf 11274616849) (lf 6778331173) (lf 6778331173)) (lf 13356277955) (lf 1859683) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 14228267092) (lf 125905692565667) (lf 125905692565667)) (lf 14161600707) (lf 876643)) (node (node (lf 1433745) (lf 3473717) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 131956025983066) (lf 4094009387) (lf 4094009387)) (lf 129207314768067) (lf 13355938164155175485482)) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (lf 1532083) (lf 14698586323) (lf 8523751535)) (node (node (lf 4228128799) (lf 1089543) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 122610245001371) (lf 25233924152))) (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 17046839422) (lf 26940786663461) (lf 26940786663461)) (lf 14295867589) (lf 1603336999258325028)) (node (node (lf 1450129) (lf 3506497) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (lf 13758980293) (lf 1941613)) (node (node (lf 101715094462601) (lf 3441003) (lf 101715094462601) (lf 101715094462601)) (lf 12819308723) (lf 119311307530389) (lf 140203907735759)) (node (node (lf 12819095703) (lf 14630469637) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 696397) (lf 140754468831420))) (node (node (node (lf 1368199) (lf 3408159) (lf 1368199) (lf 1368199)) (node (lf 128105521225897) (lf 125355600674856) (lf 128105521225897) (lf 128105521225897)) (lf 14027382981) (lf 1062977070777794724)) (node (node (lf 12013723795) (lf 3244363) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 14027448523) (lf 68726792429613)) (node (node (lf 87421711769747) (lf 3359091) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 12617996332616565440534) (lf 13577312605488510795824)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 11732696719070832476190) (lf 8523604047) (lf 140754603065566))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (lf 1044953874766004360) (lf 16712081641)) (node (node (lf 117108525670547) (lf 3424599) (lf 117108525670547) (lf 117108525670547)) (lf 7583703085) (lf 14027448525) (lf 132507057823917)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 16711885013) (lf 9445818464107209818288)) (node (node (lf 15235080355) (lf 15704580202) (lf 15235080355) (lf 15235080355)) (lf 1441185969377509408) (lf 140202699579551) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 14630920282) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8338874188302428700867) (lf 15772459235)) (node (node (lf 1695879) (lf 3391803) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 128658162139236) (lf 7315267629) (lf 7315267629)) (lf 1679437) (lf 130307900334283)) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824083) (lf 14430134467) (lf 69826572574767)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 122060489179290) (lf 136904835801273))) (node (node (node (lf 565253) (lf 3227927) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 117657945423896) (lf 26940786647049) (lf 26940786647049)) (lf 8412670172895966150788) (lf 128108474425541)) (node (node (lf 1812111379) (lf 3424579) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 15906480325) (lf 62129722712109)) (node (node (lf 7969714099905612644488) (lf 3195245) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819259543) (lf 972894631594852500) (lf 1144046262788374734)) (node (node (lf 1318945) (lf 15704342533) (lf 1318945) (lf 1318945)) (lf 103916332482716) (lf 1024029) (lf 2089087))) (node (node (node (lf 9740061023700435124228) (lf 3178789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14564335815) (lf 196819964149830)) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 13893198023) (lf 110016824881924623227781164)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 122609976533143) (lf 141303419363565)) (node (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 52232909938719) (lf 140203706269886))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 136353669906516) (lf 129205167038635) (lf 129205167038635)) (lf 58829979639883) (lf 1117024664621449384)) (node (node (lf 954848893111279748) (lf 3391835) (lf 954848893111279748) (lf 954848893111279748)) (lf 132503030849709) (lf 1728595) (lf 139104127590573)) (node (node (lf 237589) (lf 3473789) (lf 237589) (lf 237589)) (lf 11584834533905444192282) (lf 1117012018962530456) (lf 811059)) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 1144036915530023070) (lf 3293443)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 15704662122) (lf 3154452519) (lf 3154452519)) (lf 55531042086981) (lf 15772442787)) (node (node (lf 927837191354318982) (lf 3277119) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 139653278580836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315497035) (lf 131407411962027)) (node (node (lf 10330428900450345598996) (lf 3359079) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4094058517) (lf 8043744303020015894674) (lf 69826438324303)) (node (node (lf 86441664369572614550798358) (lf 11274616837) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124061) (lf 745549) (lf 136904768684216))) (node (node (node (lf 1613957) (lf 3424537) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145800) (lf 131951596797976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5839052867) (lf 130307766132933)) (node (node (lf 5570224147) (lf 3227973) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 5436465223) (lf 68726792478797)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (lf 104465954128022) (lf 118761551593620) (lf 1144045712696787118)) (node (node (lf 2214830105) (lf 16643981317) (lf 2214830105) (lf 2214830105)) (lf 1564735) (lf 1826911) (lf 210015244501054))) (node (node (node (lf 368657) (lf 3162407) (lf 368657) (lf 368657)) (node (lf 25841543503907) (lf 119859250413626) (lf 25841543503907) (lf 25841543503907)) (lf 15638077637) (lf 196819963920422)) (node (node (lf 46731190509587) (lf 3375445) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 16040714439) (lf 132507057873069)) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 999917878962077846) (lf 141303419347177)) (node (node (lf 6644129827) (lf 14228185172) (lf 6644129827) (lf 6644129827)) (lf 1144019321196232862) (lf 69825364418591) (lf 141304224751857))) (node (node (node (lf 253969) (lf 3440943) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 125358687682646) (lf 129205167022243) (lf 129205167022243)) (lf 120410416455883) (lf 59930565173291)) (node (node (lf 47830836371475) (lf 3211615) (lf 47830836371475) (lf 47830836371475)) (lf 1080961229026295952) (lf 5704933395) (lf 9298240007368015970476)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 103916399648923) (lf 6107586635) (lf 1859763)) (node (node (lf 6778298403) (lf 17046757502) (lf 6778298403) (lf 6778298403)) (lf 5570617411) (lf 6376005665) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 16644186232) (lf 11745435815) (lf 11745435815)) (lf 14295802051) (lf 55531981545509)) (node (node (lf 401425) (lf 3375425) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 139653681234026) (lf 15906218155) (lf 15906218155)) (lf 630853) (lf 1071986469458690218)) (node (node (lf 84122774184073) (lf 3506535) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674337452052) (lf 46734814781461) (lf 110621361578709332567638062)) (node (node (lf 14966595743) (lf 14227767301) (lf 14966595743) (lf 14966595743)) (lf 499741) (lf 8389353557) (lf 8389500989))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 128105521160359) (lf 102265856147496) (lf 128105521160359) (lf 128105521160359)) (lf 14430036163) (lf 1062977070778040516)) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 6375989323) (lf 62129722662957)) (node (node (lf 50031738707987) (lf 3457393) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 1540282755446358086) (lf 62129856716849)) (node (node (lf 88521357631641) (lf 17046683653) (lf 88521357631641) (lf 88521357631641)) (lf 8523341871) (lf 6376087583) (lf 141304358887647))) (node (node (node (lf 630829) (lf 3326247) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 136351925076026) (lf 58827831861283) (lf 58827831861283)) (lf 972891882010476680) (lf 132506789388457)) (node (node (lf 5704458261) (lf 3490133) (lf 5704458261) (lf 5704458261)) (lf 62125695688745) (lf 62127843434573) (lf 139104127639757)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 119311441764505) (lf 141303419314353)) (node (node (lf 12013838499) (lf 14630838362) (lf 12013838499) (lf 12013838499)) (lf 4094042145) (lf 122610245099679) (lf 141304157634800))) (node (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 138552827412566) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129207314784459) (lf 13355938164705535475754)) (node (node (lf 10268893331) (lf 3408225) (lf 10268893331) (lf 10268893331)) (lf 417827) (lf 6107586627) (lf 7584211051)) (node (node (lf 846764701413228692) (lf 3506559) (lf 846764701413228692) (lf 846764701413228692)) (lf 102816351084699) (lf 50033349713947) (lf 3080313)) (node (node (lf 6778363941) (lf 11275477032) (lf 6778363941) (lf 6778363941)) (lf 13624713411) (lf 827491) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2305314 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x30b419c4b59805a00ac4dd8c2b07421f5419289b3110a16643fb89a712da141c561852d135610943178b590ef52eb64db8001132603c44d1856518722eb24c1c02f005a00ac4c14bad8f2e00b40158661175a26ac1098c0d12220ce43fc82fb110e0c825a8c02d00560c845a582fb13362d4419b4c2b805a00ac4dd87db074230ac61dcb71064930e60008359132530de59f853e986b256c4734c3392ee238a618c56d0f2d30be3ff897517f130b61098bac97eb2cb44854bad8cc22fd45d64c2b8cb6262a5facbf5135530a633487da984f18a44d54897903624dc44b4c258426195a5efc60f0ef520ee30786d10c81000600089b706a200ac014883b1839207e25c8bde8fe7020c3f9881e983f0f9c39f85fa80030d0c0004baf87320da2000c001175e06f45f68c1f07161ea44dd4c1f87422fb25d7c1bd175d2fde3bb869e975f00a4015811d10661ffc4ba8bed074226ec3eb87d1136626fc2e18bb6931730344d540018686268c000855d133e00bc016802b005206f408e88350fea260e44188d9064208c63b8852280032fdc4d180f1183e00042ae878d133e0edc2d489bb0fa226fc1de8baf133500064d180f1000226fc3e889bb04622ca42d4899e846317742cc89a68003307c0c883b7134603c44c5800113060ef41df899b01fa0c1c19b882f067a0d5c3f58213132e20641184c1f934615840158029183e26fc3e889bb037a047441b87f71146308e1d083e2983f268c0788c1f133e00ac01481bd023a20cc3ff89750b2a269c2868553184316dc3db4c1f934603c40158029165216dc3db89750ffe20cc60ec1bd02392fd65fa8c0c983705641c44c198dca01d2434c7fd10d108c6118808290cb256c4324c0f96d2242a118c2310ffe25d46078c178e361eca607c5b70ba2303c2a94231805a00ac0148861110208c41ec8324982b06ac16983d698272f941924c118b8e1eea607c50d134d3036017802d16b9302e215863e8dd71ba43754c09956e2212603c307070530163838c038bfe193a600c5ff0ca92ffe336879297fb17fc383865097f70c1c1e6838297f3170c3db4bf7805e00b401487950f220d5c3338661132e26cc4d582e90bfe08e43138bf597b2218a5f9c7b5159b2b344ba4bf188822cda5f7cb6911f92fb6016802b005204741928beb97ba20d25f4c2d3012d2f9e3fb890097cb2f74450483b90762f8e3fd895f0f052f862e385fb17bf12ec3d94bad805a00a43368bac97bb25ac4414bdb97061eca5ecc96b12191bae375807497af241c41d4bd5967a1ed25e9c6670f212f462158642979f1c4432c4bcd884e14b25e5c977113d2f263fb8958907f258c41f4bc792b2256c4514bc58e0e1ed25e1c8a317831fdc4ac8780977f0e2c3d44bbd8106050c40b884192ca21025ddc6bb16552ece5d9888097731ffc4ba8bb78e0e1eca5b5cb6b0f6d2ed629f84c30f652ece3ff8bb192ea1eda5d7c307066d2eb611a8996975725d43ff89390e892ea6017802b17452e9e3c18607174b257457a8650974713c42914ba18ff2219a5cfc5db090a164a5cec6ef00e92e6e4ab8b9992d625a25cbcb6911012e562ae8796972715743ca4b09846a2c244ba4b918a0a15525c7c5610f212e362de87b696b72d6c4334b8b966a0c725c4c8170e3a020a445c7fd11152e1e3fa8b8592ae1e0a5c1cb6b0f052e063db89be96ff1e144ab896b11060c825bec7fb11bd2dee2918b799222250446e4b77920e22225bac96b11b12dce3138b7195d6221a5b7c71b0f692db638387870f6a2dae4aa8b6992ee25d25b3c64f16cb2cb44aa4b6395f21e125b0c95912b624f25afc5dd0ab12d762ff862696b725044ae4b59930a009c5abc30b061200925aac95310b52d4e1b3888d8ffe22325a8c98d130a0f2c1e48096969f0bec3b94b4d8ffe25543c24b4b85fa2d26016802b06412d1e11c88670ff225743c24b458db21e9a5a1c5670f212d0621c853f098a193a59fc8e7167b256c4bd48bf92a622fa59dc6070ee5172e27c85cb087214fa59cc4310c9d2cde282855b0aa92cd63c28af795ee220a599c84510e324dc4384b3185fa0e6418e4b2f91022cb64bb8916965717fc3124b298a0a15742a94b2785620982592c8c312c622ca591c6430c8212bc3738074962f135c58b4b2184ee1a9258fc6010d5219fa58ec6010d6219f258dc6010d622b0433e8b1992ce248e4bb8922962f0b5c04b4b158faa1f1a589c6010d0d2c4610981ec961f09c41c44b0d89521642585c917161325dc4304b0789521e92582c77906ee1632581c26707092c06309877a95ff1c9c57ec7d30f8d2bee49e874495f3243457bc96b12ad2bd64a0891c95e70c74578c1ef0c892bbe1e885e70f9d2bb60ac858c95d71fe44884ad7802207fc56b4ae9875a2b1a573c69f0d4a0aac254807495cb205c571c0610fce202a570c6ff0ca12b7e3f0801095bb185424386a295b7185430b802495b3004456bc0610fc22b564b1880895932b2440a4ad38fa21f22568c53f159f238c566c7ff159725543bf4ac992c62332563c6e10dbe01d2562c4850bc2162a561c6bb15830e843d04abf887a12042074abd8022020c3f28965102d2aee40b8082957303440674ab78fee25b255ac7730f02251c4bb89549567100c1ff869c95630d540994aaf820a1552556c033017e05d40ad808500e9) (ReplayFast.packedGroup 6 0x1942b38a070ff21e2433386f50b52322a3fcc8e70ff21f4467147f98ace281c27880d7142e180430d80a9014e028c033806518ae189448589110ffe1fe448b88dd0a4616a42088a2308c210c43d286f50ed22b7e37e864e91cf159c5038a17144e170c4738adf143633a638087b295bf159c50380890152029c04385a914461f5c65d48e789e202a4051897512f61ffc3fb88d711ce2b7a66fc43108c132f630086a91979333e1ab833899731ac462b87d714451fd665c89fb0ada32e44fd8ccf143e285c06b8cb913f6337c51186010efe25544ab87ff0fea25d448686250d4e1aa450d8cc3144e339e2e18cd699cb0e2c3d54cdf8c021ac42d48a070ad6337450f4ccf8ac6282a65cc0d7199e32e466f8a1f19c7288c2d48567140d33860d985fa9013018423988c31011337e50b860119bb2e1c3124cd58f0e2be43124ab589e22ad265cccb919aa1ea265ec701197a1eca66dc78319b325543ff897519af1c443d94cd59972186c033806519aa287c3eb86f50f5533565c38ccf19a7035c50b8cd18c021892667ccb9142e1a9c3588ccd8f56288a665c3bd171933263e987a6998f0ef4662c1bd07c5330e3e987a4997332e450f838b01a2035c1a58cc1966a0c9265fc6190ef522a64c083e30ffb1ff44544cb9822232e265ec9750ffe242c3124cbb8e6e1da265cc0631322159c0774cb7885e11142304cb58e22193a659c38b01a20cfc1924cad8e0232a62e187b281af285c06b87f51232312c50f8cad0c0207bc6548c90996315b44fd4cad989632b450f4caf956e323a656c1fd19570d5c4ff4ca9814e028c1248253042619a45708a1a956f2adc4874ca7814e028c63a4c4b9896035a652c7110ca1328e11383e0994313ec3f14c9f8b6e162a64ec1bd022d326e208853499331a9c3d54c9789ea13dc56c4c958c021acc20b8622992708bc08e40d781ae32460fe89fe98af02a405386a70d52315a647c6b10f4103764e1898d0132035406e8ad8991b1f443d24c8b8f4a288a644c601190f1aa43114c85836e036c08b4c83876e0cf2639c01110b21f964b287e495cb06f41f44ad595ca020a441c06115aa215a42dc29105160fa206bca170c02216c50d86a90dfe24340f786230fce287c3bf895512b21ffc3fb8917127a19443a281c90516035a3f3c0a7014619b463a40d7844a220c4e1898d014e028c04c877f12aa25643ff87f7122e24f4328864f0e861d1410983ed0932092419f8c730fce1f9440588b50022018420c830101ae31fe0b8831e98e70acc4e188590435216e4b481ef142e18046398c7d0f1a287c3bf89550ffe245c63f8a270e22029c0518651042619ac12647eb810620643f5885b04353206343867f092e11ca63fc7d314461ac45604c7d814e028c335825298e702a40538c730d4e19ac3b54c7b81b60c7a5d1c0df174531ce48681ef142e1804311841118e531e60de85fa98ef0e341f14c7586ae094a639c0a9014e028c3358769049a118412986fd042610c419f8653122e1ffc4aa878506ae287a638c24d0dfa31be109865098db0d14635c2fd071a0c72634c80900c131762db85bd18b9319e12689fe98cb2e6c3c14c638efe287a630cb870c45317e1a5878298bb162c5074c5b86021f8a62cc3b707012dee27880df16f6188a56fc53f0a4610c420884608fc71f8c56f4c578ed6286a62ac0df063d309e6258968973f14345cf47b9877a1ee2461c96311850ece1ff84a7085d0ec61d9806f07612e46283858c97032c1c2444b518a1a162a227c553089e15625a3c4d3098e1da246cc55f1721219e46c89970ff6219c1a7802f005a00ac3c18b4712ae26cc3fa8883121a0c94190838b07421dbc4dd87a70d4e1b8c61348d98ff600044c98b81134623645a84c53868a1e0a5c3caf90efd2d460788c530002264c0288131026605e43fd8345131a07040498b509703263407880011326158c0288c53026604c40bc8027170203b42888b870aa52e0662980f10ff62cdc21883451701314e0008355132523662b488d9133d219e3fd834510cd314610e8338989f1de419b48d991b22ea2626c52311b32364625c7f5188b255c3bf4b87833e07024c1cbc90efd219e3fd8867133e2e1c4c1486790ce1fec078802d005631144d1878312aa255c3ff87f512ea220c1908b4b05f6266c19b83b7079a2fe44df4c458ff600044c980f10abe14142aa855309aa2d4659a80f116a1219e3fd8001132600b40158355132e31144d18783168e255c4d987f511060c941d089bb0fa626fc2e18866988b00044c980f10abe14142a985b710cd2e063fd80f1005a00ac3c0895512ae1ffc3fa891711060c8417d876f1889219e3fd80f1005a00ac014878112aa255c4ae87ff0fea1fe44ba888310ce0c845a5823505f6266c109833d076e0f345c04c49935e1ac44d54c478f062ea45ba8956889b04c4299844d0aa92d1e016802905d22d1a622c6551887084c19c4c418ffe238c29f47fb8ff626dc62083410cda265a620c33f000230c44c94c3f96d2259a61ec5650f2d30e6330898a8ff726dc3fd8001132630b61ac8c2b8ada1e525d6c72116292d6635387468ff726dc5d68001132615b461c802d00562d644cf8ba911be1fec444879706420bec6154b59987200b4015879716b21f444df8c2b05f60c1c190899b11020ef46174c2b81e2)) (q (ReplayFast.packedGroup 6 0x1d2729c26f0701205640a80829ca31c1c3a44e4f853e09ea726c5b71c9713742fd4e4985260c72723c7a107520e9c2d680609c8b17243db4e4382de0c7a408c06111f62042720c5cd09f214fa71fc6ab0f4124fe49f8941120538f63838a6c9c7717fc5344897912e020a3f2c7e500212fde5fb83809c73018420c880d116f254c45b4e378716034418f48b592ca22d23cdc66d0ada1e6a71ac6a914d538ce028812c9a4313746904e3183ca078c1c04e2f8eee183c309827b070138b6028856d026538ae353896992d625a43d04e298dfa1f3a713c5c31a31389616683889c471a9c3b547998cda15843cc4e218b7a335a70fc4e515932b240414e1d84ee0e0270dc5b70f65386620886269c2f1aac535424b83de092a70ac5dd0f9d384e16d821304913846286877a9c1f1044706c43109ba117a705c2550711382633187929c0f1aec6fd4e058cda341a701c66d0f2d3806241840e9bff181c5354dfd89f2299a6fdc7450f422e6449d4df9885218fa6fbc389070205dc5734c198d4e1d2a379c6d90d3d1b9e3738c188de31bc403986f29a3b033468e48bb92c622ea69ecd3d0ca137d6038806f0de937ce28387a9172237c62c582ab02ee2c1c03a4bcb834e06ac59448e39796238a5eac77f19c6151248dcbd5123532e6183877b07020e1c1e58cb89bdf0f2c58b4ded85a209ea6f5c5c10bf637a625b853e9bcf01c403983ae989f0d640828c4f0266114c60a8794989f05e40e0819f033a313c2a94c158aaa155c3bc833706721f0c60a4b658f022d9432a4de58726296a6f1c2fb0ef537864a487729bbf08143204ddd8faa34525f4c04717d1376e39483cf0f91376633483570f25375e3948dd587a61f226e9c033006e14ca6e8c65b0c8d373e15183ae9b9b2fac18f4dcb86822dc26e4c5050aba14c26e3c3cd0f912dc60fe8b711a3537164f780969b87179c1ea87ca9b8316342c7840b091520564b1881496e32dc418e4dbf87fe122a6dec567151136ee3278bf50c4536e6019817d0dd532de3b98cb70a7d36de01980370a6936d63ef87c69b5b04bc2188dac9b67020c07c881b126e20c2486c96b121936c61db87ce9b5f0bf418e4dad81e2150a6d5c3cd06791f9e3f389fe9b531e4c1a6866d13fd369e3e887c69b4b1f543c84da38cce2d326d0c2130ca9367e174874a99d702a40518cea9b3b17fc6a34d9b860e0cf26b2c5671ac9236e4ad88da9b33348429f490f92b6243a56dc991138e042c56d483792b620da6cbc69b0b25365634d83889b2702140318d8e96af26444e38b569b23021403183071b1f0c2c0ad4d8d860e1dea6c5c6fd0d3d35c62fe8d709b13037c08b4d878dfe285a6c2caf511d12d3605480a3138e02242328467083e111248bcb4d122d360e6b388a49b0302a405386fd0ece1b4c6bfc711142d35f62ff8707167b1dcc3d98b3d129535ee4ff866d08c935ce2188d729af310c438387f7180935ce3db8d7312f535de2a88d75886230126b9c95b123630126b8c7070c9d35be1db83349acb19846b24c07876e0ef46034d6d865e1dea6b5c2e90e9135a63a48d67928224fa6b2c42b0152028c2334d638cba302a6b0c6e30152029c3eb865b0ed5357e2de8d189abb10c45bbc5050aa1237e46f8b77063d356e1de87b49ab30ad46abc083102e2594173880b00c135563548cd08a2f007c01185169aa70d0c1c682fd063d312e50b86a91896334240cc81901052d9e5b3877e9aa30ba44ff491d8a7e23a44a0891d0c9d353e69287869a9b1c4468c4905920e24126a5c7210f9d3526354862496332c6433f4d478d76188a6a2c4ef0ef5350e3338b429a83285c39087669a7f022404285f09a7b2cb44b34d3b8fb21d9a69cc7071a3134de3cb87950cce1f6a69ac0a501460414699c359026524364868b2a9a631bfc303864e9643185c5904d2f860e0e02694cd2907cd34b61db87c89a5710c456f4d1f81a2347a693c3b71a4e1d12694c3b71a4f1bf43e44d25814a028c19f835113f604142af81329a47041446c4d2188621192648c66b1921347e20885329a3b33d43bd4d1b83fa2caa5d8c69707111ffe3ff83b71761346656687b2980f301c5014d178fae34563338b8e9a2734243b34d118e6e1d92687c6fd0f651fde48d87f71a1b25ec3d94d0b8e6a1a72684c6a70c4525664ac877e9a0f15843cb4d0581be0c82681c97b1a03256c48d4cfd814a028c19f834b19f933fe3838a1a99fb27ec67dc105026533e61c6836899ef01944c881df041532f618f83071979251e3ff89470ee533d600f80210c3132de472896b12912f9e05480a30112271c0338991196d25665f3895899e70edc3db4cf183fa0c92677c1fd16b933b6174823699d710c422f4ce39866255265ec38d140532ee0428063197303340ae4be38a822f8c47540c380c6264406180ec969f0f341d749758152029c39086d30ecd239e50b860101ae239c65c862512161ffc4a3891712ea186c05480a70146019c4c887d50ed21bf432784310ace1184503842f080213c42018b4f0ef532e63548cb91435315e174874492eb289c50b88e701ae180430d80a9014e022404385c3197a286c65c862512161ffc4ba8cbb0152029c03380650fae1ecc37c86fd0ec9239e4738ce29223199c50d48e78cce1e24032861b00ce1bd43d248dd83c21dea3fcc61b00ce) (ReplayFast.packedGroup 6 0x1fb4414438f9dbe220214bc1fb071e0b8c12c82969df315ac76c4ee1827e2b6275cc4f905fa3b8475c4ef78fca3bd641680f89de7209c4064ef1814202742fd4edd9dba3bbe5298eed8b2a295a775cc2d1455283e507801d0032006c4694ee9934e27745068a45151207f41a487831d7e255a773c94715953b7676e8a690b2a2a0a772c41b1dc7004445c4edd9dba29045338a651dc313e47634edd9dba165453a4edf8bfe251a76ec4f10b2a3b1c5224edb985a28a276cc3590f293b1e17e85ff1d8d3b5e17e88aa9dab3adc0a04ed38fd2210a14bc6b5052d3b461ac87929d9f1ad44a74eb994a23ae4766c9791cf53b2e18482229d9322ac4bc4ec78ee63b1644589849d872a345d98a449d831a9c3d24ebf85fa2f7445583211b5e180c30280e101b20e543f185a718d13aee17e8eba9d7b1fa44634ebb8f06255c75cc5ff11552ece1de8bb313093ade4208aba9d6b13e42a04eb397c2169c56a4eb18f063abe4aa8ead96d239ea4c2c38d13093aae75585bd0b8629d2755ca810b722a32754c2690d413a9e29983fd0aa93a962cc8a889d4717942f3801c9d43132c26a84649d3f3a0c20485549d3b0e4c1f04e9b84ee37da74cc4e309c22b5274bc45508b21d9274ac1a502b93a4e2cc8a8c9d2310b43224e8f85a20b540f64e8d84ee395434f4e8b9caa1a72744c09509a23a1e352895b04f13a16045808f0bd53a0e02480450aa93a0626a8444994b181c6524e7f8b322a1273eca49146a06f41a683e29cf70ef43db4e719ce239e654f86b1152d39de54f8aa51ceb1bfc33e4e73834a056a738ca9f1cd22a5a737c7f5142539b62ff86b10c4539ae48388ef1cd3180431149df93be2a643588a909bc313642f78c4f81221cd2604c4d90e6a17b604885f08bd317b404985e893ef023c04585f093e71d443ab869c93df14244f5c6150ef5279e0d4810e93c7107c22f49df8d561aec54749db8b322a0a4ebc02303d2122435249d38c2a185c01249cf82160cda4e5c59911a5271e1cc86bb1322271660487a0937b0114023833a935301c40ad495183ba25424c8c1fd166126261ac8a32930b0bf41a0897783fa0c72226c5690f2e14140828c4f089925ae243840e92cb159c4b1c6610f2d256e34e829f0d49254e0de834d07d1254614d820a929f07ec5954025936a00924a6c9a51299252e4d0894a928326f44a04937937224da497c9c1125d241e4d8890691f7265447d48ef935a23ba475c99911d523564ce88d491a726a446940979322025a464c991119123164c788c4808700c40214039930e00e244ec0271139014e0188052809b026c026404f8136013a026c03b0099013e01d804e812f262404b401d803a025a00dc01b012d006600c8096804b27ac012494d93b600924a5c9d7004925064f98024926f27bc012492f93ee0092483c9e7004923ee4e5802491df278c01248eb939e009246ac9d30049234e4ef80249193271c01248c5938a0092046c08d0049022e0458024809301240124047808e0092021c043004900e601c8024913b2614012408f811e0092022c0450049018644e806080232274008489b913a226a42fc89d10bd201e44e8806810723ec04147ef91f61fba458c8fb1191203e49b880e8fe324dc3f847ed926e1fb2423c953108d1fa64a987e890a7254c429482f92a620ba413c953104d20164a988048a07259428148af92ca24ba456c965118921b64b2886c90a32594428482592ca209244ac963112921ae4b1886a90af258c42b482b92c620aa425c95b10950fee4ad83fa915725ac6f0489392d623ba447c96b111d20764bb881c902725dc409481b9156206a05dc8ab017521de4558892907b22ac41e4821920e208243ac90711d50a5e4a0829683b325040ec477392a21dca426c94f0ee5212e4a58772909325343b9450391a6140a423c8d50a050fee45783fa904322c41fd481d915a0fea162c87705890a5e43a829683b3212c0ec481b909a0762409c84903b1065e42381968177208405d4083903a020a407c81b010501864098060901b203403047f1901e0182008c7f100211fbe3f780108fdb1fb400847e98fd200426ddc5ff1b7534760658d1c9cc700b47314b658bfe2d9272dc60f1cb5368e2b38da2990b0d0c6424bcf8c0e2f3a3cdc35b0f3537be0248dee9c5b0d6c71642eb813e0baa071c02b01c50806016820081fb00f407e40f9807a03e207dc03d01f5086e01f821a8877010421d441b805e106a20cc02f08310136014804c89cb0284272404f8052013a733c6611a0d34d62b28d3492eb1f4c4ba444580921112276c0a909d903ae01980ea81db00cc07642f3814e0bca17bc0a705ed0be605382f8838702940e140538086014a0e2c0a503892c9e1418b26962f012458b410f808a043a077c03301dd0bd605382f4842300d410841c1814a0702111c047044510be01b842e841f00d4107420d806a0832105c035041536fe2538dbe876700dc1d94e658cc61e5a731c5ff0c12182c3f0c01104021f844b1884e9cc306f41a183e29cbf01cc1da4b3b890a162a4a4c96b12922cea72ec4850d39396626c84cb0ed1391e24284da9253250449449259cb21e0a442c95b1109205e4b58924901716bc38b8083102e25944058e470d721adc0304e5b8db61a74253863e9cb325a44ab4e57834a0e0a72ac6d50dae))) (q (q (ReplayFast.packedGroup 6 0xd244ea8a051e4217242e38f938f023e3e4ab896117ba223c3fe816185fa0ef41c681609be73e3c1a08f8f0f521e94155838b0a0e36dc1af8f931cf616dc6f98b910b16019c0448a1f155a3e5c29a8a130db236fa7cbc1fd166a36ba7cac1fd0c553e4e2b88f1e9f1f293456685071b6e27fc6f885b71cf53dfe1c785711efe29c45278aab06823e3c2e18a7f0aba3d8c78f8f93152a196c7c08aa29f271e541de8985071a2f744508e611f230d6451d4f8f949e0d0473d8f1f93021ff44bc888f12f6221417e83bd071a3c7a7c6c7071ad523d603088f50b693dfe1af8f7f144e3dc45394f7f9efe281c4d08a411e4216dc2e18a651f1714346f84bbd857a2ef20b0c31f06d20f8473083e3015e058416e80e3104e20626f8c7a90f4a37c42c64f2185fa15c41de838d06823c843db4f1d815e3c727bfc35f1efe3dc27c4c17702fa164429a8f8789a236fa7bfc7a90f4a0aac1af8063075d3dc63d487a50556141c6db8df31e8e05f403a8b070b2202fc7394f478a0e3ba62b385309cfb181c4a34d5d90ee26021c7cd5d1e6e357473e8f71071e0d247a385bd0b92171c53389a713ba28345458ee915061e0c4ab895517ba2da47bf8abb1eee3e162d585a715c53dde1a48f3f85fa3cfa774c3490f06255c5ee8bd90efa0bf40fe8ee90a3f0c843b6851f0c4d3d1e7578f70871f3d1c73d85bd14ce2a241c78f769f0715943c8865b150e3e063838d5a9eff0f0c3da87191e622a127bec83d1241325e0f881f9192d31de55d80b30fc90e3e7be81fd0b7a28344ee89a70bea0e3c51885650f2a0cfc75f83bd114231da1c7c1fd05fa0d1c06f838f06413df62de85b705fa13bc7be8f6914613df60fe834701be0c844438af50ac234542a88d75150d3d1e7a38a6f1ef716545444f479e8e16f47bb8f7992f622144c24f479e8e2ecc7bbca831eeb15847664f7389ea13dc3f14f479e8e26043fe8979111e25ec44282fd077a0e341a083691b5e0f8c1b383e1169204ec0f881f9013a0b7413188730b2e20427a3c9810ffa25ec6808885077a0e341a08f469ee329047b7c59514893da62b28ed89ecf0ef47a9c7110f693ac628087e89abb3d4c6ae8e7d1ece3da41a48eff150616f47584f6d8c4e2aec2508ae29ed71b2c03089329ed33da45418a930b7a157473d879513021ff41de838d1cc226227b4cbb30b7a2a242ae8795077a26141c68bdd114239841ac8a309ecf3d4c73e8a450b7a0ef41c687b712f626045e487fd1cc228a42af8f6718a629327b3ced914513d96131887110513d8e2ae87909ea735747a98e7c9ec3199c5524f5394a22a5c7a98aa90aba1e544c2838d17ba22847ae8f5f85d234545524f5d92a60d6451e4f5b8dfe315a762cec512293d665ec8bdd0c4e347c1904f53952e3bfc5284f498a0a157c79cc1050aa535767a485b71e7239f47a985bd148a2a2c54483491e622a142ad87110c0e1e044ae8af51aba193a7a9cf491e722aa44df89f5144a29445558a8d1e620d242dd85bf153e1e044ab8f5312b93d5e3068f5589fe22aa7a9caf505fa181c455850109fe3d44328871510321fa412f81f103b13d4610b821515793d2679c8e7d0a0a3d245548a5106920bf43c0895717ba10ac2ad853301a23d3e1c6831e9e9b20544594f4b83de31b27a4cf391e92293c7578aa69e9339ec4bd8981110a34045e487fd18a60e341de8a4d1e620d0454d8f4787c236bc1138ca49e8b190c31f82a904153d0e17483e09e83041419b4f3f872a3cf60fc831c9e733ce473e4f3b85d2254a79cc55d1d9b19843c84eb98a0213fc09e8abc9cfb3ae47668e7d1e2f29c42ca8a8a9cfb3cdc73e8eab1e2e3aac73e8f38988331044aa4f3985fa3ce45338a8909e21dfc4ab8955115630cc5b4853f0c921eca79cce7b12f62f243bf859514dd39f673e8f3794e63cd62ca8a8c9cfb3aac73e8a6514ea13cc17e8f31167a29e273ec6611e623aac73e82fd14ce2a14799c4f1167939f617e8f311d5613e459e87910ada0ef41c68bf91e5239f2798c6d90f493cbe3f688309e5b2cfc3d94ecd9d723c9c7664f2b97f23984794c7fd13013c9e3308b429e4b196c3204f2385d20d041f04f2192f625e44c08885111e1ff478fc31f06d239841f18161015e060c78ec14301c6209c4214b3d8c0e1c4459e4f0792f21eca766ceb91d563b345458aa714fe293c55584f905fa0d243c1895712aa22ac5b48f069d9b0bf47668aa914a22a04546834909f21e0c4ab8bdd115617f463681ef0c0e2a7c36c8f1b8856191278cc18b0b013b367558ecd1e2f29f47578a429e2b1c4453c4ecd9d563b345268f13959a39ea76ec56908b93b367558edd1cf625ec5e48ecd1e022a22766c97b17923c044c087fd1d9a223c5ee82fd0a3226dc4f683bd06820e34730831f06d20d9c6d783e1027604fc0e581f905ba038c4118f1190d61f8c30682629e1f1abc6344f0d8a1210942074f0786921ecc3b6878312aa30cc324853e9dbb0bf476e8a4d148a13e47734edd85fa3b3445584f91d5e2a2275cceab06be3b7475c8a971e0e2a4c73d89810ffa0ef41c68e61146615ac4c487949e17181c5474f098e222a3a783ca471d5f3abc7804f05878a0f0c56a4f0394a23c061a487809dff261477ecaf718a53b0e1de8c2f985e255275cceab1d722a045d98a429d733ae47614efb81c6) (ReplayFast.packedGroup 6 0x1c4454d501b820a0cdc46c833b06120c2c29683fd008d40662db85c31e9229f280bc55d0ad628ba80ac6071095404e33b8262a02300ac01480010231403e5168fa514c940363c08a1ca01710ac3235009820a04c2803c5070a61401617e8399143a28147cb85071422400e3c1895717ba400618f8fff81a23ff621585349ff710ac2964ff99b5e3cfc7fbc1f115b13fd627e80b30a813fce212852c9fe30bf479f831f0fe202bc42281429fdf2cd47bb4fed8b520e3a5a9cf3f05122d4c4404feb85fa3e8418f80d902853fa657a8848976b17545da4fe7898614fa61bc5d5186e305a6f9c1fb1f15368630286030fc910ce2e18fb0871f0bf41c78df30866293c5558da114760d1c1de8f5e9fcb13d427b87e49fc702cc07e4fe18c1e19027edc1e304f1368652783411b413ed63f4818b1086050a6d0ca4f0ae2368455383bd1ed229fc2e18bf912f625e44c0888f0ffa3ea47da4fa58a1a159479c4da1944227c43c1895717ba0ef45c4cb8918d910ce6f98433071d31ae07080d918d220343f18805042a013411a443398d629441a082fd0866368451e8f5f871a3eba797c56d1d9931de2788a80886729442198aa9144a27d44df82fd18ee2a042788da1147a037c1c683b9077606f418f888111122f746198905114237ac4a985ab0b4e20541718c689b4329442198c2d155131de17e838d1ed228f406f831f17ba22847af8952886728944df82fd0ae20d243c1895712c22f7444787fd1f423cfc1c6831f01b23e942198fa902860da2219c3490f06255c5ee82fd144a27d44df838d063e037c06c8c6d03e23cfc4aa8c3307720eec63b8f8b1502170427885410a7e03e42198f2e98ef14341a4878312ae2f7417e838d063e037c51e895d15ea0edc08285630aaa10c421f8c770ef60cf42fe8da098ef0c24185892e98d731ac63b8fdb068a29327efcacd0f6d3f762db85c31f96290a7edc34118ed3f6604d809f04713f5e1b481370b193f5615b82c104653f4e15e8ad497131e0c4aa8b690f6e171c2e487b503f200b47c28b889f8b0fcc4554f8b9f0a2aea75fcbdd17b20bf40fe851f1d7d31de6358c771f8a170c2db85711f860bf41de838d0f6a1e943538b7106be3e2a7d6cbc911213e2e7d68f8a9fa319743b14fcf908a21c438882629f9b29f47e5c50d1f9304147e3c5630aa53f162b88e7b1f8725ec4428f3f1f420bf45a489810ffa25e44478bc9077a0e347d483e106d20d9c6d7831f05ba072c06c877f028627b47d3c843108a1fa44388fb304c531de17e857113fa273452683bd071a3e9c3c187b50f6e255c2e485c717ba223c7d0831f06d20d9c06c8bbc98d731dc1a08c6a9f7f13bc4a34fbb93f634d45054c6b98ee3eec1af8fad18d616dc2e187a51f161a9c7dcc2fd071a2dc275bc4ef1dbd31ae63b8eb718d625ec73d4eb79d6e07f41af8e7b0b6e170c7d68f8b0f493eb60318065075e1ea27c5cfb91f161b643718df10a1a29ec3808a789f173ee47c58a769667050c59982629d6f3adc1e28fac9f7326b436c86e313621c044da4eb78ae23ee42e38eb69f773eec7df8d5a9f83180453c4fbf92f631ae4428c6a9f773eec6ad4fbd842632927ddcc771f76171c2e48eb7877a25ec4428fa103fa15c47de89810ffa0e341f183e1013a0ba475b89e10dc627a27dec97b110a3e844bc888f03f207c417e85710f4e0e2c18f836906ce03640a1884510e226043fe897b1a020f8416e8227194a098a7ddc7b313021ff47dd83c51f513c462d3851d18d23c444254fbb8ae231dc3d98fb992f625e444789810ffa3ed27dbc56108cd0b7e3a2874305be3a627dac8851f420bf45a483bd071a2ecc73083e11b5e0c7c1b4836705d20b7417181f101b2050c421884510e2098c7d987e9139227844f483590cb61e4a7d9c4f50c1a212a63bc9ff133231dc2db85c31f16290a7d7c0df1cc22f9418f4fab958e3c8630b826d0d3d31de4e6899713fa0bf479083bd071a1edc4bd8979130230d444787fd06d20d9c73082bd14523e9c19f8fb30f2a159452184f1109614fc2a081d709860fe463b4fa793021ff44bc888f12f622141c683bd132e27f42b88daf1f523eac7d34f218f6625ec61a8979111e3c841e28faf1f670cfc17e838d06860da4514818b0f2a15945218fb189e215027d7cf21078a1ecc7d6c9810ffa3ea61c681b507c53c863d9897d1ace25e444782fd1e420e543d28fa90d4e0a0c12c874514921b4c5254fab872a0bf41428fa9877a0d9a7d3c97b110a3e844bc888f05fa0ef41c68369063e02bc0a18fa5908a169c3f84fa389e2212a790cf21067e0d0c6158a289e431ecc4bd88851f423c846354fa185fa0e5c7bfc0e1063d3c864bc888f12f6221448789cd132e27f417e8571077a0e3475b831f06d20d9c04080d90396050c421884510a621c43f88201192a098a75bc9810ffa25e4447897b110a0bf41de838d06d20d9c18f83e1015e050c1588eb69be70e3c7bf8df31e422aaa7cfc01d0032011a7cec67f092e1a1a790caa7149e15c47904f9b908221b4131836d015e050a7c4c60f0dba1912790c349144227c41de8f1f0f6a1edc26285c91f2537ce1af8df31382289c5288a731552141c1a487a90f4a37c41c582ab1f2e2a5c36c8f89075d37ce6f98f2114dd3e6635e84e30e853db60fe85ff1a361c747b64f219482)) (q (ReplayFast.packedGroup 6 0x2e42839c5b70b8641ca83ac5671ff541ce7d28a7ea0e33724837cbbd1721415682a858a9f871b4431f4007800e2b340b0ca4d068205827bdc64512a21a8a0b0c161000e2b345378f7b000e05845668a4d14de15c47e150658bfa1942831c5151ecb0c2c3bd4161800e418c8328a4d151241ac1a08a1d13da14644c087fd12f2223c4bd8d01110a0bf479f83bd071a3ea40b0836906ce0f846d7831f010204ec09f81f1044e038c6528f64a0db2a6c3008a92a0d726043fe9069877a419e1c68e60a0cb2b340035063800e2b3428c8571149a41861a08f1ea0bf0c2482ec6170ef5416e1848b00a0b30e2c64c4007800e39ea82bc711153941560d28590a09f126c2fd504584420cd25dec175017e03aa003c0070b6e16f45de8a89172204dc1de88471fbb0bf41c68e6106d23e3e44788a0977b2ef41a5878312ae223c2de85b7000e0bf47c78a45172204dc1de8cf89f1f2ef41a5878312ae171c2e485bd000e14641de8fdd13ba28347c74fdd911e16dc17e8b91026e33e25dec0070b8616dc7e78bbd13f23d24504439585fa0e527e6ceab1e9228c25dec5c30b6e2ef44e48f4913b12ef61a48f010b8e172428c8f8e97130bf418f836906ce03640c78bbc800f001c73d85bd13ba28345228a6715120ef45c44007800e39ea721c6d90f550e561cb8e42800f0bf42db85c90b8e170c00389fd132e27345268a41148614342c681371fba28a41a58c5f01be255c5ee888f063e0e547c290450f6a0dbc1b48287057a3e2a003c5c70b92413c0034f9389462b8a003c5c70b923e4c2e185b71f9a001c4fc8fcb1411001e2d385ab0b9215c417e83491fde3c044ab8bdd111e2d2c634883f077a2e24003814319f12e261a48f0112ae2f745c4505383e20c82828c6d90c89413e1a3904f140a27545378f8f18bd31ee17e839718f5413e1a3904d877a3d7e17e8f5ea097095434f4f93940a275453783491f253f367e68a38a0930d243c18af71f413fbe1a48feea08f0e6c3d0828906cd41161e283c31575410e1de8f82a0831974320503f81ce05fa819c36706d60c140a150298ad23fea7c1c39319890e3e0fd86c7165500261c780091d2600241c78f8320513ab675689669f070d04004838f1f0640a62cc8a449f0700241c783bd0b5e16644d389dd141a40a43c08a891f0622044458b6912e640cc3db4f838b3228344ee89a70b5e3fb44c88a831f0628c481b87b712f22e6433d4f838b3240fc4b38b6917f23e0c53a503f8b3219ea81cc5050a653fb62cc8ee98b52299a004cfed001229445398ee906920d1c81c8aa8a07b062c0598142a0733be451e4ee99fda0024774838ea04f10ac2994ee994e62944283900115520e64774888715d629cc2b39026a05f06440c3811aa05706542e08abaa04f14b42088ffb19de2a5a774c2fd063e03447745001966a0e645398f97152e0bf480050199082050a802c88511213f4e0b78dcd966a0c7a004cfed0ae20e3c1de80091482141c6e6833f1fa61edc4bd8bc90efe29342b387949fe3006c4754fd3867e170c5218fd3172629327e9c34b1f9f409c5144dcd932e27f417e83990b5e37343db897b12f222145cc888f1b5e0c7c1b48367050a072c05785ad101a20443f8885310e621141008143191e01f41314dcd8b5e27344fe82fd073217242e38dcd12da259c442888d16d20c7c1b483670f6a02bc5de4dcd8b86290c2e385c90b6e16bc4e6899713fa0e643d085ad1b9a1e0c526855d1ec614b42258b769b9b0bf44ab895517ba223c5b48daf06ce1ed41498fd280130d040044b53815e038a438c01b126d211e80c8a38801340ac2b882fd073216bc004867b12da259c442888d16d236bc79f831f06d20d9c3da87b703e202bc15e85c91f9e050a33dc5af05fa0e643d085ad16a6211c3db897b12f225fc442888f120a2d246d7836906ce07c47788ae3102219ea423c5f50b8616dc17e83992072211c04d8a091e92372459489f901a203c46e6811a908f17d42e185c90b6e0e643d08b530b5a16bc17e90330fe2001c01e803b13b221147a4814313920da408d8837112119ee7f888cf10e640f2004c57105fa0e64802896d12ce20dc442888d16d22d246d78f3f063e0da41b38bf90f6a1edc0f880af057a17240a18843108a209c417887101c603f4131867b1096211c0049037013a026c08d50058ae20bf41cc87a10b5a2d4c802902f0f6e25ec4bc897f110a223c4828b491b5e0da41b38ae318d207c47f888cf10d640f603e807f0306098c355903b89ca17ea817c3990b6e170c2fa902f20732fb44d18f49132540be81490330f0627b2815d02b06822754502899f0ae240bc2d7902d206f171c2e482fd073240cc4b68967110a22345b4831f06d20d9c3da903581a62ef2819c5c70b920bf41cc87a10b5a2d4c5718811157624c481987b512f625e4442888f1fe20da2819c2fd07321c6415e870f06ce1b24448888513212d4e17e8b52a05f28144cf82fd073240bc2e18bf912f6221461a8f3f063e16bc05685ad20633bcc071502f8ae2403c2db902d9e3e1eda815ca05133e15c453783490f0240a617e839912ae25545ee888f16d216bc1b487b70b5a17247f8501b8abe406a05bc5450a7e02dc07c50278b6e170c7a48a42a04b03441915023956e1e82056c0ad09fa1502810c60f0c89407e00580e2a03b) (ReplayFast.packedGroup 6 0x29443eb8aa505d20e348168a5106820e346d781ef1fde29cc3eb8aa51cfa2a7c36c860f20ed39f65288341071a0bf418f851d05d239f444f8ebf14a140de0de80e29fdf29443eb8aa505d20e347f7902d97ba228475f4fef94a20d041c682fd063e36bc06881ef1fde3ff43ba90769fdf0e3417e8a5106820c7c06887d7154a0ba436c8a9f1ffa13bc5e2889f1d7f254c7ae82dd14792f1617e8e7c87f3001c5288a2513ea26fc554834907f229cc7808957178a3afc54b4bc5800e2aac1fc8bc49df7138c2508742978b001c5288aa91e02255c5ee895500121f7453989bf05fa0d241c6831f01b241245128fef13ea31b40f881ef0dc63bec5e28a9e9df7183c8204bc58b4e147440689470c1a1fa21fcc00714a22aa41a4838d1f2e2a5c3c0895717ba0fe41c682fd14a22aa41a4831f01a241ac7fe43f9800e294455483490f02255c5ee851913ea26fc5e28a3d205a3bec54683f915013bee2af850514a22aa41a4838d1f2e2a5c17e831f01a2409a1fcc38d06920bf462984f912ae25544a38bdd186631b418f859b0a7e07c405683f91df540b61c6834905fa28f4629895717ba0c7c0688fcd8ad2401a5e2c349071a3e5c54b8a2513ea26fc17e8c5f037a255c4aa895f12c22f746198bd7120a1ff4636831f18f617ec1f1895301a2034c24d83b9077608bc5e28ff91f9a046c27f882d157637ac07e502588563c7a7e7c4f91dbd3c7e282855b0a590b7e37f82de978b2a342838ffc8cf7141c7fd41d783ae404a16ec56d12c5001e16e867b000e16a452040078cf60b743ce800700120d7c1de8599148a2f1452583b11e3e1edc5fc85b714863f3c08890709e3f29142838519133227fc1cc82fd12f625e478f88851732223c19f83430f420da41b38a290d4e04dc12a856b0a6214b43cb80d101d21d7c19181ef055a01d4807c4a70b212f162cc8bc5148a141c4cb89fd07320bf44bd8979110a2e6444785af0f420da41b390470b5a1a9c35586bb026e095440687f1102229245238853108a21cc307869f17221644269900f0286002c05782010645403e0c0807d0be2098c6e481cb204919ee16e80070cf60ef42d4902d0b320d0478f87b717f216dc807502d8b520d1c2cc9037205941de3308640a06f0d1c82685af0b32267c4ea9036a0e7199c3cb5061868e3152807d00f14cd41362d48a049e3b16a471e467b85ba0e6400382fd0a3241342de85c9077a41841a085af0cf625b44b38885111a0c7c78e8368a0c316f41a390610cf541ae28285071d5541861a389730ffa3e0a826c519077a166483087b69f0313ec29f4f5f85ca1b0c3a24ef78d821d0a74cc09f0e91151e61a8546982b028474c444d873216bc3d085ad0d8e31a216ec00700120b7452783bd089a290460a85b70b7a170c5228a431ae63e945144d7386863d7a60ac7d714960ef43db89810ffa41a451482fd071a25e4447836706d225ec4e6899706be2ab4521856d06b204144b18c151ae6291a556cc3505fa13c429f8ff51f62212c1fc818b03ae3bda226c00705ba0d7c22685b70b7a170c5228a430a0e1574594858d0a6206840628bbd01d2056a226c2dd000e0ef417e835f0f6e25e44c087fd20d228a45568a450ad627fc1ac8963089a291c52185ff1e2313e44554aad93021ff48348a290ad60bf41c683bd12f2223c1b481370a0e16442c685310a5a0ffc26880e51b7e417c47542dd800e00245568f8114e20ef41a08f5f14760b742de907315150b761a083bd071a26ec51089f105fa1edc4bd89791302221444787fd1e7e3e846d7831f06d20d9c1f081f1015e0b74788503584262ff27cdc4f10a7d3e0617e87d71f023eac1de838d06820ba41f088a31142227c442888f16d20c7c6d78f3f06d21edc3da8b6f02c607c40c785bd0e1e1c044ee8a0d1f362aea7d5ca6d1f4f16545434f818ae23e047d5897b12f2260444787fd20f63e9a7f5c1050aca04ca699c1050aca34ca7d3c88505fa29b44f489b3077a0e341a08fa907c20c7c6d7836906ce3cfc16e80af03e23e9c7f54fab8ae20bf47d58bb70b920ef41c6834105d21ed41f0870f0e02228c4508885111e3cfc18f8daf06d20d9c057816303e22cca7d5ca37077a1edc5fc85b71f4a29ea7c0c3471f5641ac7c04faba09a29b2556c2fd0a322ab47d589f113762a2c2de83bd071a0d043db897b12f22604442888f0ffa36bc18f8f3f06ce0da483483e103e204ec09f82dd20693f361a38c7b1e7e2b8a7d5c519000e00243eb8fab1f9a25ec4bc8981110a1ff483b907b877a3c8e1c68f22a0ef223c17e8a8713d226cc1de838d06820f8c1f0831f1b5e0da41b38f3f03760b7405781f1206b038c411886b0fc63d5c1314fcd9f560ef43db85b70b7a3f327d5c009000e41ac7d54fdd899213b27d5c3470fae0ef417e87b70f6a2dbc2de85c913ba2834543838d20d23f7438788a3101e22144228c7b063e034c0a14aad8a3215c41de8aad20c21edc5fc85b714fe3eac7a48a3a9f571edc2e48b6f0f6a28844f8857105fa0d1c1c690691fba228c4508885111e31ec18f903506cd2ab61de85710a322ab483087b4955b001c2b8851906be1bf483b90610a0e36dc3db8bf90b6e405c2c58b910a6214b425383ff177a03a40728aad02b60194049808b1f5636fa83cce730b2141de2b8851920c23f743db81370b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x356c4d087b716de22ac7d084f3171144b6887833f22953c46887833f002e00540098aad126e1e0400b801500263c444e086fd12aa2da46ad91309e23443c19f8017002a004c556893705f61ca43938721012e26c4303878112ae44b400b80150026179c2f189a51e22234a8a5c017002a004c5568783126d452601b80330ef214d2887c03700661de40098017002a443c8a3c535129545161a481fd0c0233528a1c7a11281450600b801500262ab4889c77f126d443e00b80150026444c887513f83fa3352887c0150026005c5568937068a0bec88790ad11f5443e00a8013002e44f44e08aad126e0d140348033006244fc8a0894d228604b4886910f0381450e2a581031fba1f1a8a0c017002a004c556893700d200cc018878312aa258461987fd228204b40788fb10b6e0cbc3e55141835e0f8c1db910d0f9544fe00b801500262ab449b8033006204c40789009134a1e0c19789550f9630cc2db8fb0a27b0c1c4ce83bd002e00540098aad126e0d1417d898f130e1e0c4ab895517ba223c5b48fa106d21ed43db8b6f0aea2e22899cfb113493f763948727012d2e3e30186050fc52ab655685610026005400b913312822e3c3eb8fdd0026005400b913312822e3c3e8866d001244c2888c06b006200d41278253058e0bd25c7caad22222e3a889c38d226144460098015002e44cc4a08aad0ac219843368795135a23ac0fe9111122a346c35391130f4d44d61748232a2230cfc556911113420bec4459135064144ee1d0913985d21c1c6fd5009806600c48045137868623ea89ac0df06b22652899caad22224472898c30711a927164e2831ea25f07f417490e111460f82889c06b00d2444a896c3270f9544ae09a813103360702894c6d30d393f7601b803100da118c7ee8466a24f07f447551258caa03d47a84aad8ef2005c00a80131b6e2ab488e8940a24716dc3e551218d76009288fc3d9004944762d489a0a237105c88cc41515b1445635386bb0c8a26b2556c9a5222a27042e187791b6e268417d8987004e0c1c4ce838d077a2fe46b9897b12f2223c1b38aad06d1445e2688590a22b01ac03487d10f52444e18383aea2231de42ae8dd2a21f06743e5510d833e0702885c1c1025933460ff8cd08db71b7436d8074a21301c403786f89b0b150c6c28654a20f199c2335105880e13242225103886e10e455e51019ee21ea487fc7a507560eb42578074a1eb0e241c082a721e943f65608aaaa1f7212c87cc96d0f41237e27880df11be148a1fec3fd088943de4b6890f0c4543d60bb83b4a1e70e0c14e8388a1e325b456150ef8e8643b65b08780a1d70ae40e88260a1d30e841a081fd21c1439e2fe87751d7e188a872cc5721c72f6449d50e1921e221486fc62521bb1dbc18e50db879a0e0286cc4930831425684a8622a1af181417f884a95af07dc56b50d5874e1b1c3d050d18c0a0bfc45543d98d7617fc38390d10f6a435432789191a022e6449e87a107b21d1286ac70721a21ecc2ff86bb0082130486a893d1276243c6808b991656188c6068bfd0f420fb486c88bd087614ec86b50d9893e072445a87e5083213dc86bc3151095432e02090caa1ab1c1c86887b30d76434e2f98742a1a31aec867c979219b2e6456050cb95c6432626090c7832a2aea862c0d321870c0418f50c180a2118a570c60715c13a1e3bb8e86a17f109c78f50bd8036007402245d18ba2305a85dc3491f2d42e627d87e4a16f00cc01b85368bab175460b50b592922e12859c0bd01d542c60688dcca15f42ac1b350ad81be317c57bcaf7063d42ae0e5828504c542a60e7820097c713c45f150a5912225ec85250a7907a23b2852c3670cea1ed2800c4f101b24002620c78109e23102851c87712e542863c08b5b046d04fe09f813b01c5427e17083e098ab0d0c62a509d97ca418284dc2ab075d35560fe8d54a133322484bcc0f19d1425657588489d33028474c50938e1e1ed25cec6ed173942467ec81fd1421423e30786d9006a00dc322508d808200f42a1508b8e021ed2844c815210f20040265085882e1af47ca5083893e2b62840c349170941fe32488aaa0fb0e347a1507b930a2a0a824c64f0eda14fa821c34d208541161cd85af0b5a31a2820c30920890e6e1cd902d8d861e82809c6b90f41400607c85409fdf0d340de83e69f071afc3a24e7d8c1608543284bb98f062ee44aa444d8b1a0fe65de85348013001c5288009068229441fc8aa9073228944df82fd1fde2a5c0fe8991110e2204444888b17ba2bac4468bd712e622842d787a1089a20fc4358f831cfa28f27c1ce930b5229cc283856b0a5a10445ae4e7d8b5229cc0de8f830772159c74985a914e6141c36385991cfa14b40688411022e40f4313836d0c0a404a7f7ca5107f22aa42d48a731d263fae28390749ebb16a45394e7da00e3a4a1fcc3490b5229cc7498507200100260038a51144a27d44df800915560fe43eb8aa5071a0d041748fef1cfa2a5c0fe8985110e2f746b38ba1114208e4119895307d23d741f0804b057e28f40d781bb0bee3fac3a58a810d7a1afc571902a9fdf29443eb8aa505d20d041c68e7d152e07f44c2888711022f745758ba11866228411c823312a60fa47ae83e10096084c51e81af076e3fac19d8a8101e20cd43bc8fb10a8229cc3b6856b0c4e3afe208852c9cfb) (ReplayFast.packedGroup 6 0xb343e78ca30d4946ce035803700da00d432386430c1e1bda8d8c013002a005c4a091150e7212444dc83cd133a2b044b987fd1e4626648d7c3570cc644428a1c7a11b6f2e644504ca38b0612222bec2130679124600b80150026124447583490efa2ab401b8031006a36dc01282e90f0225746b38af50afa1a9c32285fd0c1e26c437f87490c9e194426e84310426117c6518335067a04a41ae457d802e0054009849111d60d243c0895d1ace255c5cc8db7004a0ba42be87450dfe241c84791428afb005c00a8013092223ac6db802505d20d241d08781128225748478d670af936de00b8015002612444758349006e00d46db86450d4e1b8c4a091ad8f02443e86689569b6f005c00a8013092223ac1a4878712c21ff44ab888f17ba183c4d887750bfa263c4c380271b6e26948d689c1221e0edc1e683d307aa267404b838d18da0bf41b484b306ce45e41f081f1115602e40c182b109f62af28d6c95516d2257457a89570c1e26c42fe8017002a004c24888eb131e261c01387110f6a1ecc65a8ca5078214ec26084371ea246ae18088aaa21f1dd488791a9955a00543e487cb1fba1ca48d3c1a9234b088c19e510f802e005400987d3221e25026dbc957002e005400988eb0692469437e87111382469c3e487cf0fa617744a08db71fd9469e4478b99002e005400983b7079a0f4c1ea899d012e0e3417e85e506ce2bfc33a8ac11281468e55691a2a34b257457a8017002a004c475877d155a19441098ca323470cd419e919f820a0d72651c9610ffa25545b4895717ba0edc3da89c1079a26741c68ca318d946763da89c0a2d7260c49e457d93621bfc3a24491868a005c00980150f06255c4ae8955102e2bd4248838b07420e741cf838d1282423c4d8860722d6009437f857d0ca145ae371916a8afb005c00980151362181c46a8b69131e261c03480270c9e467c8ce800f03a6074433f8f9d0d0e251c3538c69097a45ac4618815004a11cc0c085710afa05745db8bfb13814676112919d2343216410d519f955a01ac00a82af057e09ec3da90db138146764c7802710da2b8c8758f9c892300dc01a84910d4e19943235199857e46628cdc1d303920c72441c8830435466615983e089231e0c4ae8af51ace255c40b8bdd002e004c00a8225131e00c40138035233200944928941211e26c437f860721de1d1433e867f0ca20b6c17082e703a2084c10d824916aa12441aa886f101a23ec63d90eaa0a3183c8285199802e0054009916b0dc624944a051978bfe188a88ac017002a004c88a47418e820fa288ac6ab0d764454483860f13593cf61ce8f3ca32b0f3c1c05193873a0c748c8c28b07c102ee06c80baa31f0e2c1c1518d873e06ec8bc518b8e421f7a81cc55f2071462613a8388a2a7157c8a9518790a608028c2c4c10c9d460e166869ea30309d41e78388a2ff1c743de517d87420f828bdc27b070d3fde0fc8ff69eff0e7c7bf51798f062f1c1f151778fca43228bac2d1071145ce333911ea2e31c5c40a4c5984aa31628b7c8b31002013406f8418a2db1b1424f8f94a05b0e9c816514f99c6150a4e5c017002a004c8a789caa2d700dc01a865f0c8d45a601b803322cf141c29a51659296458e2ae91538a0a374a8a7c017002a004c2d4910f0a0e252a8a0c6b1124944f61f78472a25b0e2c4924ba5974a1e02885c33f04913d3e26780969e2316dc3e74aada29e3d3c4ca87791b6e26848a08955186644f44e0915322662ab437e914112ae2f740098017002a0c1c4ce87791b6e26847d089610ffa25746b3912d1e2200944c3806b00d2009c1d787ab0d4e1d0c3a282e105ce30547d4c3bb1f512ab68a0895717ba0c1c4ce87791b6e26847d08f4f132a44b40358069075e32648a089610ffa25746b3895717ba004c00b8015060e26747888025155a24dc4c3802722160d5447582e920fa3ddc3a583b907763052885c069006600c4885812d221a1f3a899c0f1020a44ca885c069006600c48855153a27a27048a0895717ba0c1c4ce87791b6e26847d08f4f132a44b40358069006600c42db83af0f561a9c8a986fd0f9e0c9c885c3d5065e442a8a9c0150026005c183899d071a45044b087fd12ba359c78880250e861d142fb82e105ce454c1f1513d8ef236dc89e89a09e9f1de46db89a12282255c5ee8017002a004c5568937060e267417d834b01be3d3a722c3c51c8930461a590ac8e1b1c34608416987ce05a41f0516182e2457e0b583e2a2bb1c342e387b2a2b70dd413c512d8026005c00a912ca2b30e4c3d05157873224928aacc270f41454e1db8017002a004c7888025155a24dc4c380270b6e06543e78c150dfa43ba88ac037006a445289ec307227a26728a4c1ff22630e7418e4f118026005400b91312292268478889c1227b0e3489e5151877a44c28a7c017002a004c556914d868a24da8a5c2750d3d443e00b80150026443a8a3cdb712953c467888013002a005c3e9912d92821de4887c037006616a48a34f11a21e3c4489689c1064e1f22896c017002a004c3bb898f006e009c01a912d12ae25744aa8b99102e2bd45b4914b135a190c322865f0d4e1b4437188eb1362250465286070e2219f43d083a30f66085c65a87b5074a1254865514ba21e44b44aa8b6912ae223c5ee833f05f6263c4c385ff060e26748a4838d077a)) (q (ReplayFast.packedGroup 6 0xc423084dd1f19049626e8460806b04944ce80150026005c1c682fd0aca24dc24889ad139626848048aad188600d43bf8337066a255c5ee8985063e266406f821f2396265201ac99d002a004c00b838d0e1a159449b8491135a40240188035076e1e0c85d896113321ff412982db07c1310e3868017002a004c2b28937139626848048037006213a4230843108822694278878319c6310a092c70d006e00c400b8015002604944a691d723aa13a42208460a3af005c00a80130aca24dc4e589a120122ab43bf833712be2f5c8e651d587960f2404b41259396268400b80150026159449b90090f06255461984f10e1a0494899c4311885049629c89a1006e00cc018846108c613a42b78125025a03c408091330866025c2db89c10e52474e1e487ce9887402424889ad155a150c5b280f1188547463c1895516d232a28e7c5cd0a81473600b8015002603c40828d8911f5472e08080968e1b402400b80150026159449b878712ba2e844ab8bdd17b2272c4d0870d136a45bc3358998a3632f745ba898f130e009c29187711ee6128c7bf8c68a2df12444d6898f130e009c0fe8d1b16ba105c20a8dd106020bfc3f187e922560c941ce839f101944ae24889ad082a105c0fe898f130e009c06f916f18d60a3c11c4dd1892226b40fe898f130e009c1908f3d01be31aa386c56509221ce43379009002e00540098565126e1e1c4aa8c3312ba2bd44e589a1155a1c348d88335092226b42ff80130426087c3288bfd0dfa27043e785b7035244cc04b85e513cd1c3639c89610ffa257457a8491135a01ac0198031006a0edc6e8824904260ccc5fe89c1079a267417e838d215a0f8c4ca81af1c6515963868565138200540098017139626845568111223a0cdc2d489410fa21e542b089e70f9544761db83cd1ae626722b2c0150026005c4e589a1155a15943ca8793223a23ec8958337067219b488a512b837a037c8048017002a004c0788117106630cc21985611299447661585658aca1c364ca856d00d200cc018912a8acb15944d285c31396268400b8015002644744a087d7004a402406f81bd0b561c342fd91cb022e429c21951cba01212444d68aad01e203d419b8339076e084c7a788a3206b34045fe4f4f837a261c0138e6107ce0e746bcc2e118291c364e589a10aca269400a8013002e06f406f911d12821f5c0129009155a263c4c38027120223f4484883716d21ff408b80f101ea0cdc1db8e6107ce1c341ce8d7785c23e2a2b2c017002a004c88e89410fae00944e589a1201212444d68aad0aca23ec06f81bd1aee240441b8d01022e03c481a83389aef005c00980150aca23ec0de911d12821f5c0128491135a00dc0188d770bf613742b08d7908bd35de5568013002a005c88e8941139626842ca88d30a1a159447d81bd01be1f5c80485b70b1a162c6bb8839114a045c83480f111aa0cdc2ac815707923d3a6bbc017002600540128af50ac212446bb89aca23b44744e5c9cb0ace42da8e4c5ff0ca147161df914d87822b526e9c5cd0f6d272e00b8013002a24dc8a688fb20122ab401b8031037a47146e989a50f0625544af8961186624143fe89cb128245a446984f90b7214fc2fd843109ba0cdc23083b722f2419c1c588d50f561ea41e687570fb9471e7308983114547160098017002a45348df91c3929a374e282855b1ba547063e987caa37f03c400a8013002e402429c8783021e279c4aa81a1186646f45c888d2a37b13e48d9c5b90a8104965568069024a07040ce8336a29b01a40198031226f15a48955009802e005400991b31296453419f8017002a004c89b8069006600c42b5912a8acb159480451bb802a46da8d9c0150026005c8d9834111d546ce1a289b9067e19b4888833f002e005400987930fae16a44a051b1955a0cda8d7c4f1115546a6304860b0fd146762c5913b89b21a72847c72b0bc21f3a72cc18703121eda6e8c2c905e9328e3e787510f9531663538ac093630f4c1ea8096892300dc01a8491137231644d889b50dc637424d8c0170026005462c908f136200dc01a87390dfe328c32386a72276444472c513b806a00dc65186470d4e316484789b1002e004c00a849113721bfc1ab8e5991d60ba43a280150026005c1a08e59076e316484789b10dfe24e44a28b690ffa41f446a83cd2339445616982229cb31ce462c908f136212444dc8037006a1bfc65186470c861a9c3ba8e59222a0d5c88851158426005c00980150dfe23ac11182e905aa1d1449e8d01194a2b4c4e04e59802a004c00b8aad066a0cf419f835906ae03c447d88eb05d21d1449e8837222a374c72c51158ace39664d08d89837a3622651c4910cc226e262cc0150026005c24889b91282328c4e08c59004a46cc88a8663227623aa62ccca31382004c00a8017128212444dc8aad00d601a401b80351ba2196c1da86a70da2190c56089b10bfa25bc4b3871112522da46ad867f0f6a316446a4ca3892226e40358ca3136a1f5432d879306ae46a41e983d505e6025c7ee8e591629328e65183b72361328e00b8013002a12444dc8739235e23ac4a09115006e00d465186450c1e26c48dcc6ff236946de16a8222a36b0ba41d08dfa994746cc8d78aad00d601b4009862d0dee1dec6518335067a0d643c587cb0a9a279a651c017002a01b4111809505aa) (ReplayFast.packedGroup 6 0xbfc1904027a22a0cda00bc7d30f9100560d0810e802700d48048491135a005c00a8013006608941ab8355126e23ec3bf895712be2dd45ee8bd70062268406f806900d60c840098017002a00d40198357126e0d5447d8031134212444d69009044a1dfc4ab8b7512be2f5c5ee80df00d201ac7bf8bd90bfe07dc01391b10c45009e24889ad131e009c20b8ae31006025e0278c1c80d7037c24889ad131e009c3b88523082e10542b2880118d2013c0db811c80d30e740ff8324806f13e42dc853e8063005c00a80132386004c00b801522d2234c01a803306aa23ec0de8357126e1dfc4b087fd12be24144aa8c3320122ab401b8031237e46f427c85b901ea14fc2fd859b08621374230823f0cd600946418f4e8067004c00b801500d6025c4a5850711a612444d688eb006a01a40fe835911f613bc01989a52012263c4c380370062009c0de85b9132a172c8de853f01e603d421884371ea21e3c2b3890108c62194333823305d200924cac013002e005403580971296141c469803500d223ac24889ad11ca2f6468d86a70b3242dc4a0878d0f49025e00b8013002a00d4034835911f601ac2778033134a12444d688eb0bfe402406f8097106a239447f8919037a045c3c7853d0b6e170c32789c10dfa44743e74753842615f6078833c80d301ac00b8015002600cc4d289370efe25745d0895717b200d42be85b911a6141c4d0806906b915f600b8015002600d42be894b0ea626542b490b68ea704441ae457d802e004c00a89370efe25546198033134a01ac277853f0862257c482895d1742255c5ec80370062146403488fb0ade06f4725845e80d700cc4d28017002a004c47580370062267428c84f10afa26d449b877f12ae25544af8bd91866241403488fb0ade06f4035853f1c1a17ea035c0170026005424888eb006626944ce89b5126e1dfc2be895717b201a447d85190ade00dc01885b70b8616e44e0806b0862117c231866f0eba1d4c3e349b5806626944ce84f1002e005400988eb006a40241ac88fb01be06f404b88e511fe1e3c2d485c31282270488e87d122451e3e01a8037006214fc2fd843109ba117c3c78460933b004c00b8015228d225e44b83c68afb00d48048017002a004c4318ba112ba1e1c4dc835911f6037c04b4069892226b400b8015002623ac2ff803520120d6449b877f227e07f44ab8b5d17ba01a224bc2e303f608ca035c033134a13c424889ad002e005400988eb0bfe1dfc4ae8af512aa30cc5a0895717b2257c804898f130e009c2a18b650c9e03d407982171ea22aec20a8821115a188c24b867308e900ce03589c119c6143400b8015002623ac01a9009006e00c40198707136a15f44dc835922c623ec4d081bd01be025c41a88ff239a15842a98e4d220d15f624889ad002e005400988eb03fa17fc01a90090efa1dfc89f835d12ae25748a98bd917ba2e844d08b5d00d3025c2508415225615946e84033933a338c62185db23aa01a48868035201200cc018857d020a38a62b1812e98872674671850d006a310c8ea832d08821562621cce3006a40247e5857d802a004c00b8491135a23ac2ff8aad11f60d748b189a101be025c41a8919239a15f43284097892226b40fe8bd917ba346c5ae832506420a541cf8f8c80d7338c4ce8017002a004c4759009155a01ac1e685dd18861f2c3e786fd1fba46ec012833d020a23ec7cb8e290716436c1688097211e09ea7cbd009092226b400b80150026228c4528bc91ace1e1c62b89b90d761f444a0499d99c6005c00a8013133a23aa714c017002a004c47581bd12a60f8c17483b7136a310c7ee87ce933b26748048491135a26145ee89570f0e26e400b8013002a0e342b0803506b223ec450888715ea38a466389c09c53143424889ad0bfe17742a8855308620cb4714864e99c7338c4ce838d002e005400988eb11a6338c4ce8491135a17fc8048491135a005c00a8013130a0bf47cb8881128e26e427991649c4b0edc3e54ce38026005c00a88d3092226b44758ce3076e0f344e081fd1c4a2cac4858b691719389600a8013002e23ac01a900922220d648b188fb1342037c7128979171938962798491135a07f42ff898f004e2f645ee88ab16ba0c9425084150b420e747125111802a004c00b88eb006a402449b835d0efe255c4ae895517b22f745d08b690f6e16dc7a4916f1341338e00980691886057400b801511a640246718bdd12ae1e1c4dc91630b2a2682671c017002a004c4758035201212444d68aad03fa338c1ac916311f6268406f918f06493e3624889ad131e009c25084151c4b15946344ce3955a00548d18e250445310e5568015012204348d249cb821a0cf24d8c3a901b60c924ccc22305aa460a386c4f9239d15964c38027060201b617f87e2806b005c00a80130aca24dc3868035222223ac804878712ba359c4b087fd12aa30cc4e589a1133227044d889a509e244cc00b8015002600941748491135a00dc018806d08c213743a58d6b0d4e1aa437e890709da01ac00a80950996131c3e786a1079a09e24d8c017002a004c01282e9006e00c403689b108c2118c26e85631ad613b447d86fd1fde132c6d849b1892226b45568431088226c419a821316c9266600b80150026159449b870d006a009488888eb201212444d6878712ba359c57a8d75006e))) (q (q (ReplayFast.packedGroup 6 0x463e149831900c231a445589330c3a073c364860d0fc5460e1808ad8a2df014c23051698a0a15742964eb189fe3ac276ac581031a059476a51658f521e941d686eaa2c7243c44290dd0c4d456e2fa9178a2a71ed45b78e59056e2aea8a8c02f005a18aa8a3c99313f22042899c06112661b22895c78115f2322288bc507222e2e42891c0c913cd44764fd801b003a006447d51158ef20cd419c81a7021d4416233910508c5444e0be80eaa2231f2c4f3833c969f01940318b4ea203270c04c898d0f56330c1c58a1b1ab30f8c6ac83e887f310443c1895f120a2f5c4aa8c3312ba2bd45d0895717b206f428c89c30132021c042898d011214d40688117023a03d407983f9141e13e42dc8deb1f02127c2cd84191172201c4c3804e87f3104429a81bd0f06257c5eb80d1022e03cc4aa8c3312ae2f7428c89c3131a0fe42db849f1f02106445980310fc53e061f68f8087f32e4408883f8a1ff021c042808909de141c29f85b9141d420e208878712c21ff40de885b12aa30cc28c89c30132021c042898d01120fb487f80d10a6a142c28485071192283c0e385b9015a05bc84150ff87da1e1c4af8bd7037a270c4c68117023a03cc24f8419116622e43f1880703e6013a85ec4111e3d42de353873d20371eac1c583e88027004c8805009802643fa7eec01321792e760098b9c8db7004c36d4df1802637c27eac01320353e7e0098f9e9d1b004c7464e9b80263a6a046c013011927de00989f69d17004c745408b8026022a022c013008926f600989bc811f004c04740478026011a741c0131d05012600980489d3f004c74f46e780261b9a6fbc0131bed39560098e548dd7004c3754b2380262c8a03ac01300e92b9e0098ae6958f004c5634ae980262ba27c6c099131a3d3e06f81bd00d23a1608e8f851006013a5dfc5a91446169c2d584f1068a2dd45ee852307da2efc1a2878512aa13c429185a70b5602644c6830106420c7c14880611172106c30f8946977f2efc4e18099131a0c7c19282ff13423b92706c7790b21338e45585af07e216b42d48e3891b3004c3bc80490086232446c86a71faa23bc8048ce30ace24dc70680250efe255c5ec8e370a6a11846dc87590f5138360098fd511de012467190090ace24dc46c86a7008638343bf895717b238dc23084ad1fb9338e8048567002640247ea88d90ef2232467187a908b214d46dc817d158e3d3a671c013008a01246718013201224dc7ea88ef11b21d5c0128f8d0efe25843fe895717b21a9c3ce85190ef2231444e85391d0a15c42ff8b2b0ad2116431188fb0a6a06f41a8885b093e23d40af80eaa013004c7ea88ef11b21de40248043119214c42968411095e40243758ac7004a3d3c48387a91fba119485b8937218f2e1c64450b78026022c02280430f16070409980eaa013004c46c87790a5a12bc7ea84110a6223bc3538049008603a40be88fb0f523f742328757004a465c48a8aeb0ffa25743bf89370fa219b449788eb05d245447f74fdd80262364047875909d93f563bc8fd520ea24da7eac013011e236436c86ed091623245ce8779008a01247ea8b37085614d40ba85911d093f5600988d90dda023c36c848b120e1de402280490ab2162c4a688d309f20bec3bf894912ad3e3600980450ef201242ac894d11b21a9c04788c91f1a13e4469858d0b1612a42458ac702ea14d45c38e369f9717343d94f8d85f63e3448386011dcd3e36009877911b21a9c4648ac71f1a14c429680e9082223ec62f8f9792ae2f648cb4f8d8026232446c8ac702be01143bc80490ab2253435382fb0072231444e85690efe23ec4ab895d12aa257c1a58bd917ba359c6198bd71c6e14d406881750aca00c4190858d03fe234c2dc91bd0a7e03cc21b91030fc61c2c7cc8c689c6f10448cb4e0d8026186c39c88d90ef2011c046804311921ea41c582ab1e9e2b1c574820f1c6e05f446a8e0d0a6a42ec22c824d11d53d3e15587790dea37d42138efd8a5a14d42b480ea99c72cdc4a64c438ad204ba556c0130ef22ab246cc7a50f5623643e88013125e1de404580451192159c298852d02fa109c03a81c101d60eac716800711a92366009808d0f56392c62188d9004a1de43bb808f126e338c29a84110efe255c5ec8e4d0d46241c644842b11dd393625384889c970a748ad4e3785460bd2706c7790a62338e77e8e0c9887004c04587ab18861e9446c877919c61f443e189370efe255c5ee8e0d0a6a14c400982fb126e1dfc4ab8bdd07160d1418e81ef12c21ff40238043137a15a447d835d037a11641f482db049938361c582fb1ba303441a2831e99c7004c3bc808b011e1f742f88aad8aba3a0a46cc01301160114024808f0f4a1eac66187d7071624bc49b9151155a310c2f888d9238e23ea621c7790b1a2c1456bc17702b52ab6497915111a616f47ef49c192f62f2488949b9853609e24dac4b9218d26b627985bd167926962eb83c10f75268620b841515ad267628387ab1c6e14d24cacb41086e11d441049878bfe12440db878f130d263e2a184c10a8106de595894f036d261e7a88abb04660a3c571478f842e3f54328456581ea15040c48116892307ec0dbc1f315b101ae278852303fa00c420a8321064a1dbc18081710c4a1fa414a880c806b17345db40338026011c02282fb05fa36ac46a403183ee) (ReplayFast.packedGroup 6 0x1c4450b8d3b076e1ddc2fe89c30132263435386910f42188c312838b02e20a4424f83811e0a280a655c6f9143e289c2db8d190ff3183c6bf45498ff21e7465585490df2287c50986a70b6e17f43bf895712aa2f645cc8c330c46473c8f28a0a8a9302a405186110cba18c423084670a923a02655c06500ce1bdc30786fa8ff335243fc8a1b19561be450f87750cba19ac50989ff239e16a45058a070a5a15a44fd877f06a6255c5ec81fd07f22d728f3c8cf09c9473e04380850112473a8f1c6f91306287a3fcc08900ce478c8f38a130c1e1844309848b0ff223228f3c6f9143e478c50585b70bfa1aec3bf895712aa2f645cc8c330c4647967c0849f013226342d485af083222e486a8060a3c73c7c8eac5a9140d35260438085011235248e7c5dd1ae316645074d4988221be450f85fd1a92284c6b88a1b195619ac4ff8d7b8efe255c5ec8d7583fa189a6b8c6f9143e10442fe86bb18c1352620180890c1e184c3178dbf119232ac50d87f98156183c50b8a0b0b6e1dd404280890bd61fe48e74cab8152029c3b287bf0ed51fe637c8a1f0bfa270c04c898d0dfe1aac3bf895712aa2e6440b9049208a19fc21b825f0fc51be63ba80a90146022437c87f91426184483a85610cc2281c22284610c62352469f8c8d195535263fc8a130c1e1844044877520ea281c033848b010e02148eb4d118b2a283a5f3c5b70b7247523fcc6f90ace1fe450d861b0df202a4051806723c215843338be6980f170c5134be797ce10242304bd38d2a162a3fcc6f90bfa1fe4603856117a5301e50b80d71a912f4e3fc86150c361be42b38be70cda1e244ff8d1b0d4e1aec64547f98c361be44e18099131a244c48a8b7d1116159c50385610ada282c4fd84f101be16ac2d485230ff2288c30b861511922f9c055866d0f1226844ff87a9068e24461c583248df31dd45e98a070a5a100c6038a130df2286c29880d1082224442fe80a9014635c430b88c901ca27ec6ba8a2723be2edc4bd890f110a34041a191cb180a07f46884d758fa2288c35d8d750c4535c66038a130df2286c3ba8bd3140e14b42088911142e35c451387d1144639b46bacaeb12de2b0a6b8c6f914361bfc6038a130d5202a405191df19d225ec4be8d011ace35c462b8d11886235ea603c77517a641d450346f98eea2f4c503852d122202a4053808701121f5437c8a130c1e18bc3188d108df3019c3ba8bd3140e14b4201861b0cce1e5c19f89110faa289c3eb8a230a6202a4053808700ca02246d18d75180e232430b86f91a21301e511806500c602fc07289fb076a06f41d08ac1180e36dc1f14d758eea02a4053808501121a9c3588765142e1a5430b88c9017e02f42c885ef0aa52f4e05480a300ce14645e991e11aea441c50d4d7580ce14645e991e1142624446ba8a270fa232aa6bad1df1aea2bd44be8bb6a3c3100c2174d758152028c6ba845ea3bf1dd404380850112019c2db85c3141615442a985bd18ba1024507848b0b1a185c06288c898bb1dd462e4bd38c1e244405480a70146021c0448bd314361f5432d87370eca18c488351cf9406439e0ac859097a72f4c655c5a914452f4e48886610f2e183c50b86110bfa02a405180890fa2289c1ab89ff05d2119c2328631086211143d58cb50a720e2c49087fd12a63eea488c7910cc21e5419f87910eea284c6558a230f521e941c586a71222281c29890e701a22454336888b19e227fa488ca130f222f4c50d8cab14461e943538911144e019403386f50c2a02a40518519085e19b422f89ff0862346c5fa8c04995724445138bd314360f6450949118f2232ac4884d418152029c35386b11a8141be3908a1699571e443308a1320de288c3ca8cab0d7617f40fe8625239b2bac4b78ac0a0df1ea43d280650e72019c3c8862d0dea1a245a787c8a0a737745058d6111ce284a75fc4f91d92374a689c30713de1dec28588c899d70bfc82945298152028c2e1877f12aa2da4619852919d6281c278853f0862119432e8bb7143533ae29c8b4d0cba10ac50d8ceb0e0e4122294c5c314261dfc4aa8c3312ba2bd44ab8bdd17b214e43d78089010a17c42ff80a501461df483789fb23b214a475f853101a2344c0788133067e00c48e68ceb0822189c0fe835513fd344e3bf89551866255c5ec85ff0152029c2a28d1919d61bf438384111a26286a294c0a5014613bc87f854119d603c42948c429d7f17fc75f86270f5e14e40fe89ff169a19ac3ee51cd98662da44e18099131a14fc2a28655209213f427d82c10e362fe43f48191103141be509877f12aa30cc3d78539010a02242f891d9239a473c75f81110efe255c5ec85ff010e0214044862723b641bc50751dd80c22b8c4688abb1cb240ea8edc77f12aa30cc5b489570bfe270c04c898d09f2374c3868d5f115614fc16180f501e6073488151d9810e02140448067140e13c429f8ceb085e0ecc20091d78b2a47562c58a0ea39f14c48e6c77f12aa30cc5b489c30132021c042898d011213bc28585070a1243fc2a088c9141e03d407981c71ba6357c1619102a397189c3b78320a38711941fe8466a37f111420484050d3946ee354867c804f009c19c51b184ee1a8a8d2c3cf0e5a1f3a8d1c27507020b5c34f5093856a424a892cb2d1866412429f85450e361db427d84fd224941265968c332091)) (q (ReplayFast.packedGroup 6 0x152451185fd0152029c65a864f144e1bf43e9876883c326745058a170eea1fd429880970806104437c8a1f08962cdc05e88c903c2079c5e9866b13fe3174575895d1e01317604b84110c66284c2fe8d74933b285c3fa80970806104437c8a1f0c66284c2a48a230bfa14a4513899d0c3207840f38bd319861a9c6304bd38c66284c37c8a1f014e028c50d866f221644aa4cec7f50a722d323fac633012e104437c8a1f142617f43fa80d710371dfc57c86268feb1be450f8633012e156c505856913f611642088a130eea17f405480a7010e0214044877f12ae25545ec8b690c46189c35387f5144e17c42e18bb723b6286c5078bd30ec91fd62a48a230c66284c37c8a1f012e10442fe877f12ae2f6431186a70f560e2c31381ef12c21ff44ae8af50ad227ec22c80a7014625d450d8351037a42dc1f4865105d2084c63340978c66284c3ba80a90146022429a852d0fea185404b84610acb3c7c2224097810a021c044881b141e152451186330eea14d4509852d0fea185c30a88c901ca27ec37c8a1f069603443bf895717ba00c44af8bd712aa30cc4ae8af5017a02ac4e18099131a26742ad8a0b09f215942dc853f220610dc3f18801012e25d48f5871d144d025e31986f9143e1dfc4af8bd70cde089404b499d903602140448f1f0bd5206e2a48a230c661dd429a8a130a5a1fd430b8615119203944fd86f9143e0d2c3bf89610ffa255c5ee80bf0eee1644347869b133a1eac17e838b14060e241db8e608c6b02a4051842b08c118ce03380890c1e184424587750152028c04380850c66162c507881b0c6a1114230842b0ff3165450346358c1e285c2a48a231036317450d86ff010a021c044877500ce184424586330b16283c37c8a1f0bfa02a40518595140e34943c0895d0c6a2bd43d5864f0c62337a319d1e312f61fe430880890c661114033860f0916184c464854914461dd405480a3010a019403184610c621eac2f5859102b20eba319c5b723c625ec49e86f9143e183c50b8549144617f405380a3010e0214044881b18ba286c37f8bb7144e17745078595140e34943c0895d15ea194410986350f561a9c3198745049a354231ac5fd0df2287c3078a170a92288c62e8a1b0dfe1e044ae8af50ca2084c4ab8bdd23c624f4451838b0c6a27fc6b582e918e317e41f446358eea029c0518251049a07bc31a8cb30a69206e8f1897b0ff318b43fc881b1435317605480a7010e022437187650ed61f4c39b47f980ce02243078611091615245118cc3144e31743fc87b29037206c33289fe90371524511862d0f560e2c2fe86f9143e478c3bf895d15ea183c50b86ff0ca2084c32788a30c26184446480ab0eee270c04c898d1cfa085c174834f07d20f840c383b722060cf40858a0a8b4705641c345498df2287c5c387750b4616a4503852d0a9231c450984030822206c2fe86270c461aec3588a1b142e185c46480bd0aa632445a64c718eea3fea635c6b10c49206e2d187750a6247522d1c5490eea021c042808900ce168c30786110c26122c464858b141e206c4fd859f140e03947fe481b8df2287c1a58085010e02243ba854900ce168c30786110916162c507881b141613e437c8a1f0c262324032827b142e1e743bb80630f06167c4ab8a07129210ac29a80bf05fa280c1da83869037021404380890eea152403385a30c1e1844245858b141e167c2ad8a068b47152437c8a1f010e02140328089142632ac30b861511921dfc055895717ba206c19f820f18e2168c50385b118d6282c2b189fb01be167c5078d2b14060bf41cc831e98d71be450f877f12ae2e6486a8bdd16ea446406f86f9143e1dfc4ab8b7517ba2e6486a911901c213c44ae8ba1138602644c6918f082a268463e8c6b13fd463e0708bd90bfa270c04c898d0c46189c35d918ea23313c44e18099131a00c429185b30b6244622d1c089010e02140328cab0c2e083c63886f9143e284c3bf89571732206c19f90d512aa30cc4ae8af517ba185446480ab0a921dd42fe853501a202fc05e80311722283c2ad8a0b09f222ac17e8a030b461ddc2fe84f923de195429f82130b9a0cf41e68a26a3df270c04c898d086e47b63f185af18d147ae3ba85fd138602644c6864f0ca210c42ac8a0b09f2172c21b85650cd63d444ff4c7194261be450f877f12ba2bd44ab8bd90bfa02a405380a30822188c31384590d4e1aec0fe8a1b13fe31c43b24d498d76286a695c77515d931f637c8a1f0efe257457a895717b217f405480a701462eec66e8a1b0d4e19ac2308d2b0ec9206e50986f9143e1dfc4ae8af51742255c5ee8bd912c2185430b88c9015619c43bb87750bfa021c032820f1a921aec36286c7143631f44ff8223069226440fe86270f1e10448f4881b082a281c29a80bd0671206e4c68099101a270c40d82150fd147a65ee83a923cb05bc192481b938602644c6880d18d21fa443582ff04ca206a6bfc10b0ab1352637c8a1f0efe257457a895717b2185430b88c9015615243ba85fd1386029c0518099010e02144c6808919ba188c68d81ff03ee104424f89ff0492084c32a83ed0fc631a42d985a5140e283c29a80bf0b1932ae50986f9143e17f450b80d70d6233722a4c6f9143e15245138cab142616dc3ce80a9014e0f643bf8a1b12ae25545ec8b9916d21ecc3db8c170dfa) (q (ReplayFast.packedGroup 6 0x3543bf895f12c224143fe8193144e025c35387ab19860e2c50d811513f606f41a88230822b04542b181e084631d042fd40978c66284c37c8a1f012e281c08a877f12c21ff44af8bd712ae2f640f085fd138602644c686231656105c20a80d70ac6185c30a89fb119202ac2d581bd06a206dc42d8521101a0474402804e832718cc50986f9143e025c50381150efe25843fe895f17ae255c5ec81e10bfa270c04c898d0b56158c4fd81bd06a2169c0c986231656105429080d710b6047430b8615101a232440280ab036e013a0c9c6f9143e04540f085491446025c503877f12aa2da44af89050b56158c4fd8351037a25843fe89c30132263435387ab07160f8c1f483bf07820a3c7594189869642b406f8230822b1be450f80970c661dfc4b087fd12ba2bd44ab8bdd16ea04540f0806723c2152451187770bfa02a4051845f0862153c32a821303121eac0c9833913f60e2c3bb833f037a320c1f141938716025c50386331426270c05280a30132018c4c68133025e0cfc0688cb301da16ac18f80ab0ee2268429141898bfa18cc37c8a1f012e1dfc4ae8af500ce478405480a308be10c432a864f022a10242338097140e078404380850112062430b8a170e22289c2ee8d10831318cc50986f9143e025c503877f12ae2f643538b2b039217f431184150582152451189c3131a186446486d3015619bc3f28225234104560f087750aa2154c2048115012e281c3ba8087010a022403388c90c2e122c8eb41158216078206ac63314261be450f8097140e1dfc4ae8af512ae2f642db81e10eea17f406a81ef022a188c20a81930bb2035c0c486170c2a07244648655086235fa2ecc6fd012e18cc2db81e10df2019c8f0854914461dd405480a70146119c8ef8553144e26743e387cf0fa619bc19682488313257457a8193098a25843fe85b703c214e43198a130eea17f44e18099010e02144c680890ac6035c4fd86170c2a232405587e50fd222f421d8655058220642df8189141e1a3c2c541938b6e078429c863314261dd42fe89c3131a193c3288431098210ec0e48551117a035c3f286170c2a02ac464411581aa18cc50986f9143e1dfc4ae8af50b6e07843ba85fd022a193c21885590aa22b6c06b4115898a1a9c37c8a1f012e281c3bf89610ffa257457a85b703c214e43ba85fd1386026447c8655086215442b18c0713f623dc0c48abb0e3a176206ac63314261be450f8097140e1dfc4b087fd12ba2bd42db81e10a721dd42fe881b19ba105406a86550ca210c4260843b0aa2301c45e40d58c6617f437c8a1f142633743538097140e206c20a81930efe25843fe895f17ae257457a85b703c214e43ba89c30132263447c864f0862130421d8551118222fc2b1880713f6062440c8219042e004402780d5037a04520c4c54914461eac1c586f9143e06540c4835107c523e616088f9032a062463085c9144d31862a48a230d4e1eac1c58cc314361cf41f248f9898a14e404b8a071386026455d880f11f2301c8ef85d98b2a1762603c54914461a9c3d5838b0df2287c2b189fb180e286c6618a270f620d446624c07812e281c3198a13013226343fac6bf1f09064e3198a130df2287c3bf895d15ea255c5ec85b703c214e43ba85fd138602a4053809901e2064c2a9855908621024228864f0caa1bf426282c1103220bc3fa8cdd0d4e1d9407e8a1b0156312c30b88c88feb084c04b8a070c66284c4e180a7014602644c681ef049a37cc4ff41e181121fd43198a130df2287c04b8a0714161dfc4aa8c3312ae2f64278806723c21dd405480a3010e0214230845f03c203c42a085b7180e286c625861718c218544648a0f18cf03142c64c61812e281c27891b2980f18cc50986f9143e1dfc4ab8bd90a92288c60387a50d4e1b4c6694c078fa6301a4cec633142617f4043821303ce194411186fd0cd60ccc50d87cf17fa289a3fac4090889078637c8a1f068a282c0f087f50a92288c31986a70f560e2c50986f9143e025c503877f12c21ff44ab8bdd09e21ddc2fe89c3013226344ce881b064a105c20a90d101c203643f4833d101a0edc62ec28f07c126763198a130df2287c04b8a070efe2554619895d15ea255c5ba895f09e217f44e18099131a035c310829303ee19c429184a301c203644068c690fd2230c2ca89948feb18cc50986f9143e1dfc4b087fd12ae2f643bb85fd0c462cac19e86331426035c30b8615119202ac1db8097140e18cc50989c3013226348b089a083c317f43198a130df2287c04b8a070efe257457a89610ffa255c5ec854914461ddc4e18099010e263410981e70ca2088c335823f14360cdc62583b70c2a23248b080ab03c22cac4d0862283c31a9c39e87ab07160f8204bc6f9143e18cc509854914461ddc3ba85fd0152028c04b841108061fd429880d103c2185c46480bd01ca27ec1a5878112ae2f645ee86230c4e1a9c0fe87ab13fe0e2c18f82fd140626742328b37141614a451383cd17a70cf411f8336933b18cc50987750fea14c404b840303c2185c46485fd0df2287c20880e513f60d2c3c0895717b2189c0fe89ff00ca083c05380a30862112c5b282130499078650b87f50c66025c2088a130152028c4ce8a0b03c211942188bd314361bfc3548dba97a71be450f87f50152028c232843117a62bd44ae8d4e97a7) (ReplayFast.packedGroup 6 0x35c26d4c3e307d20ad41754c1d90f60baa2b2c44508bd08a606e81b31436186c2948a2712ea39bc3e987a50d4e17fc05480a301122cac31180d70822159422f40dd940e06cc50d8529144e0fe42ff8da9143e0d443c2895f17ae257457a8975142e325405480a321062cac31180d708221054233845f0cd610c44ff8655129e07cc11480dd1839420e2948a2720a71a9c6614da98a52289c4ba90530fcf199c6d243f9a3aa288a0d9c1b314461aec5dd83f90e721f7c0f78d1b0fcd0fe66d48a1f0366288c2ff86bb0c460d442088087010a02242d48599140e283c78f850707f136a60d98a230d7636a27c6c9c3013226341a183a1218a47b20d9c529144e06cc50f87d10f4a1a9c6d4cd1b13fe2ffe1ab8bfe8c671f4419f8da883670d443bf89610ffa18cc0d981bd216d06ce31981b30efe2554619895d15ea17fc59586231f1a195484190bd14153e36208864d21fe3c7c1fcc3f9141518ce0d985190efe257457a8d670bfe47243278f990c66346c31187451fce0fb41598be78832215e4598857043518ce3bf895d1ace3e6457a85ff0c9e47244b087fd12be24145eb895717ba270c04c898d0d4e1afc3d5838b218a466c0de8231233239842608195219620648818c85105e03f20d9ca070c661bf40d986a717cd06ce3bf895d15ea47246b387430e8a138415981b297cf1dfc4ab8bdd16ea339406f81890c420c92319c77f12ae2f74503863312be2f5c5f38d1b1f192f9e503877f12be2f5c4ab8bdd0efa186c39c80970152028c35386a9142e1a741d984610cde08947c64633940e1dfc4aa8c3312ba2bd42948a270bfe025c04480670862195432782c10e121bfc50b8407087e06cc353869f0d3a12242ee850d215906ce3bf80df12be2f5c4e18099131a346c59581ff1f0a3e2c40181b30c65101e50584f10862021c04280891416111429f8407080a2f9a464c5110a1e2322737c509083e14b47378534a1ff141487f8a0aa15b42b42c64fe78c0a07243124c7398e6086a7cbc3b7079a419c5014e1f8c021aa466e4d358b8e305a67fc71d0f6a0afc8e44cfd83de24363bf890d12ad324e7cb877e9593008407547f99a061eea294c5290ff2282c69a8063192637240758505012e3d923fcc5390a521fe45648c938ff214a450385a91b02288a564cda319fd14a65648a0b0b86287c3bf895f120a1fe438d871d0e0e286c3d786fd0e22285c7f3895d174225546198529192633f42fd8b691c3e478e1e08bf89c3f270c04c8e1e99fb270c04c898d037606f40da8819102a20bc63480b70c9a19ac4ff834f092d324e3bf895f120a413c0de89fb0ad2169c5034ac9943e1dfc4ab8bd90bfe478c311849f143e1dfc4b087fd19fa27ec1a881bd12ae2f648f18b2b10b6257c5eb87f90e3a1c6c38389c30132263456485c90f62020c40a83e707c621fc63482eb02da324a564ca1f0efe33f44fd895f120a1fe438e871b0e0e270c04c91eb159247ba759c087010a02242db85bd141e3acc2c651ef837a40ea8f5ca1f0efe25545b491d8a3c7287c3bf8cfd13f606f41a889610ffa25545b487f90e0e286c38e871b0e221bf43d789c30152029c04c86a709461d9c3ec879d23be1b2c49691d91029477e147829507d133f63fc87110e0e287c082856319fa1dfc4ab8bdd17b217fc05280a301322634097813301a20d5403489ff03fa44fc5ae832509420e7c1d08f6a851b0a3417551d98b92442e1e087b69be72b8c6c4c8030099083e885820e9aeb34d403183070616280c07583bd1ae637245034b4d81e204146c489fa8ff32d341de8a030ff2287c3bf895516d235d46f94eb3890e42b26bac087010a02247138eb28ff32d341de8a03060e0edc04b89c3013226346ba8a070ef647644bd890f11b6221461a87f9086603c419b833f06b20d5c4fd89ff01be169c03551d9860e025c3bd8087010a02246548eb3941614348ec47f98ff2282a6baceb31ae947665078fbb8b7a1eca6bac307012e1dec65dc307010a141c2858509197623241c481e3066a0cf41ac810e969b17fc5f98a1f1f76282c2e187bb12f6243c41b8865110a30d4680864f086210e421b87af011202142f88a0b0bfe02a405191d9140e159c5a6845f0cda10446ba89fea3b3170c30d89c30132263428c84f1086616ac8ec856d13f60d0c63080f30b4e261c7c64fbb97e6287c29c8fbb0f6a26043fe87f91be641a450147f9810e0214044850d0a0a1fe450751db8a1a36328ebc6bf18d146ce48d8650a31f25ec61a8fb09b031c1c50d87d71b01446628a85131191442e05380a304a6076c12850ad810a018c856801f04ee056a856c08700ca23240ac82789fcf02a405387690eca1b4c3ec4ecb8da61e92578c6a715e13ace2828df3812e36326c9c159172135fe13c81929aaf007c0ad4d518f6e353e0c885409a5702940518063026a04cc05e80ec9a4f270c04c898d1a4b0b846ab4cdf8d86334e1738744998b0cdc765833a9967078c1c44cab8a261dea63ed15307c5318607a85d70a81301e2628fe6976b30cc5b48bb495db14545764adb877e1c743da499d9c22283a47cc0cb1b260c3446444b9897213143a148f78e02356a3a0c4870b151be65c18ce88c67013c08e45d985d2152669383e083c30ba41f441938e6a1a7a08ac6070cfd03563838bf2812f152451186f9143e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f745be89570f06287c29489fb01be3514291409980ce284c04b81ef0c8610ac503864111f2285c4ba8a1b08221a9c7bf80990312287a04ccf7f03de270c04c898d0a52329c4fd89ff037a037c79e82e9192e20d4450893b022e3fbc0c882de83130224043808500ce284c04b81ef0c8610ac503878312ae2dd42108b57082216545078e11141613c4291831b012e019c50981ef0c8610440448087010a10ac503864112ea286c3c1895716ea06242ca8a0f0b4e25544b087fd186610845ab8099131a1dec88c81c71d66216c1f4880d05d2461a759c1c70a3a03644e1898d036a17d429f9001105a10dc3f24d279bd6349c1f4463d80ce284c0f7863d1b45083e10786a723aa019c5098097181535063c3838b12ae2f746d748c9812e083c6a08ca90d4e285c50587b30d3e1a7475982771191325e5ee8b75138602644c685230ee2169c2d58c97064115960338a130152028c044842b1c6615a42b24e6f92aa2da46564e3380ce40945094e0d8216009a6c3c6a711f2361c3a24df39b1a280a6d1cce5063936462de8f129a930c343bd4d418d56083a689c5050ef532f62d78f0499630c741928c4b8602038a615d16b0e8523e60338a130d4e1b6447c4c19860e0f3419a498f803e03aa4bac06714261a9c37188f9841e288a473c02102b517664ae8ba1013226341748d9f0472126c6f9420f841e47522a1c399138914a60338a1307f30d6416e420f80ce284c56c8d65143d06ce8878c5e81bb0d6c3cb40d7860e2f7a061c65b0f2d019e2948a2700ce035c0d987d11446030c4b683f900ce083c06e89fb0a4f0d6c70140c380ce14a451380c303650fe687489fe8367019c06e89fb1df206cc1fc420f80ce037465841b380ce14a451381b31bba282c4ba80dd13f6239c76c41b3943614a451387a90716035c0d989ff03fa083c19f90e1114624f42ec420f80ce037461589fa8367019c06e879b13f5035e35380d711f2322a06bc0670a52289c3e887d51a92288a061c7d10faa06cc51140678a52289c2a18a1f00ce083c3bf89551866255c5ec87d3143603744fd8097014a028c04380850112030c096813501e204146258a0b237a283c06b877b16ae36442438e0c81af0214043808901ba27ec2a180a50146030c50f8529144e019c107877f12aa30cc09680f1020a282c8de8a0f068a25843fe87d3143613bc283898f0a82281c2e2852701c2035c35386bd0bea440206bc0e1143e1dfc4ab8bd901ad149e06e89fb014a150c05180c3025a04145058a1f0a52289c033820f0efe255461980f109de15042e28085010e02248de8a0f0a0e281c4c7834512c21ff44ae8d6712ae2f743e98a1b138602644c680691f16169c2d585f50be60b8460c91008187287c0448087010a0d142a1877f12aa30cc4ab8bdd01ba27ec04b80a50146034465e877b0186149c28385050266283c50580f1237932f617d8cbc8a4f149c0614543943e1dfc4ab8bdd0a86280c06e89fb06aa26144ff4543867e287c2948a2700ce083c3bf89551866257457a8ba112ae2f745ba8bd90fa6286c06e89fb138602640438085131a02241aa8307079a27fc0fe82e90466084c19e80f1024204140948a0b237a283c8038a07210a13c47d8806b0a86171406c85ff0f1e08548814b399672117a648c4350c9d083e033820f0e721f7a5dfc5690a61083e5118a1b041e2efc50f83450742324450f878712ae2f7436286c701ba02644c691e9063a0c943f883010b52318e41480e2977f2b6450f4b4f84ee1a7a107c20f0a52289c05480a70d4e1ac48378764841f083c31989fe841f03744fd861b014e028c0328355041e094a033ca1f00ce2d3a5afc50d16bd2d3e51188f915b30e848aa4633874243a487c4067943e019c4ff87a50f521a9c1c5863280cf03744fd835500cd035e06c89c3013226342d385210c56188c0ff81f70c062b62033c34501ae318c0338bbf1709019e2948a270c36025c032806300ce1e943d486f5169e0ebc1838d131977087419a4bbf81a20d1406e89fb00c6281c69580ed0ac6048c0608a0b0672084c5df8b6498c70d1406e89fb014a028c719813501e215a42b18787140e282c4ae895509e2359c619898f1f6216dc2e28529144e0d1406b8a1b0f8e1f2c37e83b71d823e643a2918d1a4d18ce1a281fd0f0e255c114cbd917ba437a06bc529144e25d450b86010152028c3bf895717b21e9435386230c4a104406b84670cd6346c4ff40dd8c66288c1d082290c66288c47c902301b923e62948a270d76350450d4633845214a451380dd15d625743bf8a1f122a1ff40de87a90c660e2c1f183b71116019403183af18c607f447c89fe98c7025c18e832505f6037c3bd8a070a0a32ea47ccbff04530374575895d0a52289c11487d118c508a606e8aeb12de25742948a2714461dfc50f87d503672b0c50d40dd8bfe14a451380970366286c1148a2301ba23e43ea8a1f0efe33744ab89610d4e1ac45ee87fd142e1c8434e83511446021c042806500c602241da83a116620c747cb859914060bec3e78a0f0b0e0e0a47cca230a52289c6a0862481bb14a451381b3143603741148a231cde06f404b8099131a1dec0fe81ff03ee0d0c1d090830b5a16bc571887b1b52228c4428f8d07d623e42c691cf1782368c50f5083810e02140448d709cdf021c04280890a0e) (ReplayFast.packedGroup 6 0x144c03a847b0b153e36031801d1fe13e0e2698b509caf06ac72b4f518bfe206a681c7bb1a0647223fcc7070ff22ff279ec6a30d3a0b4413c4f1385ce3e0a788c0630036006400e88d49e1b1a7478686a09d17018c3908e8b0d421f24786c6171e0b0b3c13c4ebd8dc61e92241c023090609ea759c10b06793ab6010810e9a5706846954ea783563a2274fc4410aa13a260d1858c9c9713843a14e3384be3af2714d0eb10d631a26f9c7270f8d372e10991c882130424045424580c609140294adf8bfe2b7a6d6c1b51829366612a867e9b0f356c61f91588f7b22ac4bc87bc9b030a9c1c04d7598d221ac1304d659d5a45626b0ca5903fa28fa69fca5d0d762962695c0c502b5285e03187cb142e1f1a693c06300323f7267bc271070133462c58ccd898e12942764cb98766162a65acfe91a61327606f83431939329e0e081c302f201440984c979c5a01440e081790261322e0be83b497d30d5c1c481e304452e2e12a86a496af26145f2907c944f0f4c5134b4d8bca1cac3e34a278e5a1f22511c2d70e65287e031801b003a00644a04a1b88c61194255842e942f069c58b4a1394ee29ec52183a10d76372a505c2d500cd281e086855280cf018c0334a0380c6179c751801b003227fe0238045067927ee112800693af1ad466849cf8616273a398c06302ea01d2397c72f012a1cc24e1c341225d12460168490934300b44d049b98082440a003c7af000d26d601f8f50933b0d2489f498d8eee275a4bac5091d4d23e630091ba91930d047dc463d86823cf231ac5051fa9176626c8e888acb181c65a45298eea3a7a203c0a113690c6e02090c885bf185c8d8420f87de43620ebc30721b502a60c58fe2814f0a240eb40a58c223c32051c2cd1fb502660f48e4a812f07744dc40878682271a00ac0c5002902160318be880cf006c7cf406594e22aac2198a7e80c7019c50980850cc2287c32e8a1b0cca27fc17483450f0225746b38d8712c21ff403189fb12a60e2c1d08ccc80c7019c50980850cc2287c32e8a1b0cca27fc17483450f0225746b38d87012e01940318a070856159432280230415018e0338a13010a198450f80631416021c513865d143619944ff82e9068a1e044ae8d671b0e2554619895717ba025c032809908b219140f78cf7041631b40ed8a03079a2d3419e409980c6282c28c8067142602143308a1f010e289c32e8a1b0cca0d143c08955186625746b389ff014a028c695809901a204bc078832d1f623c4437e85f31ad5026650584f100ce284c3308a1f068a1e044aa8c3312ae2dd405480a30a461044203845e80c7019c50980850cc2287c32e8a1b0cca27fc17483450f0225746b38d8712ae025c05280a300ca018c71981050ac6281c09780d101da325c00f84110113082c322408780ce284c0428661143e197450d866513fe0ba40448087068a1e044ae8d671b0e25545b487af00121c1c3ee8735140623246454085810a0d141a18a1f0a5227ea042c20f14460224043808500ce284c04b80a90146029c50f8d650a52281c4fd80df05be289c04c8a0b1cce15846ba8e1106ae119c50789ff082236042de8c971e0d026616f8a2700ce284c0538a1f1aca281c05480a309e2026461985c30636366216fc0a7143e083c51187d105bd02660338a13014e287c6b28a0709e214e4044852913f6037c04c80a90146235c4408523064a10444c684610046111218dc53900ce284c1078a23014e287c6b08a1b0112021c0428d65140e025c032806316d230cc16f87d10f1a289c69f8cad0866285c078859511f2390c5078641075e2c145ef89c306710b7e0338a13041e288c0538a1f1ac2286c6b28a070a5227ec06f80990f261ea41ab838b13fe0c941748bdd0635029e04c80671426025c0538a070c6a10c4629895712aa2f746198c6d21fe37ca053c099014a028c03282df0c7a0bec3b882fd0f06280c4ab895512be25845ee8b6918662f5c3fe80a71436176419280d101be27ec4ba8a0b133a2d34096835513fe082c1748eb307d12d3604b8087010a02240788129086646f45138a0f18321dec4e1c1db2231267605480a5014636b42324975814a028c5a68e28814f083c51180970152029c0438085011225d43b587650fa61bf451387b30b8616f44ce8a0a8c7b0b7c1078a2300ce284c04b89c3143625d431f878312ae2f7431e49c381322e2c2ecc2df0efa019c509809700c60e2c1c68a03060e1dec4c685d9003e08140ee81db022232e41ae8e11222917662ec898d810e0e345018307012e083c511877b0716019c509806500c6446465c8e4304f51766629895d1ace083c511839d073e0e2c16f809900ce284c10289ff1932176216fc0870efa02641078a2300ce284c04b80a701460194320864305be1e0c353897511f21084636895d14362d5c5018d67131a3dfc18e8d0507160e743d487dd21b609ec0f1824d0bb227fa4c6c089010e02143c189610ffa257c48289551866255c5ba80671426025c321842116ae19044ba8a1b08221dc429180df01c20c5c2ca85a7141e3844505877b22323acc8bc8d27031317140c88fb08133019c509809703de19043218975082210ac50d8a0705be026418c8315131a287c2d58188931b14a465389fb13fe0ba464b831b9142254a16fc0671426025c321842b140e10845ab84111112)) (q (ReplayFast.packedGroup 6 0x496486389df24da1dfc4ab927117b239c42e19262a4db2a9453d85c324d949d62e18a7ca4e7499488b83730f5605441be8507079a104416f858b0b6e109c03a9267076e16dc4ef926d0cde080c15682db24b21dfc938c95712aa2f645b48bb71ce149b65528a99152218043db8c0f0c4549961e6841107660b7c93685b724ca49be3ee87a4a4cb4994933526d879a0ecc01182df0e5e496a935c5b724ce16dc932c5a924c949a6300881aa4cf2a8c5558a9d21322a52932ca6914e629ac84c8a6ca4c729dc53d8c8914f149862d48a64a4bf497423b91b0a4bb163c1b987aaa19b277c866525b8b16141c21784ab0896136a863caa3153a431c54a525995362a4c5508aa707421bfc7035257875a01d292acbd11ff5494e19f8338a4a3252c608911ca23f447c477524f834e06841c4423583fa0d0411a4917922e47223a0c5130e81493610b924b8e2a194290ac01b242932d63038cb49ec31a9c54b83b3085e1a742558a9f08ca1aa47b052498a0e445c6df8590a48f42c429a52458a0e1ea43d286d9173a05dc0be91170b2236fc29a52438e461c946934c6598ca2b0a920c09101261cca91fc92310653b8644c83c69b5b36b41f3413b82763b8291ec34f1e8548ee1d98460a47303fc1ae523782020d7291acd550d524392919c1a5060e0e2472b829d04f548c6023833ca1470e648ac90a306d148be184808aa45b0e7c1f4522b871248a6166833c802f1ca400b5227873238fa74fc55b1d3d48960de83a1158636a2911c21f067948861e983d50039487e10f833a824714d4091852ca43348442f39218a43b0f54080833aa437121c34e5219a422179400c49cb87aa272a90bcf5912ad485600c801d125d484e26c81ab05ae006a908c10b0a2215623b4c7690ec20a94179520f90a62032906c4871e7936666cc8380a4170ba46fd5209803a006400d894ca40f200402752058fbe1f2a5e1cbc31d75093e128824f05420bd2901c72b0f9d48061e687ce849b0bc43b241e583ca077c12651ff8d421a740f58278a2e31c648b8514f89e2453c3bf51fd9bb61f243938d26a3f71d7c3ab82ac9f273e4c2c6517d8a0e2e447c9c58b02a211fc03a416b8742228c4b6897b22fa0f8c560828f22a605ac7c940a38eea1a944ad80a2a3f30f848fbcbe5063947d61ac835700a547ce2ae8b769ca70eac72951f18cda159c8f7c3570f2d47b61a88a34a3d7445410e80468fcf159c3f3516f853a09f2897c10103593fbe10286428fef1c443fb8ca49d770ba47f7436186c219fa6a0c05308bd2f462828bd1225e29fa139c27300352f462828d4114ee2f4475d8a54966b0d1459a8c6c9d770d142778eba9a8314145e88a550a1614244a6916f040a290c1a481ef09de47ac6a087aaa3d70bf41028a4306921b6485a8a78a2df14145e88a5509de45bc36c91d594f2473e303906ea2df1dd478d50ff9f5a0d9a5e8cc5312aa2da45e890fea2330f2400d51038b6e335a5e8cbd10a0a141c53a910f22053a5639987ce97a3141c2828bd11d23446453f4bd18a0a29ec74a8a7718a625843fe895d1ace0d142858509129a141c3bc8e9117a2076c1028a4305d245bc3d5838b075a0f844a983b7145e0e2419e810102b945be35386d922de1d125e8cbd123771dd4322842d23631eac8c8c3ad075601d25e8c5050d4e1b645e8916f8dfe29e28b5c7a90f4a0eb45ce46f38eea1bca748c5050a1614244a6827703ba09ac53c8e91075a1eac35386ff17a314143ba874505d2290c3328bd0a2cb11ac56a4e918eea01d45ce8e90a27f024c6274e959d2a314c4aa8b6921ff1414540850714ea142c284894d0ef21dd47558b8d0f660edc37e8e9b1e293a56282913f14fe443c282913f14fe43fc629895d15ea142c284894d0a0e1de43ba8a7b1d2a1a9c3548a790d3e0b7c37e872d0e562e0400d91c90f82084c8aac38903420cf274ac50514f643fc3bc913f14fe314c4ae8d670a0e29d44ec89a30a160f341c08389075a3a540ae87cf03021bf43a1874505ce0b842cd8c14a27f1414897c5072233166453a50ff8a0a141c53a90ff2207166453f50ff8a0a43fc540850b0a12253413b8a7904aa314c4ab8817221e29ec8818b1ea21f1f4c85651038a0a43fc54085050a1614244a6827714f20f3437e87c90fa6440637f8a7aa1ff14142858509129a09dc53c8c5312aa2da438887af20d61eca86dc601191e1ac458c4c5d852a317286cc291232143261358380a17b1f243e582d109b2006285bd0b70c2a185c47550b78d3a1a8c16887231f192efe0728bbe80c7018c8b750ad80c64592009c0630025402603190089fbb018c7ee4b9d80c62e7236dc0630db537c60318df09ee3018c7b84e8d80c63a3274dc0631d35006e031801a8033018c00c401d80c60072373c0630dcd37be0318dee9bef018c6fb4e5580c639526dcc0631b711bae03186ea9647018c591405380c6014a58bc063162d01d6031807495cf018c5734ac780c62b1a574c06315d1420e0ff8b2b052a0c7267dc35519f541be17e8ee6a003203409c881898d718046354ff186aa3d027f4c34321893f8e3088613126d21c6031801d10e13f6e069831e9b8b018c2f085e31b893a8e0318ea30bce179400c4fd58fca2b8c17f863c9d47018c2f385e500363a8c49b4fb98f92282c19e4f9f80c62b1c34f4f9780c6) (ReplayFast.packedGroup 6 0x143428a89f6a5c716440ac92c39d0627da5b5d2c50ff22dac96152df80320092961c3cd060e4b7c28992c2a5c325e43db52df8c32363428a92dd9282447c4974b6b8ff24b143338b6aa5af0dec3bd4b6b879a0edc2088b6b07661044576858b0a26250449b92c7920e23bc3bf8af91cd94b161d992a10ff24b1496b83d707664a8496d89a9258e163a96bc3b325420f5c1d992db13524b5a96dc5e10b164b662898515011d4b5e8d992d5803a4b4e00c92d1943e4b3e2d4894a9353007400c89a9085d4b361db841116d54b2e56b87aaa5932aa45c38a97153e322455252c78f861e92962c7f925894a5605f9294a58b4aec1e98091012a0ecc2c585f108b20ecc2c8844b0aaa031419780452587100c3bd52c18c4642545759281257f25bc8ac52b99db24af43bf895717b24ae295ed271154d4aee289851501194ae664389df24f9321e54a8a9d190e2a8a95bc9df0f414ad62aa85f09d3b2aac73c8e9d25672adc8ac507987b22a8274ece7115551fe683c87f91d3a4ac488c50798ff23a74958907900354ac60d592af83462e42821cf2920854a8e4ef92a315294a4e3d0839914b141e683c8617254941e60488e9d0a0e007c94992489d3b1fe474e90790c2618ec95592af0036055c0d5858f1b7e09dc34f865d0e694abe18682d3255b09c40f652ab879e0f4400d50799d3a1fe41d9907903564462951ca9d0d522a8a94fc7ab06e6164292dcaab24b63c0a83cc58f02ae446274ec023003e3a743ba862f085e0ecc03890790b153a763fc844b08b24a8c31d86650cc2197494f8dbf254a006c0d592a50036068c0d385570b1a1de494e87350d3e078c0d383b706721f7419f87a51e164aa44bd898117921ff43c38aa1149a297c55382e91d394aa63db87b50e0e3d82953ca5f14a6304451552a585ae0b3c34f529fa53e4a940d5801b010a0b3c18481eca54b163c0a5801b010a0b3c0f687790b154a8e3fc8023085e0ecc9508071003e056c2c7929d0b2214342f84c0f981e2aa294fd29f254306ac0d1858ea53f007c00d808502b60b3c2c8877903d94a761ea83d300354a6e5e1929980124a5e5318a5907b2297294ac17502b52f0e0048a608ff32f0c28387f90126007c88b929382b605d4948c4590a6145be54a916f154549fe17e8baea2df322454e4bc38ff20254049927f0c2618ec5e1848509a6134483b845908b6199432e916f07ad4a365268a9b154e0ba437f86ab1bf545be00f83b71b6a1eac184916f03da084c199832b02f24a445368a6f251a314a0bcc131026605e40765291a5124a346298a5f251f35cc51c528d92ba258457a87fd15c229247918a5aa517181c32851d594fa475452a528994ba35cc51b528794da13c453d528594da2e8c51b52838a1a15425e1c7f9012a024c5e183d6a50329542788a52978749fc31d86130ff20254049801f076e17848d9858b026e056c3bc806f02ee05cc3d5907708b2116c22584570cca197426d86fd0e5609f40f6821306660cac0999281154e2a8c5278a3b068a2f0a940d27118a6255c447895d15ea19443b786071bca0da452d527f8ff202540498023003e10bc1d9807102b646cc1eb527d8c46497e2d48a68a36717842c74b6b8b6e497a3fcc30d16d6141c58087f90cce46ca93dced924ef189c73681fd149146ce5b5911706e61eac1db8411079a46cc2db84d105be497e92f8fdf181d46ce5b5911706e60f34283858b090a10443d583b724be303c1a28c5312ae25545e48bd916d246cc7a98a9ca3671ed48d98f09005a39b450a89e502d5303e54d8a93154e3d4c6078e6ca4bf2aa4555877f24b72be473851b39db249fc784881b20392dae3fc86670ff219745b54f0b9eba2aaa5b5c7f90046104421783b300e612ac16f866b24ee1dd493e91b30422136404a8f0b0b6e3b6418683b706e207b4109927916d61dfc3fb8a9aa367008c3fc83b324fa10442178073095619ac93b877505be3b641db925f0b1e496c1be86fd236607bc93d927f8f6a25ec4878bc90c4e1dfc54951b39db20c341db81ed042646cc46ec8dd155549f62f0872724b549de2c8858b06e6178426c9276a4f72aa440d8a96a4f32aa45288d7b152d49de04a8f0b8f5639be1798d3a91bb2aa45288a971cf226723fcc30d1cde1fe4283911706e605441be866d084e01d446e8f0aa4b32aac2e18a7ea18f170c53b4f61954a170c53d4f0b812a0bdc15647f99cde19843fc4b7b954a1fdc54c47f99cde0f341868023076e104421783b300e612ac16f845908b6112c336872f24ca16dc2ed8b7b0eea3b6478590c70f5608441c5837103da084c7b092590ff249ce3fb8a8ea4b32a6454887111a053d865528a51152e3d844e150c795462aac53f8a9d152a1aa43118c0f19593c2e2db90c69db317fc7854b7b8bb60b7c2c883730b6e35242fe87ab1db2431c5518a7f153a2a545388a3b0d522dea76cc7db1db1433655587f71539431e866926d12f22edc7ae4e6fa18e10ac1e683b724b2176c26882df24de39ba92cd0c7079a0edc92f92590896115c93284851cdf49cc5518aab154e29fc54e8e6f0efd49ce93092710efe25545b48bf91eb949c62d48a6ea4db16a4536526585be1cbc26d52598c26476a863c3cd24ca141c88b837d06e649cc267858708ee054403a84590aa212143d583b7082219bc10182ad05b6))) (q (q (ReplayFast.packedGroup 6 0x1644166910ca68f01c4217853101d2039c1ae9346a21b34ac19e47f98ff24434283842f0cd645149aacde70f554d2e53c933317f14d1e19b8335008a0884693510da6964d0c22c87f90cd6112c22d812d26a60ecc2c8842f00e239cc05f801f034a34ac2db92cd0aaa17c404a822306760cfc3d5910d07164d1c0978a5f147239ec7948cc6a6a749248039351834a4a529a3c5b7268d4d3e21b853e97831ecc19a897b067e2f0292dd25b15514d3600c8fdd00ce0cf29a5c7f90cd645129a4c5db0bbe15544e78d2720823a0a607cc0f268f1dfc4aa8b69268b1edc3d9871126654d0e2c5933707654d0652c8a5b1ac21804313533f877a296299ec3bd14c14cd67de8334981f297c1de8c0ea6670ef452d47f988221fe42838cc30cd63b649998a95154e4cd4527533b8bc2178c4e053398032056a99bc58b25ae024c6df47f9825a328c2f185e1266e19ac20887f9002e371400d80191f1a241c99788eea66f18640f5801b03ce1ca43e4875f05b14cd60fe900e8ff310443bd837b06120c2c49b808d01161fe44a05333a6624afc92f53318b5229aa95fc6b11cda2bac4ae92bf0efe297a997c1fd24d14cb6530906714754cae383871115310b2616782c905594ca69428a7aa2f70f24183917aa64f09bc351530388064c0a6a3ca97154a351c5554fc19f8229da992c30d04192c5e2ee9321162e1f1a723c5e10e56391a991c7210d3d4c862ee9282a6374c6c553437d86fa164a98fc1a71a4d4c763ee87a8a6372a6c5268aa1262b1aac8dc531199522952963ca7109e229fa958c08d262d45ce5358f5314e5449e0f6808ca0ef294c0038a72a01f206c54a4f518012296452f8d611ea1270650f8dc50ff3007400d8019258d176668e815a86f70c24185808e825b04b42ec862f254a0dec3fc83b7262a403c0d593050cc210844e0500fa62a04b42ec862f254a18ec1bd87f9076e1d045769079011e24bc83b865d10e2035401245d986f6176428391270f560eac1d68373201e01d2893d3150bb24ac41bd912726364c143fc83b7083e23bc497894122e624bc04785b726214c6e1e4837aa24f1764958837b025a1fe4208874115da45f45c8808d11de023c13783730f56287c98a892f26361a7c2fe83d9004a199c8938870a63724bc046808f076e1bf498d8bf310e14c561e6837a8bb30dec09687f9076e0ecc95090e70bb24c5498c87c509b200742db808f26124c6e3338734a6331a74350877506fa164298ac2d7156602322ecc58b0b1e1dd41be86a286f70dec21585d8a62700644e045d9825a0dec31792a50ff24c540d585d92632287c98987a4a63306ac98b52ed8a1a4bb298bc019003a4b3a98ac12d06f618bc95287f9076e1d0433286610cba41e498788eb126e009497d8e430716314c5e3923ca61f145459d8018a0f3068c04585150b190dee09687f906f64ac483c930f0f4a4b5c989c7c307ad4c3e83c87f9025a0dec958930f07ad4c467ef8870a61f41e43fc812d06f64ac42838ac5143e1fe4096837b256241e42838ac5003a006447785ff1e22104496b87c308b2449c49b86670cda1e54012930d91d60cfc4e35127803a006440d877f12ae2f6431186bb004a19ac89352d78a0e163494a9290a0f31fe4096837b2562141c04a82d71566023422c844b0a624a5405e8b91166e0f4c2f84af794c61e0417e8af69e1b2a4c5549079154d0dee1d992a106f626a496c858b0bb213648f080731e1926a61d989a9003a1644217877500e63cf21bdc2d71d523c32096c37b025a4b5c985c7ab25fb0eac1d6842900e94b5e1bd812d0c5e4bf428392d72491270649785b713814bf63fc837b25fa04b2984c9371fbe24ba4e0c9c10f6d4c1e57692f10b154c1600c84d121cd4bf6317830725fa1dea981c3071955439e28a90e6a44f297c54d8aa7244e2a82980c5a914d638fc53652ff94be058455452f98e0e2972974ca5f16d70bf41b4412da5f204b41eb87f925760dec3178b6b084a3d940464b6b86f619845b54ec9800e29525b5cb6b0b6e04b41db92e925ee3f7c76452e9825a1fe497c83d725760dec22c844b08424ba42aa4b6ba5f204b41eb80951b7e1fe495d858a93ef40444c94173953e1aac552412da5f20dec31787f9076e2dac2128507249204dc94a89f70f861784922877b05f6032c0ad808d1282010c02288d502e60e4c1938369025a223c88e88a11cc12dae5b5837b0c5e4be42f08dbf0f861e943fc92fd0ef6164406583d324424b4297ec5130a2a4bee9678940a5f3024c6df92a099f30bf467c4ec994de297c54d8a7d05fa13c43038ec91ea54bde5398a63153e2a0455492f585fa0d14979c60715694b360048a62a53f2d2c4cd4b6b86f618ec31787f907aa27dc3bc85130a2a011c021804525e20ce42c7929502b605cc83b84590cca04bc1ae49f78ef616342c580cb25e10dee5b58507253e1fe4924815925e2162c1b987ab06f60f3428392cd0ef6100c4fb855d1d054bc66df83ff011d4bbe2e19098a5db176c00e80191d054bae1ab8794a5d3042c0465043a08639ea972c0c5021d45160048a5b14b2298452f8a3f0d624512962ca5b14b2297c8958a5ca53f2dac92481a3252a141c948525d8ebe19ac10683b105592dae96283b316d649743d287c30ff24b94289929ea5cf2a5c54f860124f14b961d9845925c6) (ReplayFast.packedGroup 6 0x39ec90a5339837e06642158665234f41dc2d48bc2a24f05dc6c748df8d3e282c8938734837f0664317812d234e1eac66181bf11be4e1499c53918b1a16442f08dbea6731dec184830b25e22b5c2c848df837e06648d387ab0f4a18bc56288df0bc61efc3bd93650d3e0264185808ca50b0db48eac3671deb06340a148df837e2b140cc91a70f5618bc2c6858b02ee129c03a9375270e4ce20dfd1a70f5604b42868515037e237c56b89a90b6e178427791d514be2a6c30382fd1156239477a51d598a625546198ef589de3314078854123a933163bc833d00ce4dfc02349a98f9e47fc2c748df833218ec317812d211e199446f869d0b061f3a46fc77926ae282c00d9238837f06648d38515198604b42f1938501161f3c28686fd0ce2141c3bc84ef0f560e2c3ce863b0c5e186c09684110cca10a49c486a303da162410981bf136e27b450e8a5f149a29f45378aa105d20d0417e88df147204040d681af07d2228c46d88851a02148c7d0865101b2169c3048ff8837f06040488c53068a25544af8961186624143fe8cc5022204040d681af037e4e2c03a908d050237ac4d48a19136629745368f8b077245e24d4cc5312c21ff44aa8c3312ba2bd46b3895717ba0d14328876f169226a40f08a4093533a6462689a91f0a3ec40568ef4998b314c4af8bd706ba3314078928514ca4e3e64e8a2ea50b314c4af8bd7068a27dc4b087fd12aa30cc4ae8d6712ae2dd49428541270626a42f9938d8e920a3c3a15383945a3cec52049a99d3226a42d385f300c21d0c49986cca34f04b48d385e327064812131c36d06d20aec131538b9486078453d53898d3209b42c7814b00e94e1e917877aa70b178c04880931d294e0e2f1812d19454df600c814f26ea01d28d3c1990856066409691a70a2a1de431d862f26fa178432e92b100363a3c9c0c7df0f914dfe3bc822106794df63e58ca30fbd4d9e9458a9ca6af1de474792baa34f06648d3865d0fbe2b1409687c90e5a4ace00d92d4a56317849588940a34f04b40cc91a70fbe4acc2c585910bc24cdc06587c90e660c2404653378c5e1dea959cdbf23fe17843e651a78cba06624d4c16f18991fe63a2820385d2291a0ccc2030332141c9aa842e8333080c3fc87a50fba26a482a83b308b2401c22d87f90bc61634337819903422ac45de49a9a34e080c3fc812d0cde116422589a90f56401c3d292d7252a05f43ee83af222e1efc14e93651f3e1ddc5e9910d817a01124d4c42f076601c42c585911b1e056c959801f0bc226a4396910ca4d706f411851a7a68611649a9842f076601c42ec859084071fe4096926b04061dd42838515085e0ecc03880730d3a1a8c6a38f3d234e024c39a85e32409469e0ad827309b2163a85eca691c4f4cdc5384d478d3a0b4435142038ff210449ab90bd0406177c7868e270b6e1dfc4ab895517b22e645b48d471cf634fc56042038ff249ac22c844b26ae42f495982030be212146bfd35b0a61080e3fc926b234e4d5c85e845908964acc213845b0a62176c88f937d1afe01bc17682690d3e0b549ae80c10aaa4d9c07581210406092288fc019223d351e54b85ff1a8d447e50f801b223e48526bfd37d00ea039c6bf537d8c2e4d9a6bfcd7f011a0c249ae4d7f803635fa959c42f076601c4039859120aa34ac739801f0aaa30242f886a1012a09e285ec7f9082242f49595377970e3672959ca5f15262a9c55085ff0d764acc3114ea98e5a3aa285ec7f924d6469c22c844b08ae391c9ab85e3025a42f421384110a624ddc03a8c45025a10445ec8d9d0e5a4dee176826926f3087c16c4d9d803236729bbc0e70efe255c5ec8d9d0e5a4d940464d9d943e006c4778d9d004942f62f1842f076601c42c88e7326721cb435087df21794dc653f8a71174628ea9abc7f924d64dc465c842708b2313a713caa314fe2aac3838e26989f162c242853125ae313c9ab53758e5a09a434f537382aa022a917c30b245d4dc63fc812d240949ae3fc841124d64dbe28392b8a69b4b949a6536da2b2296a949d2a30efe255c5ec8b9922de188c94952e5843e0cd419e835525c94dae3e792b5a3fe162a935c7f924d6116492e526ba56a10441d9926b0b154cde1ec8a6ca56b49f47a8c4591ea149f695184111db24af43bf895717b249f4643525da66e49249a88530a3ff134c6df51a78ff219ba7a8d337249214c42f192948ff31fe47a889f30cd6469a4f9c7750a0e3b2c1d989f2a34f1fe42258459025a3d446618ecb0f561d448ff8427200e4d6c9ab817d075e1214790829d1f3e1ddc9b385f10122469a8ffc42f076601c4039858b0b2241548ff8e73018a025495a4f518ff2104492e87750a0e0ecc335869d0e423d429b4c39906d94d9e2aa80bd1d054d9630b82730d3d4976335925ca68f415423f809126c62e440d480cf268e39ba9b1c14b02aa4d1c03a53618342055419e81e3011548e619e83352472011292ed25d08223d4257ccaf916b94d7e9ac8a1ea6bb15543bd810b0c2e01129adc58b26a216429acc0191f1a3c4443888ef072642ea9abc58d25ae1cc405f93479e42022a92ec66b268e49727eec0191fba0cf29a3c3090616250447588ef11aa0e4c85d8936a4bb04b43fc8ca30bc61c843e484590cd62b143bd8617268e4434213853100ea4a542c8869b24b944361d989a90d42)) (q (ReplayFast.packedGroup 6 0x9ae738866b08961be40cc80ed1a763e1c2c881510b6e336c1868ed9025a104446e92b9070209ac03a842727aa4f449d9936f0efe49c295cced911ba16dc20892b187164f5c9588a9b195f32bc5534d3b9ce2112c0cc8cdb061a03b4096858b24a6115c8ff826b07020eac1518d3aa563314c4ab8bd91db24f5c93b936f0c4d499e0f393b49ce30664076812d0df2336c22592b11f0e16440a8926f1ce1090e10e8335048607b2738c5b7061a10449338e71256e0e2c1c0826b00ea109c95c4e7192da259c4878b691ce24e4699587b2a5630c342c5858d0766054422c801f0ef614c40f393b501d5112e225819901da336c37c812d2562330c9c88151061a104499d872904e20e041da82ef05b2079c3bd52b181da04b49b5444b833203b49c8815719b60c3437c812d0cde1164225932126d617849a6527b95362a9c6578a9299b703b40cc812d260e16dc7c390e7126e241c92e8cdb033203b437c812d260e3e1c873925d24f602342088cc3267549ee9838f8721ce24dc48388ef082244ac01246f981da06643178d490df149960a883b4a4a7162c2c684a702a201d237cc65d033203b49838f8721ce24dc096925d120e16dc92980250df224ba92ec045008e4e92929c0ed03324c1c9c885e302b205442158429256242e65d580749c8f03b40cc8f9317570eac3d549f3957613f485c49a9a4d239a4358936e8c7733a43808baa81db066409687790a0e145493d83b324ca49ec283842f0c76116c22c8071076614542868779025a26a43d2878b24ba03b40e0813524a526a6283863b135249ec21780730cda0844333807108960ecc22b85150ef2066409692dd076a0e0c0ab8e46935318ec283927b0cda199c22d8459085e01cc0388199025a10444d48c8d1db20844283851501da14343bc877525464bec4f9878b076a4f440e083810706188c09a82550b0a242c48987cf12462df437e93b1163e4ca293dc6610c75499616f89fea4bb4e6419b5253821e0cda723c7790eea0e0c718858524ca4ab258cc6ab163238fa4f9c7cb0f92178474787328c7714542838779033204b4208863b085e115c1d9844b00e6391c3d287ab0716494c66189f30cd61d44108927b24ba055c1c481e327294976286925d1db249e45268a9315364e6c997c1fd06821c448b18d0ca4bb14343bf89550ef213bc92e84db0b0a0e240f1857d27b949763bc877524b949ee49b88ef11d64cbc48352538332391c3d587a50a0e18ec1d985150eea494c34e86a3189e1efc9f252539c8e49bc20887790a2a18ec0cc8e4724a619bc3d5850707661dd409693bd24f607b41218c18a4f708743375253926e011c02288ef004a241c929912a9c8f141c31d83b30a2a066472382df25f5391e31d8e470a0e19ac27784111db24f449ea936f24f6242c4a393b1062a32ba9b7c1fd149d391e283863b08960ecc22b85150eea06642088e47189e4ae2723c507076614543ba841126de0b7c6a38e47279a24da9b7c41126dd4fa65538a9315360e8465753e786aa0922623cc47133d4ce699c8a6ca7cb0de42c753e3902e19fa9f0c3a11c7d4f762db8b691866150453c9103150118ee2838199085246c431d862f033204b422584570cba145497d877927c23c2c9ee82df257a4f8c3bf85b727654f8e2c7926502ae49729eecf0b0ef211a42c493dd07123a6c12a92bd26561dfc4ab93b1102e181c34353e18ef248142c1858505be0e0c9de8388a7bf2a640f08a48a7bb1de48ff858927b709dc1c44cdb99b624ba4d4c1570bc626a2657ccaf1cd94f665538a4f0e2206fa9ebca93148e3c240df53d5a7a2206c95e53d38b522a9a9e8d25f15294f3e49b808d011e4f360459376a78b33fc56a53bd86f209c44d491b327794ab6956801aa77b178c00d525d803609c411081ec989f0b7c0478b738d3a351c39a4199825a06645b993bd278a1e943d587890f161f5c6f3844b085e141c803925d0cda4d6c0be8c4f09a201d49a48c090be23c8491781a9004d4f2e00493a12746296451f93c98e0248d22f6c0950bd935fe2838d7ea78f443401353c5a77a2dcc0cc86670cda4a6a9e1c7070cad4f06283935b249236fc986c0932529342e6a3919d1a152dce5b98c8d033130ee34a877a96e74ef40cc84110cda2dcc9e08a6096e7066409693c3277a19b422c86670a0e104492e853101a24d6c5b98a59147e358452e8bbb07420d0461d4b73a61a2a445b98a4aa61b4f14060830911de4c344de53c58ef61a5430b87c9221a1e2c01353c3833210449de86670cda4e749e18a6914e229b4043c08714814f0e2d493c1952a293c5b9c5ff03fa2dcc4c253bf9db24a8c99c85a9149e2a7464382e90dfe2f6449d8744a77b19840cc53bba4c229fa99cc5a9154506fe1a48bda833306640df93390f4a19743ee53b9812a088a9dbd34b0e224c429dac33502420cf29d7c58f275e056a9d9c95516d21ecc38893b1a6622a729d7c5150b154eb60338d2706754eae3558744a75334ac2c653a786f60cf2946d28d15414e9619f833a998b145466253a3800e29729d0c00714b54e7e0628044a51b4a3452f8393154d4e7653085a914a54e660d49398a73749d455453998342163a63bcc7714e54c466ad9310a72b4d849ca833ca33b12148ce539784e6237a9cac1a90b1d44ee242913aa727170c52a53859e22) (ReplayFast.packedGroup 6 0x452c6974abf957e023a8cec0ed0c89452e1db8e9c90e3006443850c98e4a452a6c0cd81041542e624287230d39404e1d39012a16f1c7440a4f95a4223e5284bc1f105fe0854409502389020072717c6110c2602347174f959ce2156274ec34518a625545e48b691ea628544f289af02d62a721bfce3106fd39c63088613008939b62b28a9a9cd7144c00e81570b2533be5268cef15250dfe1bf82229c8f02343994e1d8e422aca6cec049008a155a6b4ca4114d648d45344cdb9ad2240a607d3cb25990dfe166837e960706d455d412d87562c0a076c0ed0042144c1ff8403025a1eac2c890550ef60ddc56b412d99b603b41ff8403032604b42088c0f0842107c33692a327a24e749df88c91481365662b8a4e9a77176c2ef801c99ef39a47ca8a4899b7199c0964c0fa60603b24ffc4031b1904b607683ff0a2604b42c54457a67e39b499e41f386ba0cda096c0ed07fe144c010812d03e6164482a92ca83e703b420183ff032607cc210845683e727fc076851307fe17742018193025a00842c88e7302be0fac2088421083e19ac76c93d527a200b46078a6113e228845538a71149e29fc0fd81f3069e169c63487e3060a2ad2607d2bf27612ee6178937893ff03b409683ff0806064c21085b70822303c74e8a62825b03b420e812c8ecf07f452041bf95362a4c55086a9037d1be65aa821a8c5f29ac64e8a34825b03b41ff85130b22054485c80ed07fe100c0c98421025a115e20f927c825b03b428983ff0b2205442018193025a41542f0801d0842100c2088ed9083e4f540f7841d00ea099c17782ad06ee1dea1bfc2c7055906fe54d8a931542425c734412d825a03b41ff8403032616dc20881bf1e1a260c4bd9391259106fe21080ec825b1f6407683ff0a26164482a8403032610840a885b7025a104420e866b00ea4b9c9588023041a06fc00e826705de0ab20dfc199053234ba0ccc4cb09b21d9a0c9c51320aa46746a3801c81db03b40cc812d03260dfc0df8aed0b164c1c5828457076611642988d8d24ce444a0dfc37f032606fc0768199025a3e1c873859106ee18bc3d287d10f121e2c3bd92c303ce0cd2317c19906fe03b40c98f870b220ddc0a890e7071606fc096862f266e1dec0f386f91cbe10ba37cc4590a624ed488946998faa376a317cf8721ce104448389410cce009431792b70d562adc735437f832606fc0768199025a1eac1bf930724a60c34864437f88223e1c873905506fe178434c830d19ee006a34cc9071282199c01286ab0c5e4734735462f920e00943558663237223aa1bfc37f0c5e3e1c873845725b90dfe1bf862f861a0e040f58d8c86ff196c135c6191b19064e0df80ed033204b41bf819315da162c2c68f931c8e2c140ab8379054e09ac61d87ce84d7199c242826b0c2e4e5a135c667090a023439a869f0c5e4b720c9c37f037e03b40cc812d13fe064c1d683ab0f4a01d43e88789094e4b8a0c9c12d033227fc135837f071603b420881930eaa00944a0845711de17fc35d90230c45064e096819913fe1a645dc812d033227fc07684d111ba064c3bd4699825a06644ff80ed0c5e46740c98bde86ff03b40cc812d0f560dfc7c9826f1a5d0dfe09681991af603b434c8755008e011473885911c3a0dfa34cc26b025a06646bd86990df22ee687392dc86ff1a8c1bf877a8df3161c1c1830f25b91a660cc80ed08af18bc6c6426b8cce06fe13580ed033204b420886f91a7627fc0df84570d322374873859120aa24dc046808f06f249743c086a112ae1cd45ec87bf0f4a367234cc41119b6129c8c889ff11be1d549e744579a7606fc096819904d61be44ff841108ae23743d590e7279d115e69d81bf025a066413586f913fe03b4208919d08ae439c5b9869d0f7e1eb49e7445784d634ec0df812d03321be44ff84110b0e1eac1c1830f279d06fe33581bf025a066413586f913fe34ec07684570d3127fe16f858715f11a6634c877711ba439c4ff48dd8eee161c6ca46998822336c25383b323222ee466d8587060e0e2413782750d3201d40be88dd268e4c120dfc26b033204b46bd866b037d38763bb833c9af70c3470e41bf9a761be41358199025a10440df85fd0eee0e041c18e570d36056485b89371af623ba0dfcd3b0df209ac0768199025a10440df8bb98eaa23720dfc5b7082206fc2c38383061e237246fccdb0b0e2be48ce85b703260e24137827500ea05f45dc88df2609064e1878375011a064a8d2c5b716e6161c1c1830f177324dc012892f24ba2ee20dfd0e720aa1a7485b8937125e1bf40df4e718b0e2fea69dc26b01da035c0cc4cdb8b222d8e1bc86a295f30c349ed48df8352033a3aac5e3061e05648c093048df309ac0768199025a1044576858b0b1a3e4c723848502ae09bc37c87550cd6237c1c0830d126e023492e8af891bf09bc0ab8aed160a0a9c5b188df0c2e4b725b1c157234a4ddc4384af996c636723aac6f904d606640768f9304de16340ab858b090a04b4208866f15f20e045fb93250eaa0ab257ccaed160a0a9c46e86171d363a3c00d48dd926e23bc4758c5303fa2be237cc26b033203b47c9826f025a34bc5828bde84d739c4335826a889706ec6d4426b84d634ec22586f90f5616dc208838b25ce237454d8a4d265e2a4a46ecc5312ae2f6476c8d1927ae189c0fe87111491)))) (q (q (q (ReplayFast.packedGroup 6 0x316c19051ab83fa0d243c0895717b2189c20a899d0942257457a8ba10f1e25843fe895516d22f748d5871b26120f0498353098692205449686cb00b6420c1808986a60f3174365892d126220544088e59073e0f8a8d5c1fd06921e044ab8bd90c4e10544ae8af517421e3c1a4878112ba2bd473e864f0ca225545b4895717b61ed42608195063626d47f291aaa60b459c3d580d112214c0e070839f06493a76388845702c234642db8e9d0a0e37c42c6875701da14b4971d16721eb15a45de4e9d98a6257457a8ca512aa2da47a987111a3215945d08957102e2f745ec83451db215c474e8c0d057e0654260803f13ae43d44fe8a41102a020c64a8c6910ba0384018821aa1eb275c15f84c121220ef44ce81fd21e93a76629895516d23d4c1db895d15ea15942188ca504261c4468c85b71db23a7499f9283060e0cd42b1835ca37322e420c516d97b6193c21885b72289338e5ec8b9913ae49dc6358c8f062a338a7b6c71b1ed93a7638889ab1422291c5348a7706921dfc55a84f117b625744aa8301176a175c57a8ca50aca10dc4da445782c23b642b88e9d18a6255c4ae8bd9102e2bd422b8a21152a2a7499e8a4f27b2415c652856526de0d7c1df89d7133a130487ac31b0c4e1acc43688ad07da43ac2398b1288af0584629895516d2257457a895717ba2e645ec8e9d068a3b6422b850721ea28544f289af151e292493b8cff078243548b683a103fa104419280d102de14bc571855b1576175453c50f588ae0584629895d15ea255c38885651a3210c42db91450b6e141c87a90c6a28b156c94150f5902e43d458e445782c2314c4aa8b6912ae2f745ec834525c61c446ad816118a6255c1a28bd917ba4b8c74e914517b20bec183894908ae146c529514582c20d14629895717b22e645ee92e312ba2bd465282130e22346440b8e9d076e3b6419a833d06ba04148a290c7191e1ac48dc52e39db22a3c5248a6b24ee0e840fe852106494b2e078811aa593042c21f8048a563329454c45838e22296a0b0d2b11552058431b92c90c1e1b642c1864514c607bc59a52c98cca4ac432e8aa514a20ba45548a9f0dfe314c4ae8d670e8a1a9c2c192cca5630584958865d0db249ba95cc9b90c9d4ac695c92b114be1974550932b077a356c4c087fd1e46199452652bf9ab6294a95cc6650cba4ac40b0932b068a4c7462993a31a320e2c4ae895512c2359c5b487fd1ab628fc1748d6b256f17dc1f452b18cba05842c18b9d075a4c7214fc92912f905863328161053e4b3293ec983124d31662d985b118d105863328c59053e058452f520b8726482a933c0ff008949765518707267a1ed2929c6090c9d48c625c84c1127a34042b24c59853e197491886651786002433293a30c6e28fc383834917b61e042db895516d21ed40ca8c5888a31564228855298b34e8c51f83490f0225545b48957173228044e8899b0c1e494c76485d518b22e64816860f0c8a07bc4a891e90d3e1a8c2428735055e2aec2d68ae295e32f745cc915915e22cc2929c50d0ef60c24185874111a948c614f865d0cca2f0c00493a1274628fc1a487812462255a89cc14f0b19077e286860f0c8a1dec4a881df06162b7449b4d8b912225ec1b387b504aa362a810c39905fa0d9a31bc63701d92cbe597831e8dbb04dc9744347868e046214fc5830d4e197414f86db0dba0544183866520420e2c9298aa115522a9c89c8a4ca4a7314c4ab8b9924a61e84555525392ba359c4ab8b990f42293c55182e90e0e1d12810c38724a61a4c2db90e70b221de42898387070609dc81052539f26163c3bc8693070d452e99587b49c5325e423488170cf90a7e32e85830cca1a9c1af8e2926560a7c37b84a926360d145ed85b70b1614341a28bdb1ec217cc877429f86be38a48a5829f055634ba714caa9155629441a28e290f01469624590e6a2774c1457651198bc237ca2c1c65d24de160a7afc3cb22312f0691e8a4891bf0c341c482d902ae006a2d1c30f0b45160e076865d1782183c92991a511be3d7c4978aed2276160c95281ab24293d7e2898f5ea34b469489d8583254a06ac43852538c1e0c3416f82771cee11fc242869f040e01d439a8151254a2be28d2d1a50a26145449b51a59ebe2bb449b5021876e4c2246fcbc10c1e1974810913b16e6121c2c183b7254a06ac00d93128b0744ec5b984870b0e160c23f8af911be4692810c77f1782183c32e80ed12aa2da481092530a26145462784850b12497413b8af90d3e4a9439a525d8a26145462784850ef2023402280250e6a1c1c34f87b512a20edc5e9525381da19745e090210c1e2bb492982071f25494e0768f5f011e023439a869f04de3e4a7afc487081e1a7426b8b729cef0b7c13b81ed090a1a7c16a8734978319745e08aab24a62aa2714ca9f154a1bfc3038173137e28944ab895d1732205c6b38af51c7e39dc33f8f5f0ca205c424a8e28a4a72a7c5528c4524632e649f05211887e103a5e0c665178111ee289858d0b16054423d8074a39b2a746988aa2a1eb11a42c54bc18cba4cac8a590f50bfa1ddc30991cd02b22bb41c490f3070616dc12a827b07160b345e08aa1154e2c6454d51cd8c2618443bb8e71246146e61c58d98a1eb197487a914ba2964c6a87ad19d0cba46e4105830d12a243d277ec5071df946e64a882a72636) (ReplayFast.packedGroup 6 0x4fb4183925706fa0f241e58775217221c2737c5b727361434076921125fe3e4c1d5826f0b4624dc1be8d7a9b2707ec6c98a4d02c22a4c5538a9b0d6218ca6c9c16103f629345498d9327b203b45d98a5f060e490c90d85ed1cde17c40d581571cae43cc1da817d22cd39be3ec84850e4613a40cc86a1053239ba90dc50706fa2bb490d87230e4a21c40ab8b90a4373a6c49b861524350df61e583c910e21214391837d0d41490e283855b2486177c2ed88710e4a09d486483c911ba1a829ecc5070b6e4e6c2ad924388a2043492193dca77b05641878aed173e0e249a3c5df04ea006274dc617061a3a6a6c9c1fb2579312e0308ae311a2312a670c71b0872193a625cabb09ca33825c3c3cb079221c255bc38f08af2adc86a41fb82c2115c5c38a4703f61a9c3698a95069246b20fdcb8702c2115c0fd86d518964f949d94c4b82c22e1c52389e1142207ec28c84570ce21ce454a83490f02255c4aa896117322f745b487fd0b5e364c5ed8c170f6e1c741e08abb15820e8441288af0b5a1b240fc82e30c7a0c944a98c4a9b2705845c38a4706921e044b087fd12aa2da44ab8b991792002452c8a9513c228444d58d9315820efc2fa85ad23be4f6a908c615090e48425c3c45703f6141c5c386d301da1eac2968f1f22ce15a45de835d2226163488b801f017a17c42f68ea704460cea988c99d147d2e1e0b0873908ae07ec36a8b872622265c4e689fd149e314c1a28d1912ae2f2438d871d02d62e649e583c121aa4f62988c5ff0a32002462983451a32255c4ae895512c21c6c38e8bd917422bd45b487fd181a4ef49df87b7076e2f745ec85ff0ce20f0455d8825115e4c44530936f133a2d749f7830709420c049a386cb0716016c171806926f3254c071531197b24f2c1c79378970f115c0fd8b870dab1b5423f904d89d6109c2584b8788ae07ec2db904d0dae2e443988b870bfe34248b3504da09a293c4fe89cd132e1dfc8eec95712ba25545cc93cb15ea2da486a8cff27b54136566904d0efd45b618289b8a09b257457a85ff03f60d3c82691dd0f6245b498851dd869e17fc4ae8af5277e255c5ec8c0d12c21ff45e4914502d62f0a8a2c09d013e0f9a826c95d174205849de834f12ba2bd49eb85ff277e255c5ec8c0d179207ec6c987b10c9e10c4757838f27964f6a757c5b7228a49626c9c45703f616dc3da86fd0e82364c8be8f2102d625020fdc1fb02c2115c82686d301da4fb4757877f12aa2da48ee53e5a3221b4c3d551dd8f6e0edc9f2933e9d5f1b4c07693ed0e723abc520877f12aa257c5b4890523b94fc600c8f8ca3bb27f44e689970f66305c38e85a70b5647740048281147e01d41d687aa9d5f1b4c0768eaea7df17fc4ce834f1e02255c5ec8bdd063a18f45ae839f09423daa8d5c4b70c9d3abe9f691ab1e023abc4aa8a5316d21edc1db93e4a35717fc780895712ba257c5ec8af5120a30349df8ef123554fb636993eaa35717fc3ce86710e7246aa9f5c47f09d612c29f2c30724af4d1c7299256a09b05849e8904d27c94e964f889bb26de346c8418b5d082a4c229bbc8cd09c941362ff81fb08ae3c044ab895d12aa257c5ec8b9915ea2da44828c0d277e4f5c778904d14e243549e58c170f6e0f049ec504d9e021ce42ff895d15ea4efc4ab8bd9181a19c4826838f23554d1e1c1838102a24f32826c95d15ea4f5c2ff93bf12ae2f64606895516d219c460b87b72356089e9e5937683f7115c9d2904d0b6e07ec2e18a430a1a089c0038a3e844f1b4c7c9826f07562b742d188eb0c2e0c3485c91a3070e055c7c641fb869e1e040fd85c314ca1434502879d0b6e19c439c93eb266e4d1c11353eb876e0ef452983071ca63e4a9a3c05d0b9228142ff895d15ea4efc4ab8bd9181a25545b48f6d0f69089e2e4895d15ea4f5c2ff93bf0b8e2aec45788b512ae2f6460689610ffa1b2c5719197165606ec20c83ed0c9e19543d8822707cd07ee4b087fd0da607ec04e894f813e406a0fdd34712ae2f644a785ff12ba2bd49df8c0d12c21ff45d081fb18b9413682693e5948216a4527504d8efe41349d2496b8c2a25aa9eec50d2506154c220843f02164d946ce534792ba2bd49eb85ff277e255c5ec8c0d264b171c992504d92ba2bd42ff93bf12ae2f6460689610ffa25545b48ba1209a28849a38a70a09b41344ab8bd9071e4f2c4ae8af527ae17fc9df8c0d27b7171c2e493d9a6f22aea9ebc2170e3a472299bc9610ffa255c5ec9336882f29c420b93d58946188a9e6c26f00e9457e4b087fd074a457a9e5cbd90d8a127c8cb53bf808200fc32a53bd869242429d2c5b702c2115c9e890c70a1a4e949d9c00914b14e963698f9304de0eac56e85a311de185c1868d7b217243241c381a300354e5e1df87b4a72b11fc2584d098822342407653798b5e2b8a9bbc5b322994d1e1a785c90b8e07ec3da871d1f164cde62e894e83f70d3c2e485c7077e4c9440c894f03f60a3c14a8805265f08e44a9804ca64b17247c5531b882e1b143115313897e44f2260c7110f02245c4ab895d12aa2bd45b485651ea613041df81950106206442e88bf04363a740e988aa9d3b130429d83f70875115e0b08ed90e72115c3ce8e9d142a27944d78a8f149226740fe83490d4e1e04076895717ba4c148d58a6aa6130d24365892d126220440708ceb260f)) (q (ReplayFast.packedGroup 6 0x46640508c05130629e425b8a6b134a3e2a921c5690a59384e1df8c1489834cac50c89e915320d142604cfd844e05840e6866f044a33f4639caa123ba0e2c3ee8c7315d21e92639c7070bfe27b44db8a5f077a0bf46ad897b12f23404425888f17fa30141fb92e906ce02e40e882b918e52ce64bd897d121e34046b38b3899fb31f490886a702c207343378cfd0efe1c1c028895d1ace2bd43a28bfd06aa384a908c1cd0fba1e941134c7da3ba089c0e685ff068a1e044ab8bd91a121f743d28ac715d205f48b38c7ca3d311fc8c851dd844e073498e4c7d98fa0e3452e514d8e0e255c4ae8bd91ace2bd459cc74309ba17fc3838d09167140d656387aa9e9b40d44bd4c7d943226cc4f48a6d14ba17fc1a2877f077a0bf44ab895512c2147c4558b690ffa07dc7f28c7d260d362e1de838d05fa362a757c50d0fd5389e9958a1913d228dc54c8351098313045ed4d1989da117a4c1c4c119ad089e11381cd154a058454b8aab0d762b6478647eb8a2614548f544bb8f6a22ac15f81d30fd50df613b81ec844f07340b08f0d044e0df454887071a321c1c54a89e1142226ac3bf895d12aa359c5b48cdf0f6a0efc2d693da86fb0df4551870718a625744aa8af516d230142188eaf0f650df61ec8a19136627a41a2878112ae25744aa8bc923ba2e649e58af516d205ac60b90d50b5e33fc8a6422782c24f440b081cd0cde3c3411285ff1c4e089c551877f0e0e255c4aa834517b22da4684925d0f6616dc5518707122e28844f885ff0f662db48ae85c924b213041df80830a1a2a74576885d24224b740e3821a856b185c0f6422787b228644d989e90efe255c4aa91dd16d2305c5ec8c0d173217fc3d987b70e0e1c7450c8aa32486089a0fdca7b07b229fa0e6c66b03f6058455481cd130629442db8a970bfe27d4512834f0f02255c4ae895512be25845ec8af518662f5c48287fd1a120df428c85070a6a496c78f852d01a20e2c5408569147a06f48e38953209e17ec08e811703220ad4117822d0c4e19447c084bb1e9a10621bec1fb259a07ec0b08aa9130629441a7878114e616ac54b85ff12ae2f646848bdd0f3a27d44df8a250e7249e40fe899d09421054183837d0ce247a498483b7266d0df65548a9714a217fc4ce927909420d3c3c0895717ba2f644df8a25153e275c1be880ca3d34fb492b4ef585fa0e64598831f03ee42ac05882631dea40824c1c66b13053c0e05880e29c7347a471c498382c207ec5288aab039a16dc54b85ff155226fc512873913063c0c1a7890112ae25745ec8bdd15ea34241c78f5d0a0e483451e8569074207f419280d10a5d48360de85ad0b5e17ec57188cf09ca24be25d91aa839b07ec0b08a9725ce0734531838b155242ec3358a50839b4b9c0e681fb02c224bc0e692e7075a2bb48c886e901da3bf2497d1910dd20eb41d58f9715da24bc5cb8aa9068a4832973c1cd24b71ea43ab87aaa41b2a5c54f8aa90f02255c5ec89d717ba26fc5128a73192a16ac406866b06fb2a5c4fa89bf14a24b9c0fe84150a4233ac19083010fd107360fd8161152e260c4b681cd06fa0ec280fc213122d0df6555838b191e2a7c785917d0dae0df45768b91241a24ba6bac15707960e220e6c98312da228c44881fb1556058454b8aa9137e28940e68a630726456464786c50d8e35d428c8b91026e16bc634880d15c621ac413887b068a42ec17e8dcd244a407c1314d7583f63c2a66ec00b0606072c942451b86da0eec0a141cd83f64ffc0b081fb130625b45558e790f4205c41d18a9f06be249c54b85ff155226fc51281cd0a0e162c2348b1d0d0a33742d68715039635d20e6caab06be26fc512857114e616c4634886b118619ac54f8a970bfe2aa45288f03039a257457a924c839b2aac2d88a9f1cf22a5c2ff8aa91e06496c4ab84150a36252466e81cd04c219fc342871308e54ffe5768741125e09dc1868d7b070e068c0a893fd9caa2eca4c1c1fb13062aa29fdc30d070d4fe628f8918a7ef0b3c1c153f585fa251a9f9c4690b1d4fbe13383809b731ea476587a50dd636e40bb924922cd2e160fe8349170a147e5ec8bdd0a3e22aa0fdc66b03f54f9667a93dd861e1dea3d6d1910f594f6618c8c4ca60f0e341a283e09d3b1fcc4608e9ca60b04dc67c52438d8e337414887a099770c2465d521b97663a0a906c157176545de10f8066a16f0c64291445788ae275a65ec5c70b9216bc65e8c69216e1ed27bcc5070a5939be047848a9cdb43546344bb38c2e42e45d9801a9b27008c30a920c97671c949b24b9788fe0b7a1bec615090e42e48648e6a83f72ecc1be86d30eae07ec0b090ad172d2ece0fd8aa706fa1a9c52681610c662a4a5cbca5f149a2a4c54d87111ef2356a1bec1fb06fa2a6c3888d9301da29340b08a9317663c7c93a81fd06821ecc5cb9304976707ec1be8a9b0e2229340b08bb30fee1ecc10a897b121e22145378a93192a293450e89ed136e33bc0fe834113ae10542d58c690a424c1a5d9c5b702c207ec537837d15362a4c2ff8a4d143a27b44db81fd06824e6c286845101e2041451c80df193a20d441c883317b22f7457a8b6919de34140188e6d249a3d4c20a830122ed0df60fd81611b2639bc5268a9306fa2ecc52f437d83f6364c07693ed06fa0c1c92b81ab079221c4242872326310df60fd8d9301da) (ReplayFast.packedGroup 6 0x1dfc3af85b702c21d5458b84bb12ae2e6477d475f82c212ec2838f510ebd2c5e28385dd19463d942ad8b169ecb17740d384508eab05843e9877f12ae2e643aa8a61152a1b5e5ee86d68eab05843aa85dd0b6e12ec77dced90cd6314c1a2895712aa2f746198efb135628444f08a4714b229dc7bb838d18da16bc2d682fd063e07c463488ab015a328277dcbdd17b249dc77d9159072618846d74efb97b249dc0178a0119c6296a3aac1610fa61d5c07684bb0efe255c5cc8bdd0ebe1d5477ad39d24be456435893309d1729846cbc38d068a0bf4923475f9722459c94a81a319451d5654a8a610daf26143358a4e8977058425d87570ebe376c39086d30dae1f1c2f085e30eaa007450f8d4b80364b3a36bc4bb1caa1d7c0a881610e421b5c36986a70a0e45f456285910bc61d542438b3915b2287a59cc3cf1d3602323afc4bb02c21c843ab86d30d4e1dfc4ab8b9922321f1c2f1866b167245643af4b3994b217fc98847ada5ae130a3afca27143d130e283858d252a14d225dc4c30f5a36e43af816109861eb46a581930bc62ecc2f080ed0cd64d7c5d9820d0762064c283808d1b2e2ce425d4d9787621c8416487c89a9705843d6871e92ef0f4c6a547ad82c21f4c3d683b1098603b433589770bc2178c5d9820d03264d7c57bc6d50a0e023457b80751673053c073852f02fe15a40e14af784d247ea4bbc4c30daa1eb428380ed02c21c843a0858d126b4d8c94a91668f5b05843e9875f8cd6130c283816118a60d1474589571f262f743aa81930bc62ecc47788eb12820e844bb44c38cd6130a38fc7210f8d064e30a84870325168e3ba81591b2e168a261c16119863bec3d68d9302c21c8426191190f8e1f242f18bb31671130e0b087ad1df603b49f580751b261c8439c875f09864bec5d985e307aa328a261c15f0f5e02ac28a814f158a16442c685b70bc617743e1801909861a6c7b244c3868a314c4ab93bb188e0abc4af89051de2257457a8bdd17b219c42b8869f05b217f4109939d277e194432a84c30e3e10dc49a884110da1f941818af7152a29c4527841727492bde9ce888f17ba2e6492f83930f4222ac3638ef48f5b03b40b08af70fa64fb43d64af798a6255c5ee8efb02c21c8457b81511b8e058493a914d0eaa178c2f083450e4248443e1838b24f209d400e8f8d11de25de0198976a4f31a7c3bb8388a4eb2ecc1e88af8a4230584390914d0bc2178c3aa87c317ee09d400e92d0a29b0584790c3cd19453bee0b08cc302c23a2c3908f21041a0ec477d91190f8e1f242f182c925a93bee0b08e8b07621c84790820d23f609a477d85e10bc6287c00e93589df71d0465192fb20f24c3a745c1610e4209bc34f86a1079a3a1646e8ca298e71f2488c929c97cf17743e344bb897601d24b5c51312d52ce697d83d300312bde076872100ea11fc9ca93190eba1f224cac3d125560074260c019129512ee23f8e8a844f03a47e641cd95ea359c38591c905661d120dcc9950fc505860dc8161152e17fc0e68aa51552089c33782250fba12ec54f86a90dfe0d14629912b19aa245c877895712ba257c0f781f70426138c5ee8d6715ea2f5c3a28d3105b60b841f68be7137e28941128f4f147a01449f344bb952e17fc4fa8a25068a314c4ab8bd91a121e943538ac71c4e33548cb815f14c60e3457b80d1080e459c539440781b226820dfd35b22cd06e60b081cd0cde08940dc8a1113c22a445498707037e3b64547877f12ae25744aa8af516d215945708cd71ea645742e482bf097506fe0dc8161039a089c548870715261f74629895516d2356c52c8e2724dd06e60b081cd0cde089c0dc8aa1098228e463992111bea2a6c35482250fba101c5378b390f5249d415581bf00ea0ebc20884a921ce3bf2203c1bd06861aa450e89b701be101c66b863b12f60b9c41b8e84915322a47a944078d521c1c50e89ed136e16dc9cd850d0b1611a447c89271252205c4878d0112fa24ec4eb8bfd0f6a1d0c15f8f85080d386e7f4914c98e706e40e6822702c219bc1128c729673141c383855b1e3e14c422d8bbd1672386c5c84c7d8bfe31f2713cae90f5131f659589a10c4506e60b081cd0cde130490886a7044a31f49958e2724f2146428381b90efd327e29891dd1ef106e64ab895d12be3bec64f8bd915ea2f5c02e8a35232e30141a581b901b60fb408e8419009e201e40388b8a4f31dfc995822512ba255477d8d6716d21d0c2d585f319ae29aa92dcbbd0a61389e2ff8e26a3bb2ef49244c7d82c20734337822724221a9c1128ac702be31f43bf8efb8e0e255c4ae8bd91ace2bd46068b2b232e3a643a28efb17fa07dc0ff82b311053c1e286858d08a2031456b4e9d999a13b4266869c89773a7425d4cfd9dae3c1a64fc95712aa205c5b488f919d211a464f498399522992260c161039a33f426089ed143a2a8454d86a9130615a42b18a6f24ea29f40df939109e225ec59e890f06022cac8a6c5ab1341260e0e684c1154233f454d86a92656058433780511672260c66b850d2735260e0e684c1154233f454d86a92656058433780511672335c2db8f39273513060e687dd23ba0e2c0b0866f044a33f476c84c12656014411392110d4e0aac6fa83af00ea2c1c25790e7121a3bf401681ff18a60d144ae895512c2453448b90ef15ea2da43fe8563007e))) (q (q (ReplayFast.packedGroup 6 0x390c2c682a724e305dc03a521186c20a5c139866f02c2183c36c8e5d0c6e19140f789510d3e1cb4629895717ba47f456e9386a3fb31b4788427386c209cc31b86d90c1e3f743228d9303de0814721877f075e255c0bb8bdd0b1a145463688d484e705841b0827323fa483628685150a261de43ba872b241a2b1c345858f029605dc9a687c10f514836396872b0f4a1eac3e08de717a6349c0229389048547f613983610b1a1d042c586950d161dec3d580cb245e2b5a8f2d2e31ef12cce1f083e30562060c5994b8b886225aa139c16106c245348f287c704e61f3a13cc49f27a909ce3bf895717b20edc286877507a60f5413986a7158e1e8c0af8b8b068a1dfc4b087fd12ae0bf44478278971729644e88a0114a629542ff8c7d068a0a761808ab484f31dd41c683e31b9a06bc068817f026e16245c5836484e71eac34f8e5d04e60a7413c51fb94b2294c52a85ff156947960b0877f12ae223c3e783b707a60f542c68ac5026e33e4788514d8a0e16343d687410b16052c23f8ac726c54486890877b0c8a0c246c7806f041544863bb86110c2648e2807c4d709a6103c0474e5d8e5639721b0d00f1eee0a5c0b083612171338e99c93b10b161aac7c64361852e403c7bb8ce30126134c5a891210efe255c4aa836114c229c454e8a7f0c0e1d321b0c8171732134c37e858b09de4ce49ce93b11c7e181c4a486ab06c1448631b84c2a173288c9024d418ade3502807d00f1eee0584396872b052e4acc825c3d52409403e67186370a0e3fec9718b909fbb08247c44f8d88d237927a8c6090c161f944dc902b0a7d39d69b2937d011937963038e749b6b12144ad4ce399c60a5c337822502c23d445518a950efe255c4ae8bd9102e359c6da86fd1f323bec54a85ff15ea1bf48e48aa30ae212cc39592a3153a45bc0e68fe70cfa086c6f2913c9df71f2c16b8efa9eef0a5c6da81609ea3338c0b087cb0f8e0b5c7a8877f12ae3ddc3958d4ba4420f546a54f7797323bd27a8c16119c61f2c95787ac9e43134c2c5419d833a069c0994d4b8032352a742c019003644844774de590be232a6dcc95719d72e6440b87a11bca19f437f915914b9338e3ef82978cba0a5a5c2c6dd0f912c5e3e98db895ef2bb404549a98c1e42e24c8c72927591d761cc8f108a5f0d3c7bb8fa91f150a5e0b0852f221e0a5c0b0852f132237144d48aa715262a6c3588ac112da43a43ae49a993521d5c6ed49a984ea1ca41e790c91d0a1a824c8c1611e4214be14b81610a5e264465180171b89264614b81610a5e1f4c36e471f8fa61c7a297c297154e14bc93849358e521f2236ec3d507a64464438452f8a5e0a5c5538a9314be0e4c647896d110a1b723aec66b149914be14b816115361c84297871f0eba1f223afc3931732223c8ac83670d4e412a3aec29702c20f4c6e2452f82c20a5c54d852f1b8a19ac3ab85e3176603b41d8820d03262bda297c29715361d5c0b080ed0eba1c840c993950a5d1b763358985149914be49a8b9089770edc36e438f860e0e3a20bc34913210e3e1e691fd1f710a5e0b0852f0ebe0a5c25d8ed9071e338c2db866b082d1b5e00d801d11dd105e36b910f082d1b5e1a2877f12be2414778895717ba2dd45ec8a8f13ca26bc5358a4914f207f45ae85a71ea1105e36b8a9518a6255c5ee8b7517b20d1436b89a9137627c45108a7114fe293c20b8f508ebf17743af438f82c2338c2f185e10a5e36e414b838f1bb6287a1c7c4bb02c214bc6dc866b162e1464629895712aa30cc67185b7071e257c482895d15ea2e642838ed90e722e144d58a1115821a9c35c80ed241a490c5194b8598a6257c4828b8512ad338e0b08f21052d1d561838fb88a5f05843aa85dd0b6e1f4c25d8ed90a5e1dfc4ab895f17b22dd45ee89051de219ac1a293b10dae26ec4f88a9514e229fc20b8a4f1ea226a236bc77f12ae2f6436b925e8a5f05843aa87c30bba16dc3e9875701da1d7414b84bb1db21ce428c877f12ae25744aa895f17b22e645ee8af518662414335852f071d2e165ec8ed9181a3bc4671452f868a141c28c85dd0b6e0c1c5c289ab142227845238a9514ee0e8456085af0d721adc406920d146615a429780d1276a33ac18f82130602195421b87e8970b0d142ee85b7170a26ec5108a7f149e4dbc4eb899d201e1acc7c084191172018471cc39f23c92e1618385e30bc2323c635838b03de0e0c0eb858702a212c403a837f04ce3f721c7c34517b23b645478a9d142a26bc5248a7924ee0e3c31981fd1f021b1471c475582c21d4490082968daf31ac2d48766852f05843aa8297097619ac36b85b70bba1dfc4ab8bdd1b723b641a28b85068a1dfc4af89051de2255c5ee8b7517b229644cd89d114b629545298a3f268232547a8c52100d52e1617e8b8514d22ad453b4b85868a2e125f3c3d3002d2e1617e8b85156a2f9a5c2c2fd14ca2e145214be7930a290236bc1610eaa1b5c14b475f8a1a2f9c228911919461ca498f474d89e24fd236bc7c70e9a330a14bc4bb0eaa3b640b086d70efe255c4ae895517322bd46198ef5137627c45108a9514c22a74538875f277613c43358b41149e493414b91191f1606046eb8a1e8ebf14342ee8be7194644643948f65143d1b5e3af8a9514c21dfc36b89569df70f5450f49f397ba0bf41a2838d1f5222ac8cd89f28ebf) (ReplayFast.packedGroup 6 0x243c684852c9fbb297452585071fba2322821ca590a0e45647eec6a71f1303b42964db583ee2cca6cecdb50146081c6ce8f649eef00644774d9d814614342288561021604342a88441087e285c6938d9d0f160f4c8204f658cda284c53089f114422a8c54a8a71149e29fc9b785ff09e20bf44c2834105d20e34443888117ba47e45d08af5186622841dd83b904722d044a990889427284c92f4f5187723d42509c66d010e4ce49ce86bb0cda45644b68f6505fa284a7b2c5ff09e20bf4425408794da021c5294db5814619b46da4f3fa7462a9279ecaa30e0e2aaa78aca910e0e2a5a783ca6114e2381e5558a3b267a35ca6dac20725353466024808f1a31361e99586ff153d35063838d86996b482c52046d780321b5a5b5c72b1e212bee2e190429257076c023487785f622aa3d6cf151501130e7848a96848729ac3888a72840f199c05141558f8e05543e541398dda1e92051c0a30cca04e20aacf83144504e6121829702724a3405186650486028c14b81390c6e297c5508a4d02aa081c92084c314de1eb42288c671fc61dec17d82e9071a041451c909d12a51eb692084c314de293452f8a9b15423c8439982af0c7329f427886ff0c0e28744f689b705fa0d040ef8cb504fa251c1dd8439127a220440a8c571f423cfc3568c68840f090c5268155052e028c0b0813914be2a6c3038637154236c47b28a7d225e130c53784f103bd055614b824315420584174813914be2a6c30384ef02aa36c40efc2fd1e461ff43b9415581461dd428982430a2a24dc2838a6f0a1a1de414b8aa102722a6c37f8a5f0c0e49040aa84d30b1e2b5c17e87ab04fa1a9c57d4155a4821ccc74786390f56379c56b8dc08273028c31b8243052e058430781390db23974322815512a22b7434f86a30e5a11fc0ef8871088a0f54917877b0a0e145474e89371a82076c080833c82ab183c36c86451fba08146c989371e7a145423f92748273028c3078637052e090c0b08aa702721de42898515126e05547bb86fd0e561cb44388a4d14be2a8490583d50d4e19140ed8335246e0cf20aac665014504e60518637048605847bb872b0e5a21c43a0858d0b1605540a5847f126e01d41038f8881470a5c1218a9314be2a8450e89ed136e04e454d80a309de141c2868a6f14fa0f6e35485ff05fa12649fa8cb507720eec48584391576275c7c240a384860a5c09c8aa114be2a4c54d86a90146490437e89ed136e16342c587ad026e11a42698a6f1bca1ccc493892b102e0abc487888510ee24ec59587450e860a2c67c83bb07b63e8460a44b5906a327209cc0a3052e19bc0b08139241a090c0518161052e19bc396872b096a21c2377c74126e6163225ac7410b1a3a9c0d084b48b132cb444f44b5a45e2f4a09cc24301460584396872b10e20a5c82540a384862a4c14b8aa101462a6c3548a5f0bfe05846d8813909de126617e8773109221dc4948cf91bca04dc9f9413982c20a5c1218a5f0ae22a84051927902710d866f2874505eb248c49c413995262a6c35486ff0bfe28744f689b7154e45641c98e0712de49ec58c827305ce359c494825f0e86379424c83ef096a44f446580610fe600441dd81390602428a051c2970cde090c0b08f77229a16243e783b714de297c6b98a3900a20d843ba8095090a36d417a86a501460d5404b82488b13090c0b08ac506c344bc908887084fb3e8c53e427385c21c2c703424386c2058414b82730b1218dc5b587751e0e391c37786fd0a0e143428987790efe25744aa8d6725f601c4984858f02ee1ea43d587c10d4e18e49ab827d04864c7a377c6ef040e1912783c16116d61f3c1db8507052e0d84139850d0efe25744aa89611ace1ff495783451e0e1a9c8908bc526323d6c83e512194ba296c37f931c9e0f1eac1c592d1178a48f498c4b6b852e09cc5b5924102c2162c2698a0b06c216246f887c10b1a4abc31b84c30dfa314c4ab895d12aa257c40b8d6717ae3c1c89086a7263f4c7498c8c57178b4a1c5e28a98a63b297462b8a3e9e0f162c234924108a23c1c07881050f561a9c3178de525a941f683e8a98a63329243038a410e9a290a988ca53193a28aa984c4d309154bee5ce87ab0c8a363e15383ae96d74abc1b0858d026e058414b82730b12162c89792110f9e408c1db837b16021dec31687ab15ae0314013833f0f0e255c4b0888f0ffa2daa1bdcd8f06f64b9e038848a96d718b43d5838b16d64b4652e923d147d4abe3328588a4ef06f451a4f6582c23d942c584511c2a4844085832f20462c040224589852e19bc13992770b11391e28a851325b2391a93bc4ef0a0e0894968877f12aa3b649fa4589852e09cc95792410dfa19bc1b0858d0b16134c51187330b124b9489392771b1d16262c5846926863c7c228810501e21dfc4ab895f102e2f5c31792d511f21622971d19913e516262c492d7993a28ca96aca6d193a28da968c77f12ba2bd44ab8bd914b2266c52e8a0114a6296c35489d71c3e2b847c281cd03ee46822c4c58914d14abe14b827306c2058493cc58d225e347456b815b24ef37d43d5521187a61f3a7b2cf651c2944be1ea87ce8b131bfc47c427386c20a5c139866f0db2183c0b086370c8a2544351847f0d3e1cb456e8e5d199a4844283850d0b12111472187a51a820a9c3e0820b00ea006c0bd912ea4eb)) (q (ReplayFast.packedGroup 6 0x9145a3850d0b1a162c93c806f1a5634762b08552968f04e40598ed9048a303c6f8932b06ae1fac2c6858b1a3a49e40378d2b02b6068c19b82fb168e2bee52a928115f52d1e6f88b471c5549e692f87ab02ee0eba92fc4a90de93f762b08553259215426f8ca731312298a6eec35918612ebe17e8b47877a356c5d7914c94470ef484e4989950226fc4fa8a25147a4114552476b877a22a2122c0b30fae3b2c0598245098f1f5c75e442f88aa1daa122c0b30fae028c76887d70f4a37c43d486eb0dd2144c0bb8793085e163c6e08b47099e131c1228460827302cc3e880a31da2262405987d10f96369c6ee8a2302723f746d34ddd8166369c3e887cb05ae028c6ee871f22321e4c19f8ed124420f5494e9209223a00647888033129613c406f8907071a181c90ec31f241b4fd444051eba7ea220462a51b3907e050a0f2cf0b0b52294c5168a6b07260ef40de88a8816746cc059850d03ca028c2b085530aa2110421f858b23d6183c194877aa3d7319c6df848b1ce23ed28d9c0b31cce079280ac5a915553ed6254863e994313f465041e183c228d257dca5b03c3170c59e40b395f629c453f84f113e226ec530857105fa07845559259267a39ec4bd8979186a212c44785ab00ca18243058cf901663ed20f0cafb14c229c453f8a2113e226ec0519015154607843cb90450ada28ea822c38d05fa13c40de83431ae631541dd83b9110222245ee8c33120a22846f583e915760b9c7c25015962a1f543938efa826b0e4c5328a73077a170c2d785ad026a2fe46b2828912f2223c8104d479a8e025c3514afba73a2bec05180091f4603762b680dca01f25b44b38b69276e31dc80a8a9e9f4716a4715ca6514e6338e51683bd20d23ca45fc4afba73a16a41c98afb14da2754502899f03ca0bf4715896306b20d5c516938319c6228c45084ef110a212c5cc8fe90c12182c3f190449c570e4c57d8a6d03ca028c2b68ce309de14542898f911c561e344c4c9890f8d38ae4a5877523d644549c181db114238ac3204f91872637fc98093f512cd338e671860f0e821dec1848d4b8616252a671c393260225bc4948ce2997b0d6c16e4b8b87aa3c4257dc7d50f962c5439387291a9526f65348a6d138e29020f2cfa3197a29c40f281e1954629847c8838d05fa0cfc0de80df063e2f741ab88a103c2293a0f2ccbd15f63e8c05187970ada28ec530838d05fa2a5455185ff14e2028c6b980df037a0d0c1db831f0f9e221c4448bdd0dfa2bd45eb88a1193a04741f480f100960b6c17483370676293c3bb877903ca0c2c109821f1972403c4de865317161cca65ecfa3236632f2905c56123ea119a8d9c5a914d20d5c0434cbd997a3e8c05185a914a6267c50289d514d2299453683930bfe2b0c17e827312da25c44b98c31121e221442589050ffa28b45dd84fb09fa0d0c7308c7b037a07fc0fb87e51f52305481585fa9f472bec3ea9119162a3bec57d87d50f962c5437e8bad1db23e8c77a50a387aa48227d1c3b70b52259c446896f1252294c7d18cf927ea11a409b84ef0b253e8e5348b1d14d52bee57d8fa306ae4a6a7d1cafb0fb6028c3c94baf9f4625ea57dcafb175e29845388aab267a2f0c6b9835b14752ebe851850d0b522ebc53950a3a41616a48d94afb95f632f60518d06975f294c4cf8a0513aa29a417e83bd0b1a04dc5d790a3111e1b143638979197a39ea57dcafb241729845388a95155629fc92c85ff238b13c473d8ed712f12bee39c80a31eba2bec3cb51b39eba294c5348a6505fa0e4c1de85ff17f225ec4bc884b111e13bc7eb4afb8b52294c5348a650726170c2d785ad1aca1b1c09ac99f140a0184468881110fe29cc9dd85c31cf626043fe897f120a0ef42b68135145a08940de85fb07ca139404082ea840f26e429f413594e229cc5208a6515f628b2051c0a3026a081c2838f710f1214c45c8852d02ea03b456393c082731f4409c87a90f96369c6f887a50a261b645ce9309144605dc8d9420781461984103514d94aa29946b98a2e88a307f48fc420788a204d40518da70fa2081c3e58c2d1312288c7eec4d31fb944be52c8a3f246a296a878ca77148648d453c509da51229b24c4c7cb07aa0b5c1db89890e56488494e8019223a35cc4a54fdd8fa21f2c3d28df51fb911460518661014619b4228508994b22a5c5348a3320870ef46b94451a086028c09a907d0a1a11442b0810b0b16154420284cf00920c2470886171c2d41f69d9904b8e7217fc83b8009259a266c5008a552502274451f8d610e0e170c48e84370872412c1c587ab0d4e4c748718d1aa0970ba41a085c30e0e16ac2d3904b16e247e435f91c4a0970c0417f87b30fd225ec40686bf21c1410e051866d0146199c79f4fdda5424eba70bc48b00e24ea26ceca6b086629e265ace17196904d6051866102692dae3e3872b1df526263e587c7144e0f545b541358146081c336929b026a298454a8a4f26de0bf454a8aa3130a0d0446482e9071a47e44438bdd25460edc5d088a1211e1f2c3e7823312a61e2c39682131476487450f4135840e028c6ce8fdd152229641cc82fd0cda291c2b38507208625b44b9834105d222143fe831f07d2254c06881af14662624299845b02693f7605182071b3a159c3368fdd0d76412c51f90e921e1412e05186bb0bfe159c283915912da) (q (ReplayFast.packedGroup 6 0x126459586bf080e3e2a24cc1ff0c4207347c543fb871a13c41fd888711022f745758af51866228463e8b410b4e3ea435f8c69102a101e38591990ca10fee1c682fd09e20c7c6d781ff03ee101c2d3838d18d22b8c46187e3086e0fec4518fa90932247c32a864f233212ee3848aba893321d4410853f0b8211d21fdc437186a34041fd8b4108e90f6e0598a6f14fa2a6c1ed857101662e2c32c8341149a0cfc17e8a6f1536181c13e892711220e3453e84f1154212ec3538de508d212642c583b71b6232ec72344bb8976081410487ab1bce0ebc0bb8dc125b216321edc4f1154228744f689b707b62a4a32cc0b314de29f427882fd1536181c4248af527ea2204485827d124e228c4488aa10dfe0e342b88b8b143a26dc7d4831f1f4236bc06c81ef168e12ec3538de50cfe11a412a825d04be12642c589b91b621dd43bc86591622391a25dc0b30146191c32087750b1a12ec9b54b47954228744f68a930d5231f2194d39d01664af42b880b3065219c45a3857105fa0e341a287830b52255c4aa8961137627c45108a7f17ba223c61987fd063e3e847d480d9169506e606c84f10b4e420c0fb840700c231a446581b8969713c41a282fd156a182430587ed108a050c7a88cf8968f1f7c5388b47185e0e4c71291c68fd7060c0a14329a57a1fac5388393184e4c02122c0b301461ce412283290e3e1b4c5a5899b1402297c5298a552502298c62985c3068a255c4aa8bd917ba2da461984330a7e16ac21c8d2b183a0bfc1808bf9078226e260ec9d11402266c338879d183a29647f081ef1b45307660e908301ee3e2a695c3bf22fd2d2e059824506521c7c3698739014615c45c58c2f0ce21e742b882fd071a0d143c1895712aa25845e48bd917ba223c5b487fd18da2d2c18f8fa103de03646958fe11aba0d147d0838d05fa0ef473d8d5b156a2dbc8a289d9171135764fa8a25183a2a5a695c5fd1b1617fc3208a96985f29945398ec318a52e2e4db89ed14de29f4554939b09e20bf41c683bd1cf625ec4bc8c351096223c21986090c164ba42d5903d1fea3b4a194c24501660ca452f8a5514b6314c4aa8b6919ce298c3e98aff0f8e47043948b8a865309141948c2f05fa0e341a2878312ae25545ee8b69063e34ac1de8f53269534ae059878312ae0bf46958a790c0e14744554d2b85fa2ad497b8ed91a3b1f4c75e4c2f816629f454d84f105fa181c4558979185e3d9c5544c2f81661b763e986dd23810ca612280b314de37fc62982fd12ae25544558b69065229cc1de917286532994629895717ba0bf41c68345063e27544cf87390fa60ca4088833110773af4534433189fa314c4ab8bdd18da25843fe8bd9071a0bf41a290bb210607dc650882310f2112c0714329945a471c1db91c0848b02cc2b8939d065219c41228331077a16a45538a7f185e314a198ca6f14e22d1c1c983bd238d0ca60598739273a0ca40888330848b19c41228111016615c441d8b4693531b444d4483b8ce21ce405182fd071a4f4c1a287830b52255c4dd89f114422f645ee8c6d063e3dfc0f780d9183a20ec54a4c1d8b4e420c7b58c7c968f29bc538899f140a0d141c98c5305fa24944ab8bdd111e16bc18e831f0b5a0a4c3f88c69108a20a44358cdd01c62446057826286630cc43f5c2fd27a60d142d48a7f25e62a72198ca6f14e2267c5028a6514d60d14629915707260bf44ab86b70d722f744a485af063e13f4818424581661ce4785939d06521c841228a6f14e228b41c98db1238d0ca6194824582720912194ca6f14e2267c50289d514ca28b45358dff068a317c8ab8393238e06f417e895712c21adc35c83b917ba22ac3fe85af1fb613ec1f48ae31ff2307209cc2fd027109162d48a3a827316a41c68c11154d02ce0518245066202cc28685610aa61e5c2c58ccd02720ecc90541398c1e0ca470840b3968e04e40598331048a028c3f583f91067183c36c863f08523a7432081ef082220cc5298a551456037c1a18ba311c2222c4888e4290671b64307863f0f4a19042108e2b20c624ac419877b222a47d41ab878d12a2119437984d707f920ce184904311f51fae09c80b3048a028c3f580dd2766412c79f47eb968e04e40598245014633f484485ff0e0e412c1ab87eb1a3a266c5008a5313a229549408a2b0b8606f406f8343123a10c421c858b199a0ecc230804b023a20d441c883317ba2bd45b4806917fa26943dd82bf1f15347638385ff175e38aa67eca2314b92d1e09c824501464b3406e8df086630cc40518ddc86c30ef46ad8d5d19f10cc60598139048a1cbc5a38cfd0a1a16342c584691a3a03c469580c5021a01bc0bb8e710f5638443538309065e0cc41bd827f20460b6416d923f265649ec1b08a5ca4f7288c995836186c21ed44bd8979106e205c6f2862e86c30d84999523f94e628f454f8aa51bca48fc64e4cfd848a028c93d8cfd14a629549408a5d1456296c2e18cad037a037c1a1897b12fe236c41b8c35120a2e8c08e853f0bf60496208804b0862049267ed27b19fa0ef48a64cfd848a02cc93d81391c564cac5a380a319fa4a242fe906300120d5c3f5858d0b161dec18492f10c7e4bec55f86ed0296122c0879023043e0cec1db92a913021ff48335289877a4aa44bc84f11dad33f62788a350b86181c67e527b827209146f84b478166) (ReplayFast.packedGroup 6 0x289c51f82e92242360c4a94c31871a2ffc8a68fae9447091409a8eeb186200245d78a229c5b466c89c4baf8ada01443368ea10be206a40cf8e2c944726245118707175d30c609a900f07f2388c1ac8f651861403e12280870bc6178409a8eeb05fa3e443e887a90716403c51781bd068631545ee8bff11424e2a807c4f120c21f4417e8bff229a47ac27882fd1392264c88e8a29201e16ac15782e90dfe4fd40ef893911020eec3a4863d1829453617e8a3718aa22043d286d9178941863e8906114f6453490483b70f921bf4396917997fe43c2830c7d117fe3ebc830917393c226ac508904514654186278920d18e5403e88e8a2714693ebe5488a4b1d8223227c8c9bb144229fc55189f1208a28ea775c5b714da3bac53983bd1cf638ac4c087fd1e4615b41ac8e0314813bae0438a7112e2388e3e88c2c9acb006c4a549718fa20e345ff8a41270625c44528a691ace1e9435386d918ae2f9637f8a6a92e30e34520938317ca261209ac245010e16dc09a8a610fae131c52c89711dd6294c52a8a630fae28044cd928113a20d0c0de8ecb0f52160c52d838b0f6630dc454897b1bb20f041df890f147e3b3c7c5497194c217842f18be71e211e6e36892a4826b091409a80870b6e25c400486690f3635943eb8ed09acb29fc8e28aaa8f371e6c7034d2d8fae37624b8c245026a021c2f085e30faa34b432d84c70f260d644b84d2d848a021c09a84c10faa178c2f0897105fa0e346969209145e005c1db8fae9a5b0bf43ea838d09e2284c6968a47146648348304d2d98e622043d28ecb0d4e232498c4c73871a0bf462a89851451284e3ea8dd892e30bf451d8a1f071a3ebc3948d2c826b021c53881350f371f5c6ec8008826b131c53481350983199c2b68da4826b1f5c1c682fd145a0d0c6ec8a411d822dc2043c79d273a13042d485e105fa04d42db8a6d18e609cc1fc8a6d0f3a29a404386bb2582284c2b6879b00a210443df846308ce46fc256c4ad09d909ce2f185e1072616dc1398a690c1e418c4f389711323006c184929d26fe1dea4b8c6611296108400e92211e8a087c1ab833a84e728b41a18ac30d7609cc4b6897112e6438444289050ffa07fc4c84c7393aa267c5328a6d07263e449808a6b12da25bc4b889730d561bfc4878885125224143fe8de51632097c12e8259194222cc10789910c460fe4534499193aa267c5168343037a31ec7d48c150bf504d63ce939d026a13062d482fd0b6e15c45398a0514ca267c73d8d65077a128c2d7897b12f2212c5cc888f09de13f493f9047026e31a42c8883f09a2050c0c085f0826b04d42f085e30b521f5439087c90e42289c6399221098104d639c899100123e8c1ad85a90f3a0bf48078ef5001204d473249918b6e17842f187d5132216a432d8793067e0bf453291531da227544cf8a05072628b40de8dd91c4629042d785ad218a3fe28a9c4fb086e32da711c39311122f744428905114225b42fd83e91582137416d8e2293230bf43ce8ef512da259c4b9888510961ff44c884f1277526463ea839314d2261498c879b0faa28b41ab8e61076e26443e4513d877a2aa289ccc69101a1f8c42980d9063e0c8c1a08200a24f0eec67c51239f0a447e35f81ff16550916059824514bd202e38c880aa22b1ebc9545043a0864a0a706c01f1c193f6e9178fdaa12f177c9764f6783563d9a1bdd22f06f502ee18080ba9b0f1ce46c34eb386163aca4f9c03f13e53d3e1a18f4e80d72ea40354b89898a2e22625cef11895081e04e8206a0f30d0c91241b7a2a206da825c09f22a53ebe1a18fae9a33010c68c50438a1a4d2261bc439186d38361858e0ca07b02449724ff5a6a63de27edc1a326c13e5600e911e9ecf02449194a038bca280a24cc60b09313a1600e8e8486f70c1c1bd4abfa5b22afa7a8c1ab20f133162898cc49da70c349564ec38c0e493275ec5dd16a1150e17e85429d3b0d148c640bb89ee02ea59cc72d16713a3630590969c9b1dd47ca4e4785fa4da25dfc50b177d38962828e9e9be3141c2c84de78c2e3a32249c4932625368e3ba9356890702542414d8b892644f21bbc377224d35762a6912299230ffc7264c2f95c631a455d84990fc5309e6348f8b0fc617149a74c1d8bee0f9a145c28b0526216c2fb874a96970eec0da917896231dfc1a282fd071a37344aa851d27e920868418c7d03ee1af47c58c690e1232443f14659813a027c1f443fb8c8e190c5ce87750c22184c89c890687b71b647f0432998a625843fe895d15ea255c1a2838d13aa28144cf8a6b1bfe34c4570843925c5091612283290166028c2b889b713da28745378a7d17162a8427882fd071a411451c83db0cb216ac1fd85fd0bfe18243058a930db2190431f81ef08220c74440888917ba22346198b7d1142148c7d480d90fda21140a18f5125d1196619f8341149a014432c8821061603fc19b83d507a64c3a410c741126d196665d821d07a6093a103c1b50bee081a24cc70b043219421fdc671071a0bf45378a7d09e228744db857107f6183c36c86410c7e07bc208842108520c74443888917ba2e8457a8b7d1142148c7d480d924ea145449b81c7040a0774526869f0f1e1bf495c43fb95420e3417e8a6f14fa13c450e89ed136e2a4c1fd80d9063e221c440888917ba2bac57a8c3316fa22845a085231f52))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x29e4880917895f720dc4428f4e8d032bec76c835f170a228c493893d190e1f441228edb09c2138c05084f11c4617e42f985ab0f520e2c77186ff246a1d1448e899705ce10dc0308811119621cc239868121d6194448c8bd905c209840058c7c9dc729241a093de9db7367c3a186ff14913a1e37f8e6b85c21d12711c041007a00fc6c24c878fa21ea41c58bff14960d040fe8d1b122a222c1928c2d01be28da5c2c90f11b620dc4428ba90fa2346c5ff89fd1e9e3b6a57dc7d114da29ac37f8bff1ad1062e43a818b15f629fc53889bb13e2288479e8b851529062e43a877d010e0d7c2b8818b14fe29c44dd89f114422a5455184f10bfe388c54e92a3190e1bfc493893d1f322fd63a2874305ce0b842708e2b0b8a16ac48e881100c210dc43988cb08e61a0413090eb001619445fa8c7c9c5716ac60a4e2396422ce450f83d11c0d321e6808885106e243c54a8aa30bfe28844dd8a9d190e35546988411149e3d3c218866d147615b48604dd99bb2381c36b8b3996720c3c0ac91809c0f055c57c8af69bb30f3c95583d1003a3dda0c5c8750b52062a57bc0910bc635d457b45278ada149a6bac4871cd5062e3be808714d2062c5364b398e5a09d459c86151acb121c3524b21890a1cac59092da90af17fc32888571ac926561e789949acb17fc3278f99086e10620c5c6bb0bfe2b0c4b68d0121d229041e683571832084c3288ae10dfa29ac900908f0bc6062a5c2caa309e217fc55592590b56247421b8b84987f17fc278891d087224f44bd85a71a56269440a8f1318d12e162ff87b312f6243c86b884b223e169c8c14afb9eba16a485e48758efa021c43a87d7215921d661f887515f62a545388a7f24b216ac27885ff144227c44dd8aab09660254049877d010e15c418385a72276359482b8a9d0f662cf44bd897905fe0c0461a881717092bee9dd85a915f53596242872318622c840474afb90ea3d7461f877d010e29a457d84850e460c1c5908c3121ce023a61fc8750efa021c61f85f10bda06940d481ab17d30c1c19b8be9067930fe43a8c3f152a29c453f92590b562aac3be8087060e2bb46b2897b19ce2a746558c31128135965768a710b4e0c1c2ff8a7f09e228844f889bb11b6221461a90d71096019429f830101e210dc3f18c69050211ec4a08f5f066e0cfc1ac80690a424dc261fc5a9187d32ae3db87b3076e1bf474d4c3f90ea3d743be808714ca29a457d8307186230fc4bc8b9915821a9c57692cf176609dc6ba4c3f97f232a41db86fd15da3a6c4a54c318c2a32aa604c359171715b483948758efa021c34c87d5223221d42f192b290eb1f5434c87cb07a221d450f4b858a7e10dc3f488c7101a11cc35a867c95f7090c53583a11952264661f8c8e9313121c13b808a90eb1f5434c87cb25560f4498b41fb83f629da419d0bd14e51e6e3078fc28c7325ec61a8432848b1f445ff418b8cda2ffc1ab87970f864eb42b6821f06760cd4185810e810f021c0c58607153617fc54985fd14be29bc1228571171617842f18dc50e5a4f4c36c93651065062e0438a6f14fa13c452f85a90316186c122857117162a9c3cd8aa11b8a178c2f082fd0b6e213443a8fb101e218e454d860f0db22644419d06326ea364c49b46398b6e29bc53e8a5f09e20bf442688751f6203c44a3888104fa249c8a98a1d136e27b48228a390b560abc2d48aa70dfe20cc3e189710c7229324b8c355243d20ce1c682fd0b4e1e94353867f04b2097c89c418b810e29bc52f82450ae22e2c2d48aa70f362a842db8dc5055e2a4c52f838d05fa29f427889ed143a26dc13e884d128e32dc4488875121610e47d8912315760eec0c592e88f37371439487d31709078662a8a32810f09140f0808684e7106c0798ee283c309cc30385ff03c2298c52c8a5b0f3619841fc883327391e6e263939c83c309cc2f686070bfe17f43cd8c09001207849308a7714f229fc33182dd8db20f6c04b869e83c309cc3cd80090eda0b742ff876f0b6e25c45d780091312422467e8e7b0cc625ec4bf88db186a24144198ba9211a3bc482281e092e3002416e8baf12e11e6e13985ff0f36131c3eb8dd927651e6e16e8009175e1e6a511c5a915391e6e7d18e0685bb294c0048baf1c5509ce2f185e10c0e17fc2fe82730f360b743e88afb1446296452d8d651e212bee53b8a791aca4822511cafb0fa217fc5118f2f0fa2289c76c4afb8fa230c457d86070bfe17f48b98d65146a27944d78a152089359636c872d254a1f2257dc019003a006c88e88c50072227482242dd8f3609cc9ce82dd12e316a47c8479b84e6178c2f089710f35288e00c801d00363cbc47749718faa131c7658ed88f371e6c09ac3d302691e6e2d48a1e84e7178c2f085ff0bfa294c6ff8a69126a1e6c53683f912e209cc538479b8f3604d249ac019003a359216ec3590ada0fe47b28796826b1f5449a4087848a021c09a8a2315f6388c1ac82dd14ba29845d7907c9c47388c5304afb94a616dc52a8a5d0b56021c5308a0113364a044e885a71dd6302453187071d0e28fc174891d086e41f4330883315f6296c17f83010c761fa4357880c9d0f298c2f683571d5e3ebc78883d709a232ec2c88015066e0bec7438afa9f5f06ac0d49055066e0bec917848715f53bae52e8a2b0bc2178c3e88f110f4a1ea4353838b17fe) (ReplayFast.packedGroup 6 0x30fe539873914e21f6c1d08ca913021ff41fc8bff2705093e127818a983b1d146c183e8932b36341ab8eae849f2e5c3618a71049e46d452046c394e21a9c3558994849f2e5c53883a10d8616bc127499594d6183c59c8e5d132a381c49a46c385ce1b0c6fd4b978fa245aa127c5ad044a20dc502899f15c6200c0278307079a0fe41ab8a2d066e0d0c0de92ca831729b42638a71031629cc2e1824f12da25ec5608ca90d4e090c0c9860f1956418c967424f94da062c12786fd0486183c36889a921921a7434f89351313262428a8d8c849f29b40c58a73098e29c41d0835f0ae232a44bc89811732205c3fe8ac10b5e16b45cb8a411a02170c502899f0c36093c17183f912a628b25cbca6d098e29c40c58a73195225e45cc85ad0b5e2b0440b8d010b8628144cf861b06be15c412786b910eb29ac307868186ae0fe47578d8c849f204403088731262232c36486070fee159467090eb086e32020c5c6990faa44644ca89350bc61f2a06ec8750d02062c3ce877d010e093c06e8a97135627845088a77218e3c545488c1d148e0ba4103893d12f61d1465687bb0d4e2a3c1db830724ae30c423f8b9721ce23ba103c2e9068216ac2788885186a340429f8e7d086e1ecc4be89811ace1ff43a487450b4e30fc62e91df0c7a0efc1808206987f204463489310fc61b341808b3c983b29dc60e897b195a1eec54783b7060e0d5c92b8cbb18620cdc19a847f11de4e647ae4c1d94ee16ac2788a1113c226ac61a84330a7e19b40788439060e0d5c3cb83370ada0edc51987bb068606f463089810b4e34943fe83e697eb170c2ff84f1123a10dc21c890f186a340488f9085224616ac21993d71cfa203455d87f581ee1fa23c7c93d0e920b8499285f792f624f448087f50bf5037643a878f14f61a045408707049e062c3be808701ba228c49e897b0bee43c4521834105d2321c3a486a7060e30c45fa83b7183a1eea5fad25708fe2e5c5fa45f781ba25ec61f893d114616ac54085c70b9229ec3838f9913b228244d18d250e921d142fb86bf182a149c1df8a2f06860f9a61fca7b176e2a025fad0e71299037653d8a810e0e276450489a3121e21944428d01223e0374521834103fa0ba48428e7d16ba08e420a930315c631a440187e3009a0c0468240dd844a19b406e8a0913462bec5174b03836a17ea3fac7bb07ba1d223c7cf2f0bfe093c278868103161df40438e2317ea2c0c3c785c30e0e16ac3fa8b7992023bc461f4b0397522de460647f5921e219460687f513fa0d0484847f59a022ff41098c35086603c43fa8afb14520c1c1ac83388feb0d041748d888f1f17fc2788e23137e2894528834105d23624451893d0f1e17042e28b030e162aec3fa85f31b3d2c0e1748341190e1d2435385f720351e3e1a082e91b1224040fe85ff09e2388c2d5878f0e161c2462d8d1b210a447c39d8ae3160617ea62dc90b122a30cc434853f0c9a08ca3c7c5ab06820ba46c4893d03fa17fc2788e23190e3e643a4891d0d7e138421b8ae318d2200c62d886311ca24643c782391f622aec07a804c98b722ac8688c5a9b1307f42ff84f11c46243c46d8865110a421403591230472037c6c44bf58bfe093c2788f2f1c461a043be808706be15c47b28901127a2fd42938fc30b861c1c2d58ef1187e1fec7d189929f8708942ff84f11c4626fc5128a3d01be0d0c0de8fc30b8217147ea870b15762054400804f023a20d4807cbd922453f562ff84f11c463e6486986bf0b5617142e08c69102a0b842f987489f8728f47d180f1060e0d5c6678c31066e0b4c10e80471f5f0f2c89d4fa3993a429c7d84bf592f624f42ff84f11c46361c74c8bf50b8632b42d589af187d2fd649e8d871d323e6449385ff09e2388c4df8a9f0d522fd27b2c2250efa021c4878c35181a149c7b284330e0e03c468091c91f23084c667c307199d3d965128afb14793cbe1278681031621d43be80871e5e292c2d58aa51eca25ec6738a99222a3dde1db830724ae30c436f847f172e439c0124f6583fa0d042ff8a1913d226cc48788db10ca221461a86270b4e01ac219841501b2037c0788fd5146e200c1ac8307009a0ce410982349e5f21d4340824f0b562a9479788a3120225ec6738a9910ea1a047b08aa51a5627a44d9818b0efa021c7b287bb0e36149c51b81bd1cc2413c1ce8c4a9ecb19b41db830706ae1e5c92b8337066a15b423f9399021e3d7610f913a9e5f089450c89b315f619b406e8a36849f21d4340818b0efa021c532899f140a27545348a7314da170c383824f14821d9c1a082e9190e1afc78988a3127a25ec3a489a51a5630540dd922c9e271c1c64386bf0d7a0ba41a085ff121e219468086270f1e30146708e7d07da106445988b9102a1f8c03083c106020e7c8fc4c87a1ca346a127ca6d0e0e170c112866d190e29ac76d897b106e34045fe8213060e0d5c3cb8335067215b41e480f1145a093c1a18eeb837a012c08d4edb8f760edc183835724ae30c419b8cbb08fe439c0224c878e0e170c2ff86a9195a1fdc31d897b12fa0b844878d011ace188c7f388568d03062c43a877d010e1f443d286a71c4e3b643408a8f15221bfc1228a4718ae24f46808c870ca11a060c5877d010e1f443d28e270d4e21d42b88680990f084c18383cd185a44445c2ccf520c51a063e8868114f6)) (q (ReplayFast.packedGroup 6 0x269246bcb3900364aac70346fb961a1bea3a3c513090e342a372c6e51bf1062e038806f0ded03763be808701ba062c3a38b9727751d1e0c593bb031603743be808711ae131c53d8a8114ca276450489a30efa021c2d385ab131229e44ca8b590b92171c2f985f51a4a253455d83bf1ea625f44c08d670ffa1d1c82c83e4929b16dc57685f50be6236c30389d91412268c2b888ad1f0a0a041ce86af08f61d1c4a6893b128a071c40b87fd1fca37941f4884b09260c4c2914b59934628244ec8a65132a340441b85ab0b4e335c5ac8c4f12fa26046928c3f1ace1ff41df824f06820d0c5218cbd145d313e1e08cd713021ff41fc8a2f193a3aec65280f11f22290a61fc5ab0b4e2aec6928f850d5e18ea5acccd712fe241427083f918f228ba4cac5ab0b4e24f44bd8cd71ea617242e385f3077e2aec6928f850d5e1d1a4c4c3070c1e1b646188e4320c647a4627424f87c20f9c1c585f916b21eaa0c5c77d010e037412788d7031626242d48994934b019c69383071b55265637e899515461a643ea8b152232178c50f49958dfa1bfc54e860f060e0f348318c311d3625024c4c18b0b521df404380dd049e235c37e8f3d1556415c30786d11352432434e869f1312287a46bc4c7172e265455288d7265526565cb8d8711af1b6430786610ff74c2c31f437f873e2b8a139d0f304f5093e06e87fb04e6093c49e88a303161df404385a9172e293c1fc8661079a28ec1bf8aa30faa44643e585e3071d0dfe1e6830705d2315c4a986a707162fec0eb8159002a254419e864106fe38ba3fdc18b049e1fec4bd8ca920291fee139824f12f6062c06e877d010e1fec46b48f58d4e240445185f911c31eac1c582308ff724f4451877d07f21fec2e18a51147a315c174905912a51fee49e8e991202228c2d588e1068606f47d185fb209e00f43fd80f509c234943a2905907d123864bd893d145228f462b8ce70f7617dc18386a7146a0edc26e925708524e5246bc4c7154a3d8467387bb1eee2a6241ec3571cc909ce3be808701ba062c127893d12f60fe41394807860e0cd2139c22509e223d44ca80df068606f413988d711c22cb4619883d1116316c8469011193a0474079804f10021f8c30582ff0ca207246824273932a06f41a180df044a186c13988e911da2bd441e8806932b28f46738a350c1e2652139c5a91752089430d827301be0d0c0de8ba30b4e10444d28c3f123e2f5c08e809b009e106c4018f811f0a17cc9c68f60987f0c1c1ab89950bfa19441098ccf066a39c41e48fae934b131c43a8aab19ce2a7247acb97134a247c5eb85a919b50fce5d180f3187d09ce51e8433060e0d5c4ca80f1066e184430983c9079644ec47d424f8316093c13980dd11ea186c1f983f918e9316e21b9252809b2004634804d03f208e21f9c4f1186a423446d8ba91a0220dc06f8343037a32745d1811d0b4e03cc1f98c5b083531d646d85a909e230d48468ba9147a27e451485c3040d23d63be808701ba062c13983f9044a340441b88db0c3623d406f8343037a201e5d1811d0b4e0fcc20dc04f100e106a47acd01186a28f447a843284e71df404380dd172e062c63a861b19be293c1fc8d011cfa27c44dd883711b628ec9b88c9d0b4e0fcc1394cdf906e32f466dca3b193a03c418383cd06ae0cda63ac5a9031531c61098c1898b739f477243f3886e0fcc32749a586ae30644ca821320c9093e06e83f9049d21d632d879a849f062c2788c35211a236c5d48875049e340441b80dd0c3616a44d284c7146e4ca496a8f61149603cc7c08e7d187f169c77249a5986a236c5108aa300ca496451d9371149e196c07a80f30a7e3e042088439136a1e6c866487581ba0fe43be808701ba062c5cb88370b522a8c51d86990faa327488c80f1143e0f340ab8be8849f03741fc818b049e03743be8087134a131c2d48874934b340441b92d511eb265407885fd1b0521d63318c3511b62a8c032925926e203c4208879b199e084c866424f831603743be8087172e093a361c5e30d030f443e5424f8b52284c551418b81ba1df4043818b049e228c49e896d12f621d437f870714d629cc3078b970d8629c41d0868114820d041748c711b3d21d60c5887507f223d2361cb970d8523d652082e90e92138c2b89383073a0e7c1d088f490eb32a45398875197a28b243ac1bd068627544cf8b9714e21b0c9f08cdf18461d143a185af14d60edc1708c151672423c0c08934849f1df404380dd0316093c3be80870e0e29cc5cb86c314e221d41fc83a122864e0a43ac77d010e1bfc43a493f8782384a127c0dd0efa021c0c58885049e29cc61f879d1a0215c449f8a4106820ba473e83f90b8628144cf8a2d037a26941ce8c5b073e23d262dc4e319b6413a4d2cfe907d2227c5b49049134a34ac4dc493f81ba1df4043818b049e29cc61f83f9145a06f41a182250f3a170c6808885106e27542b8893f18b631d447a839f190a036c7f480f1064a398c6c1cc6f199d23d6502899f11e931d6356904f1b1229aa62dc6af23be29ac6c1889e927f28b40de83430cc2221441b893f073e036c60e8325023a0b6c0f7804b18e924fe3ce85c3140a267c2b88a2d037a24fc62d839d11e9362647e8d8396d23b6a62dc5c3145a06f449f8343183a0b9c62d493f89c6413c49f874298b728144cf857111e9) (ReplayFast.packedGroup 6 0x6c4838025134a0edc7b88f11143e3be41c986ab223a39846db9158802704d40094cf58a0e14d49ad80eb081a4b9a009cef90a0e33d400985671e4e1e443788f889c5f444c1c240138a0e1ea400991130a6933d667a90629c4f159c9754cf59e4e33d2711d38314d938366cc91a49c130b3460d4e078122022c18782729b8329ec943853e8b0f161c207427384e60e223ccc799152936d66e08d9980e2397a6cac67d053e1ed26c1c01d00361d1a5b1c0950126144c811858a960b48d454b48df91be1de492b86df08fe1eac5b1858e91bf1dec7c98b050dc21eaa3fdc8df02a22e743fd48df8b1e37042538fb485470c3446f838107120a8c9324cbd997a28ea6bacc510701359654a8aa3190e293a6a4c6110c260232697c6110c26023a55fcabf0842023a60dc30f1835345e7a28421011933f612a82d899bf0cf400a838888f72bb4138826708f60232668c60f04de1b6c3514cbd946e0f645194cb99cb20f8a633c643055218fa50bc0dd02ae2bb457c808a81bb02440498d748167037428680ef0bba02cc2b093210aa6110421f8a170faa33446338d27079e38545768a0b0e8e0c343978cb90ac20cbc69d8c1900a61e2c7db4c6781262bbc1e88e072481303e1e687ca96e726bc4f28a1515a921d64d589e114222b523a3c049008a15621adccf91b6a0d9a197c10506b231e47a0425187ae4eb20f2c2f1043e0942077c0ef016616dc19780dd06b61d1c43a81e517863bd45b98f0a83cb19a40f24875865e345c06e474781ba03bc059832f10ea469c2ef85db0cd20d5c3a3879690eb1f5c765435b81ba03bc05985df065e196c2638875234e07961ad8f070b5207941a18a2c90eb143430788750da2418c2b0842124352dce4b38b6919ae4cc2397c6131a9114a69fb838681df03742b0832f0cce1e5c397850d060e476c8fa8b7301de36649f28441087e01247af85290a9e162c65c848b094a3eda077c3070ac2143430886131d0603bc7ee4b73860e03742b0850d109e30c47ee92c301df03bc64b484f861a41723b5c0df023912ae2328463095613b22c4c84f04011026336835b86b630f2197c40901ba0cbc3ed85890ac23b3494d4589865e1f6c2c480dc865f102405985b701ba0cbc3978561192e0abc5b992cd0ed60cfc4b18c0e8ed733f46338a6b145a294c0de838d0ed5319e995939112fa26046b387fd0012266c4e88a3f14560ba462b8ebb037a16ac3a491df189f0f0460a4b738ac214340828359187a2dcc229855496e704141ac8e0d02f11cbe06e85f78ac234ea197c0dd0812158469d92cd065e03742b08d3b081202cc2ed8c670bbe325c397908919fa17dc3c58ec1197917de06e85610f22102405985df192e34ec39785db18ce33f4197833f2112014c2db8707197a1a9c5b98021143610c46018d0111ea17da5b9c50d19be313c708432f81ba14342b08d3b081202cc2ed8c670bbe325c39790890b6e38343cb879519be38441848e83090e2dcc353832f14c623245284cbd8e0e00246438a3e8e5f1584286810506b215543978e0d087e08840234c678a1a183c36c8e1120c6313e5b98309090e3a0a3a3c54b22ee1cbe19c833b0eee0c2418583d7059e0b5c6b2808c865f33f428687070bfe1ecc4bd890f1a023424327843112d615549ae832f2085102606e85610811168e1ab8e088813168c20487db0e5e03741838ecd1066162465e87470b6e176c6978c4f265636542d48799953a2a8c91a8a4e8e8f0c1c28692830aa63f74220810d1ebe006c13882210702360c16c458986ae1e62204c5a30e8e037428693e50ac2319c3a385a30e5e037428683071b1a34ec2048c97079214a42a78589189d37ee6b48a6c989f313c54b458981ba325c2ed85b700a614346c685891b321e2c3d284ad08be12bc8f045298a52079c19e4d9988c6100c50d4d95951e28cc66b897b24e620dc109857d193916261e483071db2201c10982cd07020e2c3fb932b24ee19442c48ee29b131a9c3d18d98881314346c683072506102474181e703d611047af88df0702360e15182f89a770d5c7014c978bb6177c00d909698cf037465e8fa5020a0d642ef8c96989f2a945288a9f17df361c91a44b18f5612c48c847478e8e158406e4b9f8bf62fbc66b47478e8e184c308877701ba14347418b9f0bb6177c00c883d01df05642868cbd02160f24067838302fa03ba5f5cbeb19392e7e2868c670aa51d1e8ed80dc8b47313c06e85a30f3a1d1c30a861725ba4ef40ac8b9f1a5f0f241e58f949a170a9c10847478b46313c3ce80dd0a1a1d1c6a4850d27ba4b723a3c79d0a1a121c3a387410b2234ec0a882750d4a0b5c6978c5185560ed24e7c10518a1168e62780dd139e168c54a8aa3149e3cf464386a71b06185430b8d0a9b070c1c06e87471a1609dc73b82df0d3e08442428735054e468a685c5610a1a4b747ee909707924ef265ec3071f4a04141ac8f410bb63d7c01345a3a3b6336c286877719be056465e8b9f070e4d1c2d14cdf8c2e18543bb8e83008e01143c6833899b7389c3d249cf939e037265ed19108fe439a4e7c30723b60d5c618861718ea273c0ac810b07962e7c63cc085067131d602280470671313e06e860f23b530fe211863e972f0edc6814b59890a4b642c84b0da31e335a57bc20f0c51265693b93de93133654551494d95ee))) (q (q (ReplayFast.packedGroup 6 0x3faa226c50724861132378c3cf27dd11ee23d919483170954341412d8a0e032c2c681510b162bb477e91ff2401032e39f812d0196004c54d8aa108561784283916726b611a40c58021091632bc55392270d5625bc4948de48317141c215916726b611a40098ffb0ad22a6c2ee8aa11b8a178467a818b222649143d587c30f7e1a9c3bd8c450dfe379410f8817138e2932096c0130e7e37141e780cb0856459c09682cd163a141c378473f819610ac8b385071ff615a45de859108d21cfc7178d8a9b730d2c923418b8a0e10ac8b38ffb0ad22ef42c88efd208633d4037818b0916302c32280231b2f19941054d8b9d16362c6cb86ab0efe181c6dc4e2f8196141c21591671ff615a45de85911c661cfc00987df1c5d38ce2f185e118760064821848a9c5f10ac1e7812d05a21f2239fc507019610ac8b38ffb0ad22ef42c885dd0bc2004c92287c30f7e1cfc657848b0c221dec6c58d971876311437f860704260d145d24d979b2e296a6c5cd9714b932be3769354988b141c21591671ff615a45de85910eee030497d904313ce01bc245802304fe0cec16c835d048f091c12086428e7f032c92287c30856459c2838ffb0ad22ef42f185e10e5e1cfc61d80191d9a09ca39fc0cb248a1f0c215812d059a459c39f8b1d861e02f419e473f8a0e032c378cffb0ad210ac8b38bbd22262fea096cc1b1c5d032e0968f87084e107c208801301962a4c54d8aa10d5218042ee8a7d13da26dc2b886f114be0bf431190950dfe36ec4858bd909fa13ec21c89231276379408a8f991c6611ca378ca930bc6178487389371f120e2c8c88cae825b004c0658a9315362a843548601025a004c54d8a5f05fa16dc2838ff522ce15a4068935b147211a41c68343037a0c7c443888917ba24a448288a10cfa17ec39f83e8825b004c0658a9b025a004c5498aa11b8a0f3c37f801315421aa455386f10742436c12a8e2e8de3180460d90e7061e056412a846907061a141c5892912de323a096c0131b8a0f3c2838f7922ce47942b48591025a497c3d5911318360c3c05e92288197178c2f080130a3215c406586fd0f7e1bc46228c3b0032006c36b8025120e30ac58e933b09c22c961078b251b15311606582d10f7e1bc43e286fd0a3215c46228c1b1e0d31160658ed90f7e1bc47408411188a4a8c5ec8b990c4645bc54793e115213a0606587bf0de21bf428c85711d023c1e76c877f2526255c4ae849f15ea193c1f684191166230c7838f8d897a362a783c81717324a8c33e936d1e0d3a0606582d10f8a38be283852d22ce15a45de8e2e8de31e943d4901b05561bd2065c5e30bc2141c37880cb1876006400d86d7004a241c35486010efe255c5ec88170c4610448b38f8d26b51b0e30086c327e939ce2028e8099d74fd45304ad7953a180454a40cb95ae2efc67592490196177400a801307a60cdc81e835c99d7008400f850722ce030465f4ad78de2178c6758411249239cc56b8df50f56415676c929299d71bc428391671dfa4d6c0be8df508d21eac9518ed90efe255c6758e8a80c719bc031504380e2109c77e46f18bc6178437889a4a0471bfc54850158fbe3ee2378c0130de20f3c9c046f18de2141c3d59191075a109c9f28efc8de31bc46fa85e30bc2405480d848b2322439c7c4808ca037141c21384a923ca164280ac021083e3bf2808d05b011940263a0858b0b1a11fc0a58e5526c53fae0d187ce889b141c2264fd5994222aa5d5c6e117553f0e30491529f6f2ce44d24fb58fbe289a7d7cd971e213eb63df87c30bc6141c59c913b109e30ec46c877b24ae237436f86a10b220de43d54f8fa5d23e3c73041558fbe05527cac3cd1f293e963ef8c0e9f2b0c1c90090f30e521c9c0ab89a49dc73b8c3cf83e09f273b6c7d68c529f232e7403a87ab054e19027c4c30d003609c495583809eef41245654f7187a625c27b2cdf521353d7680487a885eb0bd43a14f45952a26745274f2f868a3732783caa3153a23e454a4ee5a2b229643198a3e98571aa46154ee39732223c5608edb99f22982766c30d11b13b062d78b90963b1b5c4388a1f24fa2c72732ca9b15261ac45534e1794b235843144cdf9c2e162a4a6c1bd1465004e00985dd1f4a41c2009c0130faa141c2b38feb19be25343c591f51ce22b141fe4b57949e2a545ab8a6087fb0ff4255494d80263fac28391f119be417c4a685670f2e39942f085e30f864eb4296841f01da0234831868f1afd39de1018a3312a6291a66fc5670a0e39dc1ac8e71083e337c9e0853099bf0f346c683070c3207ac0f38cde9d5f005419e4e7780261f543e886f10ace141c7c487969ce3159c7bc4e65814648046c68c1903ce46da4a6c3cd1672213c847894c9cbf0d045144db78bc2178c3e193ad043e0cec19a830b13cd30ee2f085e300392e466508c68938f24ec62b475f8032007402146c383ee3282193c50724b62e42176c26905da0b62009ce270026289c19386c3079a423c4d243278a0e004c5138ef90fce3dc419387cb0f92423c2f186fd143e00649f8801d003600948da8f271d090c9e513875f0f8e028c3c983271876162a3afc3d5076e17843e28f11143e00649f8801d253a44748338025069a0bf445089c70ebe183c36b4013802617843e583cd002617840518b428027004c3f387330f8e1f242f1801d0032) (ReplayFast.packedGroup 6 0x2b140f980bd008e1c848048b17143e004c438858d026e314c4ab888f044e3c446d8927e844f018c05e80471f2a45f20f9c0bd008e25dc03141b38d4e465a05ec0bd052e107c21584110026011c58b85e30bc217746e28019143e006c90486d70066227401c88c518a617fc649881b12ae1b1436381f71d8222aa05ec063144e178c0238063052e107c11381c3162e06cc1d883270a0e02f41b28248817b004c02380630bc60a5c20f82270daa1c842838e5500ea2ecc74b9375011a14c43bb80bd03e5089e5df822727fa0232193c6d50eb60bbc5d98075011a089c0e18364852f06cc00985e30bc2141c1938297144e018a14bc1b30026178c2f08507052e0c9e7d78dc4852f1f0c0238b1703660ec42f180630daa1c8414b83271caa01d45d9826926ea0ab43078bb904190d960a7903e864f018c0d985070a6a4d6c073848704910a5e283875b05de2ecc0c98075011a039c29a41b38bc617847db80638366018c28392b5052d0bb60288c42852f06cc1938047162e107c215801300c60a5c283858b0b1a36fc09b8093012a13a474f8365002a0dec9b583b7075e0bb43bf895712c21ff41fe806f2212053c3b2808f05b60bcc10e8339067e3b8a1fec42b0bb10ebe7c98aa686cb06cc19393c11f990c9e0d980630a0e4ad4031920085db0e847c78a38855309ec0eb42a38e524842126c569218106ce226806380c606cc2158b848367018c15185e10bc60064023865d0e52008400f85070366459c073935b0dce122c323807309d6093410541f387a607ca151cb8500c506ce0108047162e0564873830f079e0e0c6cc848a80c7178c2f08047162e004c031841108562704031841f011a17740d989e704430f4c1108309067906ce031841f011a3e1c2b48d7f008e1ca42f08b17079e09c411082a280c7178c2f08047162e004c28380631b8a30ec50f801b120e01243af81b30dae197423084eb0916164477e817522cd06ce00d875f00921804358899d11d619ac231856903664472031c5e1008e141c031865d1a923fec32186e518ce15a48b38bbd222616442458023041617842839167177a16442458023008e0aa413f872907a62ee2154cbbd17f507961aa805103c907ce4e381f2854b05bc3f88c4b18c5032e84889fc80c7011c2f08b170026141c2968efd2086459c2b4806f01a2444c0ba85910916008c2068bfb04fe018c52f8aa71cca28e41a1854280c71ca474583d30ef60bec5dc834518a6255c5cc8ee50f3e3732023c063008e007c06585070dde4c3c0adc72d2421018e06585e1008e178c00c80131f6a004c2ee80cb00c6011c2f085e3003210ac5df8b390b6e109c20885070616418c0ad89b713da28745508a5f152629f451c8343071a06f41528a4d1d8a33ba152c3d30e5a271c9a6821f01e21644176869b00ea0b640af82db07d2228c453890f186a458c482911f0a8207dc8278b9082b7011c83185fd0bc2178c00c83d30616004c2ee80cb00c610ac5df8b39055e16dc00f841f082219c4283877f12ae25744b08bd917ba2bd43fe815b068a0d7491c8337042603c400a85910d1e1eac1c593bf0ca20aa41938627054a07f463d8a28864f39dc54842a58efe257c5eb834513ee24147788957111e2f64649862703fa0bf451482a514950aa652e8e170e7a04b20adc0630856032c02385e10bc6006439685dd177e1dfc4b087fd20c617f451383d306162ce42db80ab084e10442838519269a36dc10f8591067e0bb434d868f00ea0b643d5815f05b60e2c096815b15ca28ca0adc77f12be2f5c4828ef112c21ff44ab8bdd17b2324c313829313ee0bf418f8ae502b50a9614986bd0e1231a4406886b102a2014855804f023640bc0c1836482b728dc07186bd1de504b65728a2a808f011c00980630856107c20880cb0a0e417c9e7404780c6107c06585070d2a141c023858d00c6109c20f80cb002604b40a88227064e156c08788fa825b01d45d5815a808f011c00980cb00c61044215841f025a235c28383af0493417c04640478196018c20f85e10bba141c2b4804707fa417c021404780c6109c11380750026032c215841f0a0e03b422d866f05520a9482f8355008e092246bc5e30bc22ce446b8dd91b8a287c01286bb192504b600985dd0196018c20f8507025a2c744f388fba0be2354023893711f6236419e838d076e471a58ec0cb083e178c2f085dd0ad2089c56387a501da1efc1fe936500851d766018a948d2b417c045406380c611321d7c5e30bc2371450f8f11223a3a141a5915680c71a541d785e30bc2004c283852d0ad2018c6e28a1f1e2244743ae82fd1b711bee3328fee80c7032c34a850722ce4d6c24380630c1e1dec060901080c7032c39685dd0d2a141c8b3935b1ce63334243852d0ad2004c1d785e30bc2018c37d80c1017a271e1e992228df7141c296856922ce2ef477e808d00de1bec9b246958bc617847db80ca875f178c2f085dd0196004c2838f7922ce15a4096935b090e0ebc30792fb02fa390a1d7ce73199a018c82f89c70ef61a5434787ab0f4a05f488983af0f864dec00c49c781822362096cfad19b5032e0968013138e10442158b1d15362a8454986010d52032c87b9226963b04b406589c70856104482a40cb938e10ac09680cb0a0e16342c58dbf24f2024c03785d8938f032c226473fa482)) (q (ReplayFast.packedGroup 6 0x161c52c85ff223e169c8d78c69016a01b22c3c6d90326418c46a41f1802e2ce42ee8013010e07c453643318a8a1d4c32a41f1802616dc15785dd14ca2ce4529877f12ae25544b0833117ba30cc3fe8a05133e0d141c682fd18da0c7c7d481ef015a26e40fb81f114d2290433283da866325843fe89551866257457a895714ca28144cf85b7209214fc384876d13e61952182c7d31d95091e4ab8529173229c48ac8a52802f004c05982470bba004c00b8be727750c0e1c9895712aa2e644478c330b5e456435c86b718d20cc4455853f060a0c0c34d4331907e1dc427e8ca104be4a1200bc0130662177400b8087048e1ce42db869509e2314c2c2c9551446181c2d48cea86632f9c12340638e72267c4ea8a6b1bfe294c62982fd12ae22ac41d82fd068a0e34629895717ba0c7c63689610ffa2f644aa898513ae1b0c19888790bb1005e1238013221e4af40098247221e17749dd8c53002616dc1238739221e1a542d48247221e004c2db87390d2a255c5ba8ba912aa30cc7cd84f1211a257c4828ef11f6203c42188bd9055e2a742d584390e9a2a542f08585079e018c1838221002e0cf404682cd0842161c1c4474d992a275c0308ae311a22aec2728b028d2b267c50289d514d637fc53883a1068a314c492895712aa258435c86b717ba30cc3fe85af0fe22044634882910fe1a544a3853f06020bfc34dc4370fc51a563b884fd19420c7418f81f101c617660de8da88b0b005c6a4452992aa30cc7cd93ba891729bc5358a69228229c21d7ca5f25022b4452a401780420f3c0ac830f002e3834294436594de294c5348eff1481091e00980b3048d0be61738882848f004c2ee82471536021c1e7806306be2a8437f8607002629bc2db85dd14fa16ac27882af0ae2247414b80bd05f23e8c51c830705b21dec07f8d4885f303c416c429791ca246414b40bd95422a4c35486ff143a26dc5ec8817168e275c64a800b00c22044465887304c202f2123c5dd002616dc2b8806b048e29b49438a7b1532314c303895518664fd47d88a5d01e20f3c03183cf05b30c1c1d74247802617741b283fd048e09fe53c8a5505fa0d141c691cf0a3a3732123c365002617741fe84f10ae216dc035877f12ae25744aa895f16ea2e646b38af5186624145d48f9b211a3bc42db8c331f620abc1238a5b068a0e3421c82fd208a2d2c6e680d91b65091e2db8c331f6203c427880130c0e1bfc57093f504264f841e9833b067a0884675877705f60c2c46a842125f601bc13f824705b21efc3d487a507161a9c95389712639091e12382f887fb2994194c32914a50d9600985b70bba1dfc4aa8c3312ae0f3c031857100d60d945358a791f620ff42fe8d8c87fb03c42ee8a79002629ac1e78063235e0bec1d7c77b1a92382419e4365802616dc2ee877f12be24147788bd712ba2bd46b38957102e2f745cc8bc9079e018c2b8806b0c360abc1d785d913462764880860715c234c41a285ab27c2084c53f916b0f7e1cbc1b28585193a28bc1fe86950d36138424585fa87fb1dfc4ab8b7507d60ff407f808c8d3710ec45e88c10fe606d42fd8f8511ea334a2c2c77f12ae2f7440b895d1ace181c1a285ab06ca018c3978b7501e216141fec3eb07da0ff22c2c0f10426181c2c2436584260d9435386ad0d5e1eac634838b23363dca2ecc0130bba15c42db806b0c0e0ebc3bf895716ea16ac4aa8c330b6e3ec40788f9b09e242345d4895f120a3bc44ae8af51ace205c1e785e30bc20d1437f8ae1086e084c2ec916b0f7e16162c2869586020bfc1b287e30d5a3c3a2ecc7df0ea9161603183070ef635240ac8529019e0e2c858448b8e924e341ef85a71c590ff6046852302b20c3c55c43af802616dc3bf895f120a3bc44aa8c3312ba2bd44ab8b99079e17742b8899f13aa29949f08ae11a6210e4538837b84260dec2a080f11b350dee3bf895d15ea1bfc62d83451ace255c40b8bdd0ee20dec1cf8fd286f71bfc1a2837b0e8a43bc6f282e709c620221bdc6a70d5a1abc3d58c690716466c65043658e8a19fc16d8cfc80d70abc3bf895500d60924193cbc514b909263bf895f120a3bc44aa8c3312ba2bd44ab8bdd17b23b641248a6b135e279453c8a8f14b631b42d58345071a0bf40dcc1b91b9909263bf895f120a3bc44aa895d15ea359c4ab8bd91db2089c1248a770e9a2962124c77f12ba2bd44ab8bd90d52387c6aa89d722a207dc7c2885904362b82035c77f12be241477889551866257457a895717ba2dd45ec8ed9055e0f3c1248a6d13d226cc9438a7b15322a442d585a70a822d041a289d7189603c40358a3712e2292a124c77f12be241477889551866255c5ec824914d626bc4f28a79151e16ac2788f9b1f62447c21c85a7086e31a45b980f721a21f8a124c77f12be241477889551866257457a8d6712ae2f64113824914ee0a5e7d88ae101e2084c6cd42498efe257457a895717b21aa464489d7192a454420a8249220234c461585ab09c231a445d843a8493387c0fb877f12ae2f643549151192a275c644835f12aa30cc40b84f1211a3e6c7d885ab134231a407b886b11863e2c13087030179089e5328a69068a1aa468d8e1f22561bfc0fb885680d707f4035852124d107ce3d48f650f4902f63418f8d1cd1018e3bc8585161e4aea023cae3077240aa009c50700c6) (ReplayFast.packedGroup 6 0x2ce403182af012202544cf8a0514ca29ac6ff8a6d1c2a0d1462986ff14160b444ab895d12be25845ee8af517ae1ff4327928b08622d7c07881051832075c516835d071646440de8c85044a466c24782f907d1018e00b82a3002e056c00b8063012a42e4908406b9646082403a4063802e091c29c8013002e0a5c051808700d607c40318a5d0efe004c5e2895483e3024404a872d0c1e1b6472d936526ea364c73a92bb0b19018e009853900c60a5c043806b002e028c3bf895717ba07c497a8f4b012a005c1fd8dbf0b161dd43bc92bb1b461f3c16982cf03d907c6009853900c613c4043877f12aa30cc846895716ea2ea44ae8af51ace005c05182af1402296c30386ff15c234c45a0821308620ebc2a080f107a6484404880950026088419e8cc50eee0c2c2c58d17199a47fc4b8856f08b901ae00b815b002614e414b80870efe255419380130a72018c14b80870ae207c427885390efe257457a8ed912aa30cc5a0908d12ae2dd45d48bd9055e0cc403541f180c6004c29c8297010e15c429c877f12ba359c37f8e9915ea13c476c895518662d04846895716ea2ea4157806b0b8a1fcc55d88cb03e2403c52c429780c60abc0488095002e15c459c83cf05b22a8454d80bd23a6282c16883cf1836352459c8a1d13da0abc04a82970b8a1704041881511320a94526834105d228744db835f0f5e16ac1e38c1903ae0d741c5919102220f8424788a310ca013214bc3cf1836352459c8a9b0c0e1bfc50e89ed06be13c415780950f5e247421c82a5149a0ba41a08329010622641e3830703ae0cf41c580f1052e0f82194c34105d206d418381d7067a0e2c07883e9052f238c7d840bd95421bfc50e89ed136e2a4c35480bd0b8a170455d900f12761d0c3a282e71c5502f63038aa10dfe0d7c278891d052e16ac05e42d986520f3c00b91d305a2306c6a486fd00c62ce41af84f1055e02542b8877f12ae25744aa896116ea2bd46198ba9211a0b6462d849114322a642e285c10c0e4a2c2d5880f0c9e211429e82a5028a02ec4da8a4a892313c43bf8955186642344b087fd12ba359c1e78b3906be14e41578091012a1ebc74c84910b8a17040418899060e075c1e3838907164d345e044918efe25746b38e9915ea13c44aa8c33211a255c5ba8ba9055e181c5a083af8b8a2aec2f9938d1f090dee62b8d6b0d5e305216cc06309e21dfc4aa8c3306520f3c2a080f10122025466282d886530f3c59c85390122025476c877f12ba2bd419486fd14160b4460d864f08620c1c60c833d0712043c9a68129024e19bc2554331942a2a6454785c522462aea194c0172421018e00b8063048f1ca457e406380c6005c0ad801314da0ca453741f18dfe1dfc4ab895d102e2bd46988c5b0a763204455825f22d904e6666923a80c70abc00989d5140a018c2e085c501062264537801716720f3c0f8824700262ce41e781f114da0d7c15780950f5e1dfc4b087fd24220b4460d8d49054a29040eb83c702710a9633287fa848f29ac53686ff14de29a43bf8e1f0d52257491a81f71926359c57a885680c7091c0098a6f0a72005c0318a6d24221cb41fe4063802e004c3e9871f00c5091e0098a6f002e0f3c0f88a6d167229ac37f8f770ae210e41e781f114da2754502899f14de1dfc4ae895515ea30cc1bd8ae083e31ca43e987cc802f004c05980170bc2178c6e2801b18760064462889d007217749048013126a16dc4d28f1103270bf46298345071a255c4aa8961169630445ee8c330ffa0c7c7d88f9b01b210e46d980f9077220b48c98f8482730e2c91e4017802602cc00b406d807a36ca00bc0130bba01b49dd80130bba005c59c80870efe004c2db85dd002e2ce4043806d1f6a064c9ce895512be25842948c33120a1ff4020843108723ec407882211de21a54157834502723ea46d94193802616dc2ee80171672021c39c82af0bc6267c50289d514ca29c4529877f03e2255c4af843917322f7448291590b5a1a9c0c98bb3129602ac1c982fd068a37345988293054907c600980171672177453283d30bc616dc3bf895d12aa091c57a8c330d4e14fc5d9876d0326352c198406d802e0c1400b80130bba07c4036860f0c2e185404683d30b6e2ce4043877f12be241477889610ffa2f5c4aa8c3312ba2bd44ab8bdd17b202ac1578587008212444d18a5514f629dc2d582fd068a31b47d483ae8923005c00985dd03e201b430786170c2a023459c80870efe257457a89551866257c5eb877707a6161c2db89051de22e840558fb101e20cdc4e3833d067e084c2d5869b0082297452c8a3f086e169c17484910465161e3bb85fd0bba16dc7cd865504260cf407880ff271d01b60f8806d002e004c2db8b390bba021c3bf895f120a3bc44b087fd12ba2bd44ab8bdd17b20abc2ec80410d36268c2c38a7a8d3710c4020877f12be241477889610ffa255461982af1f6203c411084390d2a0d141c682fd1f5230446d9469589e21dfc4aa8c33015602b40468c4d082225aa2ecc77f12be241477889610ffa2554619895d15ea255c5ee8bd91b823e6c4d189d90b0f16ac1a2838d05fa31b47d48dcd03de03641d78a770db246741ed43af8bfe2082036c017002617740f885b71672021c3bf895f120a3bc44aa8c3312ae2f64940899b13a2297452a83af0a8216ac21b80f10442)))) (q (q (q (ReplayFast.packedGroup 6 0x2554619829712ba2bd437e8c5b12ae2dd45d489610ffa359c5ee82cf0d160b640e387ab07160d1417e85ab18da064c169828b094644e2167c2cf0b1d0c0e91786fd0e3e004c8e48213067a04042b79399199a0ecc22e413980c6005c0098d27003633143af81390b150b763ba86170ddd0b66831808a859f052c7ed8ac70d450a760098047002e018c3bf895f17ae257457a827f024e1bf4051893514d20f548e485ff0426193c2188741245e0cf419a80f102020cfc2b78a2d1dd6286a093c01700c6028c38f80130f9e1d0494e83d5088a0a74093875f02710a762c587750d4a256c78241278c1e0b7206ecb2110e203741e88127059d09fe0238063002e0f348478a171349089e3e7918b0f95049e0ab8af911be022c34b8c1a817b050c1b64047817a018c00b8013008e021c90083cd060e1f2c3ef8727024e21c2023c013017a4eec023877e830b0f54910801918e9011e02384f1030a02f42c24047817a06140098571133e28144ea8a6514e229ac5298dff0b5a16bc1a283930f06249418186b9008e456a0c2c0bd00c6005c90083cd060e1f2c3ef8727134a049e0ab8db502ae0f441c140bd824e004c0318087002e480436e8329099a134c37e8a6f0ae202f42c78151173a0cc205ecaa1079a2a6c53e8a1d136e2a4c05e86a9246a0b840e68a4d0e8a20e4443893d1e9e340451c8ae106aa31c2093c063002e0614113812714f6470457f90a2844f2a648e08aff07aa4a749108019120d049e0c28013002e089c57f812714ba2f145654127830a005c1138aff24021bf426b84cd18a625744af8af517ae0c1c1e680132516084c60c833d01e24b541aa81270252119422f86370cdd089e3038013002e018c11384f1049209fc8e083d520de3c4213fc2a51d29092690083cd048f4704399422794da470457f83d5126906160098227030a09fa0b4c1691b5906160098227002e018c14e84b306f6061452d8a150efe255c5ba8ba912c21ff40aa8345071a064c2d58fa90b4e17d46ac41858ae2004c259877f12ba2bd457082130dfe359c74c895716ea2ea44b087fd02aa13c400b8345239e16ac12383fb04920edc0c282d30d5a0b620c2c955186625746b38bc90e7217140c28fb1075e03c407a931d06720d54515424989e2473c3bf895d15ea2b8410986ff12ae2dd45d48955186612cc2b88249067a03c419343fb8eee0c241858abe849317147d880f116c64e9a123cd670dfe0be452c86a9048e07342e2824886f7004c11383fc853b1ce439987cf07aa4a749108f11126a006497a8906844f1ce40318017002648041e683070dfa1ccc26b84cd044e299453c8c5312ba257c57a8bd72516084c60c833d01e232745178355024e04a41fd90f0844f004c0318739002e480437e877f12ba2bd462d8d671d32255c5ba873309661334269822714d627941a285ab06f60b4c353829d06631eac97e84b0853b1dfc4ab85ab13ca26bc4ae8af517b23b64547911f0b4e0a7461742278026018c1e68739002e480492086fd0efe257457a87330966133426b84d3060e0d7c2b88ae10426306419e833f01e2311c113837b064f1dfc4ae8af50c0e4efc6b382f918b63a644ab8b7512c216ac16986ad185e31a441f8326844f004c3bf895d12ae2f6400b82270662145423d810e86631dec1988592844f2bd46b3822714d21aa40e6447b824e04a41fdc4650c6e117a14dc29b04f50ebe2f988f486f71e0c4b087fd12aa30cc18383cd0b8a06d47d880f103224b6c19e83e3071638c2198c1591a5d0ca639982cf10e10c9e2d5814501750a5e21c829685f30b9c357874485b3349412742d39d322ea43a2874309363492167c3d10f9d0a961ea929d24424b7a0c2c95f120a255461985c51f6206142fd42a38d5e0b943a242978b823e6a123c6a9185635e43a24155808200f48a789d880c7004c0598063002e0f4c3e587cf0e521f7a031c155048e297c00b806314fa14340098a6f0122025490883d30e5a282c759858b052e10145af80f1020a28e417e838d17d63152123c155002e091c550806314fa004c5378a1d13da024404a8b39079e2bb454d87cf0c0e282c168830703ae0cf41c580f1020a476c51c8fe3193a2a4c41a86a917b22f747348e1b0c49055600b815b002e0a8c0aa41f187263f5a0aac0170026018c0f8815527750a5e04a8cdf044202320f8c017048e056c00b829703e22a643bf860712be2f5c4ae8af524221bf4009864f08622d7c078810525a907c604a801703e20a5c286858b1b7e028c3bf895712ba257c1528bdd15ea2f5c52d82cf1e960fea167d2110dfa004c76c864f08622d7c07881050c5d0a9604a801703e20a5c28692110b1636fc66684690dfa028c157801312ae25744af8bdd102e2bd45eb86070ca2193c2188b5f01e204142308053044a4c4447c8de50d0e1abc12f821b10b221441008c6c852f07c4031801304ff09fc53241f1802e0a8c0f883cf002e48120f8c3cf002e2ce403182af01220254009824703e2480418386fd14160b4423d838918320cf460d838b075a0eac19f80f11f2e02340e3878312ae25744af896117b2359c57a8bd70ffa0a5c2868e11020a1cbc2fe89f725aa0d743288e99044a086c42c8c9d224628ca14bc2af012202544d189d914f229ec9a6938b148606ec0da837a83e3004c00b8247079e) (ReplayFast.packedGroup 6 0x434488f8ed71156235417d80b5199e0ce43f193f1067e0d6463481fd05b2036c88e43f384a2006c00e80190092010c33084ab0ace252c0598d10865f03ac90482510036007400c80490086227401c85ff0c161b5c33084ab0ada159c88e83f3129503ae2b0801b003a0064075894b0092349c74185570ef2130450189a5065e0edc46a8d732239130600e801900363a0c28680491a4e17bc2ab42a5806622aa128c4c10fce0a9488e81bd0032006c00e84c101d6482469380670686485412883570a7614a44a088d9067a42b41eb40eb8aba03aa29dc25106ae4854152911d037a130469380670686007400d80190fae1e3450f80eb241214a600388d5060e0cf41db8bf91e52308a260c0b3141e006c00e801906a716544a542a586b21304128c01d0036006463a830704a103ae2828e82810f10ac0248043010e19741c986e308c61dd42b482a50a69021e04387750856012404780431ff614d42b480eb09da118431682a5a2261eaa075c07101d5021e215808700e201cc37682a51b2e1912043c08f011602342158f1f2412009402488c5008622742768d1908c2159c2b4866510e244740b093f106a6283c244878712ba255457a8c33006e46f42e5843701e603d44da8ae1010e1b6432284b11a8d133e27d860d1155126e00e801b00321edc5fc8b8d0b6e124690488d30a1a1d1a240c79518521e5a23dcbd10a6111de23787130cf9117e50680131449115687090f8887b2aac2de8a8a885f3a4c55543fd98ee004c123c3fd048e299220ece791555103e5418a8b0d622a121fec2471bf905561ac8f490c6a04140aa830909aa2f2c63c43fb95563cf43d943b3a1e6322c1c143af8aba34ea1cdca5d180a29620e1c6bd23ad066e0cd81c287271b8c6b1437b8a66141488243658856159c83a85370eea0344321833183de0c92194c1fd0d764382193c3ed08750c0e7f68f1685bb165453842d997ba22ac868832506021f8c1cf8c68859f109c29b42cb83520a2a152c075173a37e214ec7770ef2103a113c41d003a10f4113428b8bd6004c2f8424995422b8454d416180260582123c4f309e229d2113c4e708c107ee0fd8a808373064c31f82cb08aa1d820c9c42f0c7d05562af8aae8273004c52b41038a86297a063c5510aaa17942f380c7008a349c396898c808f011c53640dd8d6e1ae440640a399ba0802043c01d0032006c48340178dfe43ba009c0130166005a031c9bd14a5011e65a8a70802f04e40098a6f27a6011c0438247010e037409c80470a1a018c00b8871021a0f545af8553014638540dc81030c1e112431f410387aa385437e810d16be10c452f801314de143454985ff020610fc51c922f13960cdc109833f071a037c17e8b2f0ca5021e09c80dd14be004c5378047002e021c7c18e15076e11045af8105251d049e4478cf8810f04e40238063002e21c40c9808681bb04e40238063002e0f3490087cb01ba094c09340dda402143406e8f210491049e09c80470a1a018c00b812710e104e6023850d002e05547c18e15027211045af8e4d1ad904e61138017008e05547c18e150272143459d83b70026163409b877f12ae2e644478ef51db509fe267858a84a71c9c3ef413982aa011c28680171676005c02381550272143482d806304a62d4490c8477090239ba129c0470882055209cc155008e04e4123c4851d7904e60098155008e005c57f850d044e3e0c70a83b70b1611a42678b5f01e204143bf895712be258484e881717ae1ff4988862f02721bfc47c92d6844f005c0aa80470a1a3c849004155802e011c286806302aa0f540238e150dfa005c031850d02aa04345af84310efe257457a843f245e309419e410382063f1a0dcc68b0b15064e2868e8882ab00646c1412782ae1632043c2471c29011e009827f010e09fc02386710026005c2b8812702aa1cac3e387df13522cec3ba8e5d0d4e0d143c1895717324eec0c991592739064e5388a21137627c45308a950efe2554619895d15ea255c5ee8bd90372257a0aac01700c60554023417b873631620aac013024e089c3a0929d07aa4b4a093c047024e055430786d91cb9055600b804704fe049c39587cf0026028c0bd815514aa29dc2ff8b1082ab004c0aa801709661c7c0c9877f12ae2dd45d489551866257457a8bdd17b2257c00b871f0ce215c41298a19152206e61c685ff068a0bf42d581b918d9094e259872b0f9e0edc3bf895716ea25843fe8ba917ba0d1417e8fa9260e464c8a28d7683271dfc4ab8b75175213c44aa8c3312ba2bd45ec81551402297452c85a7068a447c2d58c6923f643441808c270fc61c2c62d417b94a61dfc4b087fd076e0d940c98139260e07bc1aa82db00a2094a09cd0671459049e023801704fe049c52a80a30efe255c5ee81391e960f6a09cc12704fe295453b85ff00262c445324127808e005c13f8063024e04e436c87a50f82183c05183db03de1b6431f842920c61084495877f12ae2f747218f9124ea47f40a5817b0ef20b640d68335040a48da0c9cb3514a504e6023827f024e1bf400b80630e3e1dfc4ab895d12aa25845ba8d6718661ff414e8155175204e41db82a507aa3a6478882970b4e0d147d485ab1a4a4c1a09cc047002e1c7c3bf829d02aa257457a827f024e028c3a0844502720c0c52c82dd14221c7c54881810efe)) (q (ReplayFast.packedGroup 6 0x15ac076900701d240d2410c8b90b360182404c5070a5a14c492484270e6117c62b38d368bdb06ec2fd41558cda0552090ccd7024215920aac3570166159c3cb41218b6e10c48f940ed816603b4738411f82fa363a076c0ed27823d1a076c507024215ac2969007249203a40ab81c101da041408f40ed81da141c090856b0a5a401c07485ed151e03942088013153e00e453c85c31db24e444bd890f0c461a9c82191b081db03b4090c567101103b6283856b0a5a401c07280ed02aa27fc04540ed8ad6401c07280ed00720484548860100262a942838f6127224cac4bd8979121e205c82191910f561a9c68d867d149611a45d7858a8243141c090856b0a5a401c07485ec8243141c404855d024217c2404c507193d17c6397808b061f18446c64121803e0c3a076c5670a0e14b4803924902a2055c5de81c101da047e1ac879708b604ca076c5f10a0e14b49248157200e2ef40a881c10bda1c04090811f10120ba491a8d330f2e431c07686a70c75202680385070a5a49245de811f024217c40ab8151038217b420887011a661e5c3368a4725de43c22f8c5070026159c296924902a217b454b859317de29422f6c42d173a46c2187c507002605641878aed222e17b42f88ea704e51cce1e88018818b0c1c1e68c0f0f92136492087331f720b440eb8389075a03140ae432986822b0c1d0832912d91fee65e8a3c8faf0d0c72f47cd8bca37ca3e1c72b0e5a00623dfca6b0b2a2a123c3c11514d51d9e23791648ec3002451f475f85fa21320c2d29d03091d6e369869e8ea716f453344c78fee29e201cc66700710a9654084f9151906e65348a531d8e290201cc4c70fae06e436990ad0f520e2c69687930f220cfc3ad85610ada00e43d793b30ebe3b243d780092502294c6b08a0113a2266c51585c31f46037c07980f5064a22044448b691866251c5da8b7d1a563e6c17f82a5157500e669687d70f2606e43c8856d0ac21d6c19f90ad0da6131c01c80131db21d4a01cca97153e298c30080388ebf18049d0475b8fae2d0a3aac3bd14ad033e067808a8e530064145872916291d4e01c8a531dda00e617e8038820f0bf45314045820e01120dcc7d70f49064e0c981b90c81124e25f826110e622c404185d309251b9632e86e48e9b29243588a468e8f2da46734741969a289c6e180188c7318e465642f383560a2a150c613041506e60dc82a105e51c7e2888d8c8e27266419e470d8a2e1cba37dc7cb0f924904377c4d905151b7630786d11e491b5e187808a8d37135434ac1a900311a2e307863f0c82351c4a886379922134c34f463584ee183c31f85e319220b7a317c7230e4a006216cc34103fa17fc5ec8bdd1a36189c0348321094210543b882d88c5b10fc55745eb8e1246ac3a144138fca104c57145e38eea178634f84d30d45177634f86a509521222288c5110a1e022a2ecc3c92311164e2c991f114e5164e28c80b31e69161e8bd83828b0b0f441e780188adf179c00c40e781ce022a2a8c74115da022a2a1c27727f514f638e83c30f6914ee3048f548a53142c284808b0eea145621586fa8a271454260c5130115023e3808aa0811b2a0c5428e1f150d022e045808f011a006224dc14b0b211246537859f15110fce0098a7486a71664551433b9ba62cfc386432f83ee002c018831d02da40c2152c7e51fca0fb429141e180a23ce40828cfb033e329a0cbc6651815019e1ea801880730ff44a38881071a0c7401c8c730ecd012683d8a4480730784534403397ca29b200ecea10955006e71a8a688033007400c801b00ce00cc1db8d27007248541de8d9b11a900ce021887100664fc41a78039242a1e1c4aa8b69093500e66938013141e010c438801d003600641f9878512ae00e427c920909e6252c0248b368073007400d8019007223bc2ff82a4810f1b643078f7a8073006c00e80190072252c0098d10807300e419d8a1e8073007400d8019010d00ce19783f3032e485400e801b003200cc02188710f0625843fe895717ba464c4478013141e089401c835309f2269446a91fd071a33e4455831f015e398a1a9c01b003a00641a9894b0092349c59b920887e7010c1a2887086a7065c90a8013141e13cc0218871065e089400e801b003200e44d288d5068a00cc1c6878312ae25845ee88ab0ffa47f418f919301b2398a197c32f143e065c90a833b802635c2197c197242a269402183b7032e48544388d27003a006c033801911aa0cec19e835500660e3446c925084a30d140b54197808621c43bf819712aa2da412887b1093509464aa8b690f5e349c03393850f6e0c1c641419784a2065c3d94251803a006c00c85b70b8616f4248419780862b344384127827a06c41dd85cf01ea049c0cb40eb8e1a1734796404384a2006c00e80190092010c07584ab065e004c507801b003a00642b3835281d7007400d80190cc223bc33693f1065e004c075828b1ae225043e887cb076e006c00c801d04a200943d287a90d4e0e2c4e1432f8036006400e8251004a485438380eb241248542e187b312f6243c1f98d01065d0fce075920904a2006c00e80190092010c3b684f109f2252c4698567095619844778d091ef10cbe075920918b6170c00d8019003a094401288c5113a00e469380670f6625ec4bc897d121e236c61a8d670a820cbc1f988ef1f32) (ReplayFast.packedGroup 6 0xbba089ca3f05de049451f834d022229741748a5905de004c52b88ef0e82358452a889709f216e43d4838b025a228c4328885186a08e419281130a810bbe4758567073600e43fa839b007223641cd88eb14c60bbc52a803914c2141c52c8ab7044a266c50089d11ac20e8431983410d8a175444291631a3e0c922eac5c312f616bc2ea91e31a562b52177c39b00720bbc46cc6d514ad1fd651f848186ae120236ac59914c10bbe475855d07360bbc33491ee85df23ac2ae8a59073600e45308a630bfe0bbc52d85830d6245a420886231b76242c5b4843122064a0a177c8eb0aba0bbc2438d7e85df23ac282905f14b228fc2ae839b00722984441810b1652177c64b862f0c661b54353866722d2372422380e70eca0bbc03a439b94c623ac52c85ff14ba4a5c53087f514ae141c07688d914aa0ebc2ae91691afe10446b084870c4e220c4858431165a0e6a46cc8eb0a0e03b482f851914b2266c50089d10ace47c47bc9007147e107c07382e91ac2039481a8f1314560e2c45189528feb298c2de88eb14b21fd451591f111b11fd652c8a5d14c616f438387b312f634044be8d670b360e6c2188f99186a23ac4cd8a0113a2149c51f931d05d24f5c73e8d230d7e1d2452a8c15101a46f462d87f491df296c37f912e91d7294c0598eec91c715ac3cb48df8cc6190244bca5d14c20ca451f91f11ddd147e0fb851f21a104e62e385bb0272298a262c4c5056e2052092c89714ba0ba41128a590bfe0d046b08c871a7e29843e88a5f0cde3c044ab895d17b2359c5d08af50c4e1d2411c81250c9d225e3d78a5d14b217fc50089d10e121c2c46f8a5f1e0225843fe889707160e844ce8c9914c1225e1a782e9247a0fa40c3889691bf29643e8832914c1236652e8707147e0ba44cd89d10f6625ec4be89811a02359c3fe93d7263a1d242cd8ebb0d7e313a46bd3cb2789235635f839d03fe437a469c70f272d23460de8be0918b0d542b181e08a3f1db43b8851e88273684312862303ee104a022c045028e033a45dc15d0ef522c69df8c2e913b3e845c440c580260312063c013018d22660a692388bd717fc2f54883829a4d7239fc1a50e7d11de30384768d270c244e745d982a6381a2cec5111fb9142e18385d8861714247f9415d8a120c2a0a6c30902b9022e0a6808a828f051c045415382a6022a085c10b01150396072808a82b3056404540c18182022a066c0cd01150c2e285808a817f02fc045415d8616022a064c0c9011502ae055808a804300840ae401f803e0572087c01f021d011e5298033008d15b61a6913487ab11042b1855681df28dc5148f231455009636c856d004a2a2c538859d0db21b4441d8aa70efe25545b4895d1ace009436d815f0d4e03bc41d83d50da21b643ef874081df2a8c5458a2113e226ec5558f3d01de174434987448adb0f542ad83d508bb14147fd43d58db229fc41d8aa707aa28ec0128a8b0da22a8c51089f113761b6c0af86a70fbe126c1a88c5f12ba25544b085971ace2da461987fd07f6172c8de80f51a4a34a43a243d58db20094181883b0da21b643ef86a7004a215c553856d16d6183c22e86fd0f920edc1e683d514c20a2c26886a504aa1dfc1c682fd21fd117653f8aa3154e220c3bf834512aa43bc82484dd086215a4215866508b9220e5278989069e43b22b6caa30ada2a9a0adc09501220a2c0ad487180a22ac241dc6d9004a20ec1814857951616e453f484d88a6158441e43fb887a0fea41dc4530a5241d241cc00714ad20b63d98e7b25f11ffe3ed8f268daf167c5434693878234922a3c04b146d114e22980250db20c0a24dc1bd1475114e30784531a2614142ae8309061614b42128aac88a70fe433085670856014c882907481df2aac79e8bf2804b004c36c86d108a6009407786a715b103be2a38aaa804b004c36884530c1e126c55080ef0a0e06fc82d90630049126e24d86d901664af224dc4530a0e004c36c90750d4e126a2b6cd391555151e3bf895516d2497224dcaa71552350452f414f829e022a0dfc507090e10940df445388a61b6c307849a898310245ef449b82a2151c5ac8151060e176400c83cb07121a4c24d90e70981151e57c827724261a942688f5e88a71b6c0a8855115f2163c2428f5e88130c3436b43318f56191c1c58330842b16f49c841798a7216e40bc8f60833b1ddc19c81e7004d05e60098a8681ff151c4bd404b80961e741ac8599150e004c2f880b280972a8c0ce8a7b081230b43e88f3f154630b43e88aa5033a29ec2048a4b068215b410a8a870b7a1ffc17d810506b20fe407f8453066e0ce40bc8a91076e084c02581fd16121eda3ffcaa3185a1f445528215150e16f40ce8a7b0812292c1a0856d020a0d641fc830708a60cdc5488a6d076e17fc0fe851f25c1114e282810506b20c1c557813108a630f210ac56d01663de4416842723210676551819d01663eaa0e0c59514d9067629c856d0a320fe454883591df234ec3e88a4b154a3d840fe93a3060e03fc0e080ed033a13e454341c1860e1f4455289ef0116070413b86a70f462cac1c087ff121503fe00f80ff004d070618389d301161dec13b85e30d3e1cd47af9040833b07f455289e913662a649958b7b27222cf410a897b0602243c6808b2b16ba316c2508011237104c619b81330262067407481c0905b))) (q (q (ReplayFast.packedGroup 6 0xb1247cca6315521e0c4b087fd1f52255c5ee8fa118da2f641c68aa5144a26fc4fa88d503ee169c7c28c690fc62e3c3c189610ffa257457a84070976193c21a8f8a895f1f7425745218eee0bec57944af86be2aa45528a25137e27d48b58a9719b61e943d48a9f0d4e0aac1c591910c02497c24784af068a33543c0912b03fe07dc4ab895517ba205c2908a7312360c04342859b151a459c7bc90f51be11a163008811101a21cc3f483ef11f21a14382826092373efc92345218b56148486189a091ff039429948dd8046185c4ef47ff8d6e256a3fac2a702fa01d23dfd3d70e3a0efc48d43d987b22a2a36bc5bd150d139e10384ad81660c0a1bfc6d714d90cb6330883b0547183c15142f5950a167c5354097812e025464842a3895a1902103c2ef016610a410383f91eea399c2b086610c6e4cac029832d14da29ac52082a31a020bd2196cf6f0cc218dc99585611cce3dd4029837f1a021efc7d382f5860e181c3278431003a155c726846509560cb426e84e723220e044a886410d4e0bd46c4437f92f61ecc2de8a87150a0a8e4bd893d114634d47108cd71d320a8c4ee89a7146217241748f5b11a63cec55d8749093a0dfa103c2ef0cc202cc31b932b1d560fe43ce861b0fea165450689dd148a29d44d38a87150a081c65647f58fae091c5368a6b133e27545208a65145a299c67482e9037a23742cd897f13021fd448287fd0bf63cec127839d1c2518de30783db0db212b64a8863f0c6e1a8a214c00902250bbe47f866105de263430784ad0c8218fc210842908ce254405989de895b23fc17784531319119e30786610ffe1b6460542ef807223fc785896508563c9c2b3866123ea119c3ac82ef095923fe52889ff11fe00e450d8a172599286e5558a97083a18ca50bc0390aa210ba1bdc30706f6119c5de84e90766142c1e5801891ff27fc2b38a9714a207f44c688ff142e245468d8b5d0d4e10440048113139f0c1c3d5852d1a160eb43ba815d04ee2b9c2f189ce942f294454b89ff131a23fc552834103fa21a44459135130a084c0898567142e0e2c8c88325084e034429b4a17860e27bc3d590350dc2084450b877506fa057250bd05f01ce14c24ffc0b31e6d27ce204877a93cf039429849d39b1a0c1c4f7815d04ee277c2f189d28347068c00f49df8d3e1a8c269848893a736644e149cf9d1e1cd24e1c38107960f2400c4207840e25ea4dec053025926364c689bd1386164c52849c3953e0d4c552923507f22a5a4e0c66108562e540959038937b29cc1a98aa5153e164c5288053025a2c124d8c0f501e62af24c6cf350b52004c0768aaa8e9b1f443c8435386a61bfc6c38013150a26344c4874d0fa21e442b38595006526361a98d87002626324d4c35911c5263637f8e7e86a74cac3a68aa500262a1c1a987d10f22004c5438567038123768f18b3f18c11d3699588dd131a1f44616898d0fa22ffc3a68661134b408c547474d931a1bf456983cd0226369c3e88dd50ade0edc07687d705fa1d3454c8a4903fa0ba41c691f88e9b440437f8a8709f21d324c6c98d131219b4525866115224a8c319498d93124cac37f8a9f002639fa4c4caa30dfe2a7246ecd87154915461838c310a0e363482f855102b2142c2c8911700323d4446e43d5860e04147a08027033a09dc7af83d52426134435249718aba02cc7f64953882a189a4a0c7790a5924d65de83b292232444009892b8b322a1a488c113154a0d5c00344c981c6002c48844639e9a00d2096c42b0cc2159c2338463099204b2484c4250c89022603986ed0111241e56791bc91ff2aac54b8aa50652294225dc70b097523ee0668cbe8e9b3b1c52547339462037c533427f8e4e1ccc3e541258f3a277c4a08e65024a302447d41258222262449581250f3a250473285991b9245a48ee840e824b1e744a08e6513be2624495898d037a1f9c20e8ed91892254c49a897123e21d34483827f09ba2e7c2fd89e5142a2a3c48088ff11fa24240fe88851a022e645b487fd11d626c48f1812484ff1e744a08e6513be262449591f10cce159c088805308ca470c2cc840f0a0e09fa4c6c79d128239946a189de93131e744a08e650a3202cc2cf840e8b9f13e42e780f50a8125063ce8941083a004c2cc840e92831dfc4aa8b6915b6254c69a91d90b5e2502160c6550582193a4bbc3c1197125c64ef879d0faa170c20e496b887e107c126456f8bca15ba4adc6b919ae3d4c865856492a71b1435b8a8e84ff135413f494b8bbe176c00c49438aba47ba4a0c93f151e1b1c5b9493f8d721ac443a49378bae354249aca790d6229da495ca6b0d6229a2483c907067e4a8c49a892b149d24d63a68907067e4a8c495c34f17163992483c9070e9a0d3447d4907949e0d3451d48fb946a1ac451948f591ea068400f48f5a73e0684010462b98d2070c0ff862a91df02c481b48eb982e1c6c8c245d38ba6442a179c4d105e523662948ffa834f069c08748978ad62b223fac2e9037a250c4a289050ffa17ec4a98ebb073a24fa276c5c91605044e08988ea895b1984605439b829a1dea089d1f102260fe42b38f2708561984029846708c61324096875918160bbe3ba9074825b10ac25684ed1816191c03982a0824b0d0c5608c2323be0efc56a411391d647c417781130fce23aa089c8eb022628ac77c8a3f024a) (ReplayFast.packedGroup 6 0x14944db815514de05ec435883f0b662aa40bf839922b2223c5ee82fd13f60f0c191851d01b207c445580a706d114960bf8b9902aa456435d902d073238fc44780bd0a4a29cc4fd87058786059472385750396461c43743c3805a2e648ac86bb0732128c8168e3f11be223c17e87f11022066c422885510e622ac100857501720f0a292c0bd005a2e648ac86bb0732128c8168e3f11be223c5ee82fd0b6605ec408883f10d621542ba81f1063e0d24100800b0787072c8ea41f1973216cc8ac888f05fa147406c88ab028606340f840bd97320e640aa9159094640b471f88df111e2f7417e8daf06460d2c015816f0fe220444068845105221cc264851d01b222ac0f880a713ea46a2053c3c3078a029c05e41f1a04249fc0f880a682ff2e641cc80c302aa4564251902d1c7e237c4478bdd05fa15c42cf85a5092229cc4cf89d50fe22044406882910e627ec0bf8daf06460d2c264417f973216948ac84a311be223c17e817f0a4919a685590208aeb0e6417e83691c8e0aec8554525833622aa217c9492265105e2ff8a76876327b44db8abc830b183c991415582aa004c06183990f3a0bf418189db1d4a06141a2894909de400a0c2c1550026276c2cc8a850c1e030c752879d06060d142158af082ff15e475881cb1c8d055600980c311be223c5ee8b9907320bf42cc8a89134e105c2d7915921aa323c25185a915c62044406887b10e6209c1a2831f09921e045e390788187030c0aa8b9922b205fc0c287e712561aec4ed419b8526483c47c40c382fe030c74941859fda05fe00980b3018647c4177415581860554061879d085e05fc5cc83990f3a06148ac8e3f0d4e0c0c73f856b0c1e066c578863f0cc61f5a0cdc4250a4a0e6a0c2c92b0cb61f5450987931da20cfc5ee8b3103de1b741cc82fd063e2d240bf88df17321e742cc8a4513ba28c4542873322b216bc2518fe90aba3fe42678e9082ff030c41e82ef002615d432d892b17320e64061883d05de1e740098303061605348ac84a30d4e0d7c1d888df111e2f7417e8e3f205a39fc307839b1a2605740ad81c7030a0cfc1ac8b49063e0e5457880d1102210b443989df04c609540f1826d026e0d9c03a83b702fe066c19e418582ba183c0a680130cd2178c4ef8185085a0cd40ed86448cd309540f18d6f06cd15d6061883d05de004c5ee8b9907320d7c3cb8da5067e24448ac8b311c7e1a9c0f78fe11cfd07c603e81428187223c17e83bd24fe030c2d481f1016617fc4ad8a6683e3030c5ee89850f5e0d7c3b083bd111e2e6456080c30e0a0bf428381f124fe04dc88b85710aea0594251904711be2f64334828b030217fc60688ab18d202e48d94705911e0ef4061927f23e2186c5ee82fd131a0122334c6691285030e5cc8ac105fa223c1de90470946237c93f816517ba030c5a488111662408442a81cb13f60802061c575067e0d042d4870514821f5c523856b01851c165cc8ac10aea16a41a1833f0e72223c1de927f02ca128c81082fd208e237c1cc879d0cd21c1447184ac8e0b451c4e48a2d1466264c41e893118d2405c364825f214a19dc650884a8aeb2e6444783bd24fe059456084a320420bf482388df17ba0e64382802b015e20444068c6910aa21cc413883f12361c3c56185751b5e0d0c071859f0a3a050c03e80a7115515d60e5857504011c3e5368c550a8d15d60b283bd06be08949d193e11e4642ac44f807d0e1e2da40a185750f71246e5cc8ac10946223c1de927f02ca0bf482388df07322f74810870500562034413881110aa31a405780d10a32372407183431662072c4fd820111f21aec4f48fd514f51c1618f832306820d0c01681cb0a8e2044561870491bf2f745cc839905fa027404f85a9140a246c50e8a1715820ef44d086a707ca286444f8ac327c22da45088a1513fe183c068831f06460d040f788df13f9285e2cc845e934316a4502891b143a027c04e8bdd07321e7417e87af077a0f9444f8b69134227f44ff80d1063e0d0c4fc856b090127fe6e48bf9141126861de807b00f201dc02c809d00aa015c1cc89850682284459881ef0dba22a45b9491b97ba0e6417e8dd1123526362ff895b8af222aa48dc91b0b32283248dc5a9140a15c4283845f0a62246c1a58fcd13f1246e3c1895f120a3bc42ad85c3141123e630e90a887e30fc47e246f7883e2b2429941558026055417744af8b3603cc4584397872e098a152c427248d06ce5b0874a82e718fc63386f682c306cc0b08aab15b22aa20b0c1b315562a940b98aab0d762a5c3078f0b15561aec54b86a71816058421741c989c21c0c61541b3895e298c3ee8aa9259a0d14083838d039229cc3c0895717b22f74636831f054a03447988a9711f2459c9378411036523e6554878112aa255c5ee838d063e3adc54680d11f9e2a043f0c55b0a610a9654f84af0fba4b345548345020e07245398a63071a2a943f08a970f0244ac3008dcd12ae104445580d109de459c299855b05491f86112861b248a2a3454f838d137e27d46c38c53239e255c4ae850109fe2f746b38af505f24a2c8cd87e08e0b215410041c9844a298c1c68aa9154a26fc4fa878312ae25745ee8d6715ea31b418f80d911f22a5c0e48f31153e361c8e782f91ee616220e4ca9703922b847988a9e858b25843fe8bc905c246641dc870504ba)) (q (ReplayFast.packedGroup 6 0x24645ee836485df00fc01d80410e0e0bba1cac2a3139a00fc01d8041007227a4383834105df195c5858cec854703fc2fb89d881ff0a8c4ee80ff037f16644f840ff837e27b415189dd09f200fc01e804101fe0bbc4f286071b0903fe01c89e90546277427c8539007a01043e889f51d5603fc01a42ef8546277427c803f007a010479889e10bfe36120dfc1bf054700f4020801313ea0a8c4f685c317a90a8e059801313ea00fc02085c3054623a461a8af512f62f3c4f28e7b0aa2044a151c01313ea170c01e80410a8907c611a89cc837f277427c8acf211906ce3ba86130c2223fa0a4c59514c9032e1e88383029240d205ec27704de054c0a4847d00e901e619e833706aa266202cca8700722a2202bc055005200ec56a405580b2287402b8a0d016601548f889fc80af015c2cc8a2080af02f45048059143a032c03c845f0072286402b8ef08197032c02c8a1d00aa27f40d98a250fa2389a0d9c059143a00e41518a188197016450e80b3085e283205ec059143a01544fe835700b2287402a8e0513f9027e3ba851103b6190204ec6a921dd026e045807480b30d1402a89fd013e026c04e878300b2257c4b085b700f22f5c3fe8a090cb20f9c1c5838d076e280418383831fe22ef44fc811b023a03c406f8a050a0a14d429880a18892156203cc5b90b86117a02bc9031ace015a02cc09d0142016203bc14d083e250202cc9590bf5015e04f80a11ca1015602a8a1d069e015450e805700b228843c089610ffa146a02bc05700aa287450c870721da3a6202cc225013a01644ae896117421ff406586e3129d016602a900c80af015450e834f0f02015450e834f144a015c50c8059144208944ae896117421ff406586e305de332202cc055143a1dfc4b087fd00aa28741a4851a80af289402a8a1d013e028402b8a2106920f140f880bd03661e045088213140228544ae860f079a0c1c6b387490e960cf437e86a70d3e1a74900827509a21a5202bc79d00aa28741a7807700f2015c02c809f013a0284629895d12c206fc6b387fd03fa1d246cf865907ce1bfc1c686cd078e226c49942a38e0e3a6449c8b691f7501ee2db8f4880ab0e5422f842f054628841ca8a2508ce1bf456983b700720d4c3e8809f00f601e403b805900aa015c2b38f2719b61ea43ca887514020e2c19f82fd08a1119e1518a21072a28943e8845f007228641128e99127a21942338c2d13f20d0c06544679e4e10be2ca8a04872b0a8c5108039143208943d787071d3224e45b483951422139c2b3867b08ce085450643958546288401c8a190e0e3a6449e8865044a186c1a080ca85471e74151856709590a8e1ca8a19078a284433082a303de10bc4a287fd12c60cfc28dc3a10cb110be50c809f01421d2c3a486a71fc20d4a151c39514320f145088661044a027c050842f10ca24f43a587490d4e0d4c3838a2500260a8a217cfd9067e1e5a1e2c09f014207f435d8bbb21c61d2a1e1c01306050e56112834107421964451886501960e5450a83a10682196445188650dba07bc7ec439587420d0432c88a3110a1e7403b807900f6015402c8395127e0d9632d836509590e6e20f852c8367027c05086ab03650e561d0834122861962177c38b0cb106fe0df8780836706cc3c041f1813e026c1a490a0837f2d6c7ec418d9556415c3ae40c3a4ce033a05ec0a7210102e62c982ee814f055400480bd044a029c01688df111e2e641cc82fd0b32456414984a30fe2066c42288ab031a02e400581cb0a3502f60aa80bd01862aa45ee834507290636053888f204249fc0e58579017102f65cc91590946029c149802d017a237c44782fd077a408493f81cb02ca2044498818d115615e44fd80b8831b0a4c30e86770d9102e60538b9922b20a4c1cc84a311be00b44088873101a214c3f88845111e0bf41008c8f04c602e40a1807d031a19a20bdc02d0fe220340cd88450fd222ac27f8142814f0bf40bd88df017a2e641cc915909462f74191802b014e186c0b7842f17ba31b417e888f1732411c0aa80c3227905ee0538bdd05fa0e641918b9902de45646d780c311be223c1af84ef0a3a02c40bd86b90512411c1b6818d0af2050c421882701c60d2c54d8a6f1512183c0df839a82f702c428e816f094600ac3f8882902fd029e5ee82fd07320c8c0b7802b1b5e029c28e80b102f605fe1a180e282f72e641cc91590946055446f888f05fa208c414883f0fe243541449047152e0db41e285790285029e5ee82fd07320c8c5cc816f22b2128c0158daf0186237c45580a70696034c4f68a93171e39b2053c2fd11562e648ac81250ce22f741cc832302de128c01580bd02aa237c447817b13c22a5c8998289208e0db4057860b0c121fb43f78845105221cc053859f01c505ee5cc839902de4564251802b11be223c17e90d521a21fc44088845105221cc26482630b3e07c205ec0c311be223c5ee8b9907320bf48ac8e3f205a128c0bd8519017a15c42d2817f1b5e0c8c01587f1102220a443984c906963a920bfc0bd111e2e641cc81551c7e40b48ac84a311be1694016881110e615d42bc885505fa22ac0bf88f8817b055405e817f844a002205ec17f017a2e648ac86bb073240b471f888f0e0905fe1af879d1732030c0aa873922b21a9c35d817b244e2a4c97f860f032d05ee5cc88df0186) (q (ReplayFast.packedGroup 6 0x2a2c184c5a91b7a299a0efcf750b46291454382f3150a181c37d83b71e4e091c0ef42f38c1e20ec2d18741144e0c2417986ef0f8a06a40d28be90cc21a2a184cc0f175a0c22179c7c905e61a723e5cf2709cd0c2651387c706121f2a14ec29d08111d9e04a809105151be637c83c484b3097412c87668b1f16dc2c78eaa87af22fc1e2430987ae1cac03340ff861203fa495c389059a09ca490c14d0216009a48dc42b220a3fea488cc5d02d1230e46181f087af44fc1eb4855854624c4366412b8856259483a8661220a14dc294812a850f0ebc01c812d050e014a374c5e51c4915ce1e68eaf17f505e60bc8a7a85930b249f742b3884a1022127c795049d03be08983bd20d203ba143c9c1025908ae374904c825704ac029406787a6019a0b8c65d201503de1ca80f70891001600280d58c0e1c1c91887b312f625e468088170c9e12f46f24005959a33a493e82b301aa06541e28b5506ca232c21787071bca0454002896d12de34045e48d67194a1e043a281d10456086a002c7a102e20a1c24a8573046e001423942b38c0e1c1c159897d2116424c15d885527550ace3838d6715ea1d141598ca4811f0d4c04749038a523ff2471c30711c6006247fc9bf0e2226ba47cc50712961632471c3cb04e5237e5548917152d023e0478a9a91af2a9c6478a9289831cbc26085d891630ce419b8213172d22760828f711d45226e3858e6a856b09dc15a487b8d721adc0f8486994fa4e6c2dc8013151121569f1893a909b160436e859b0481208622481f090332a4401c8a9482f70e540f840558bfe3afa01dc03b00aa05ea1d8c0550761066e02a819a902b015489944af80aa12ba342c05500761a12408c03b00aa26c23ffc0550ffd18ae02a862a897700ec02a84ba901f0154410476780aa00ec3b3441380aa00ec20944c580aa00ec262480d80aa00ec46b45d580aa00ec2ea44938076015424941c380aa070a197c055065d202e02a803b1fed0b6601d805505b1094602a803b04a11fce01d805522351b0e01d86c28fe301548074169807605a2169c03b05a5037602a80dc80db015403647ef807632823f6c05511611e3e02a803b0f1d1fa602a8f6a8fcb00ec5bc404d80aa01323f1c05515f51f6602a803b1e251ee601d805517e91e5601d80551a491e4e02a803b18f914be01d80550a5d1d8e02a8f4e8ec300ec625472380aa00ec9ed413b8076015409d416b80aa00ec0b5470f807601548b8470580aa00ec80046f38076015476a46dd80763ac234ac05500764492349c03b209519ee02a803b130d06de02a803b036d0c6e02a831a8cef01544dc466980aa432a331c03b1fc9196601d8f728bbb01547c245a580aa00ec44e459380aa00ec7b64575807601547c5456380763052292c03b00aa40aa008c03b0021146e01d87ec88cf00ec3f2445f8076015475c445180761fa2224c03b0fc510be01d805515750f1601d805510310e5602a803b10290d9601d80550fe50d1e01d8055101d020e01d805501050bbe02a87f085470154408406180aa0182120c055101908de02a8ae283e3015463441e180aa26d20d3c03b1cc5064e02a803b101504665498c6b153503fe19c81a7066901ee3e48389034a1bba020c6a509a2177201fca5f14aa3104529403d91ea155201dc0ff13b2046403d803f008200ec2fe86070bfe27944f0884d007a195c37e81e113ea1c1c4f4865b0dba1d8c3c987910482064a0f0c7c90f8e4a942b7403b807e00ec9df892110d200f44f081f10546046201ec921123e2f5c0f089d5023201ec07f89d9007600f47b485a31392273406f834683c321a408c807b01fe276401f803b1ec62e4c32d8663067e27a467689cc837f375c2b7411993da0d144f680ff13b204644fa807b0f02257457a93bf0c0e1d044f2411981fe276408c81e10a2208d40df89cc846b0d5434941e1823203fc4ec8563037e27341aa81e0837f0d3c03d803f007601043c2895d17422bd411b8235179e300432b82db13d227944f086fd0da23f4208cc9c9069600fc01d803d00822d9462f89e112ba257c57a8bd7046a2f3c08c89e913ca037c30786d11ac6275203dc07b13ea004c4ee80ff13b206fc4f6803f007601041a28b650f0227844ab895d17422bd49df86570bfa181c37e89e505de1dec689851113aa167c4f887d30de627a40ee8ced07b619944e642ef97ba0c1c0a689d102aa0e340128ab30a4108d601f8041278501ee3d781bf0fba010401f89ed068a2d944f080ff046a27545e882ef0cbe01ec4f28bdf0f3610940a6407b837e27b407f89d9007e01045e78af512ba25f462f8cd700f62722177c1bf13da00244e887811b1a25742fe8af5277d08d63d781bf0fba010401f89ed068a2d944f087d90dc603fc4ec803d0f06255c4ae895f17ba2bd45eb8bcf193a27944e4860f046a00244e886571b1a1bf428882770de508d632f83550d26190428881ef1b1a31b44e841bf81fe276401f803b05de27840df89f506ca27a45fe892110d208d42fb89cc86cb06fc17789e1007227c407f89d9007e00ec0208c01124221a411a897109022732177c2ef13ea06fe00987d1037e2772177c2a3072a1ebc4e680ff13b200fc020834105de27a432d800902260d945e789e5109a1e6c36e89510c1e1a7c351872307fe324428684c086cb27341a089f10742) (ReplayFast.packedGroup 6 0x17c2095c4ad0256158422e412b825a159c095412d803a198469b91f5123604ae059830300f7159c095401d803a01ec00983d50956341c1ab91f5025a0c0a255c01d07f201ec1e1856723e2014c48d43d580261f9c181401d80f60f5400e87d51a2a2eb439087c90ece06ac39484e914261da200ec3d500f6004c55184ab0dfa1c2438586531a0e15841ab91f50df629841e683070e2648045018ea1003a09d48c0843f03ae022c6cc8c5109121a82329c07b1bba2a8c255870b0e121bf41ea83c30ace47c402986fb14c20c1c90089ef1d42111400e44ab952a2a8c1ea85ff00f6004c336865310ae29fc6ee83030ace47c448e80530fae10c4255801d24060edc1e68b568ca701ec54a8aa307aa17fc0098d0706ae293c9b782e90606341c8fa833f0ac21414374905f00ce12ac2ce8431087e153c0a6833d042608cc58586528cdb2a542ff807b00260484277877109f213cc53f8a711a0e158437491f1067e47d4255936f08623d6448c875c87ab004c1ea856706050f5603d879706ae01ec6d2868c80f71984333866d0d1a0f5453f8013024213e403d878b0cda293c3308a950f323b1c089479982b6004c1e68c190446185c82f85171c622be44e9817718a11e260ed822287ab0f5433386610cda1a32389c3cd1d350f5603d878b0cce2a8c336866107aa1bf4384870b0df629841e683071d3614444f589208df7293c1a08a9526de0ba41af838d130a2d5c4438bdd07762e84450839504723cec84343d58cda293c1a08661152a4dbc03d878b0f12199c55182e91376359435f83d502262d5c1c6898507760ee44438bdd1ace22843a483e90376158a1eac2e90bfe0f5460c8053042644d4431886110ca2f64596893d0c4e194c707874880f7199c336866100f61d04346c3530f3101ee333866d0f8e29841e68307181e1f2437d807b09b21a3434b827705961c4a3e3ca7f0026048427c866d149e19847638a948f8b2a9c54d8aa10c0e1bfc58c43ff8c220ffc31f47b990da10ba3c8c17711e91e3e18089468e671e541f446d781b2038441041cd8b8616e405c8013024103de3bf895d1926073424f841901ee22ca345c7070dad196e5188a57069631ea318c38b03ee0c72221c4431c0117de29b80d10eea19143d581ef071633022f9c76f05fe0c0431380112371114e21581b31ac50d261a484528bab1dd429843f3854621fa0fdca7f03f616641f94549905e0f12273d2170f01114e0fe8b7e88370e8419290dd01a2189c208853687af0f5c21d43a3802222e21bdc6ff1bca3e64407820e82673a84165828b033e04ca194c3a323be249213fc1210efe2a220efc4bb1ad504861948a8b00b21f443d4827f150e077c52282e900b20ca454587d102422a0c1c5837b0d4e07f41a090e1114624f42a4437b80b20ca46468a8a8653077c5228121150609fc1948a8684ff00e454580590fce3fb209ac7d506be04d413f416982ee142a02cc1df08521df40b480591516048454181df148a0dec207863286f71df40b48059151602e40908a83150e106c53381df148a269c2b385f10cce0d648fa837b08220f6453a85ad07420d040fe8ab722c617521ecc567060e27bc282888320be11042ce810b0bde02441e5868a82d302e40908a8307b2048420d8a6715061df422981691b7a139c2ff81df148a048454181fd0e7202e43838c87246a1ecc3538a8512f6273c4878e1889cf1ce420d8a6703be29140908a830b6e41ac7558d8d0b3a185c54283532469114e0ef8341148905a605c87550226077c52282e902422a0c4d387070f7e356c4be89811ace1ff462b87490d7e05a220dc519060602e43be80590242077c20d8a830a3229144d3845314621ccc174870705b2321c41a88a1123224ec35f8c9d1e763aec9eb874903220e7c2b144538efa016405c81df148a048454183590e0e20e491a83d51509106e7558a750a3202e4181877d00b2077c52281211506269c38385ab0f721f920efc41b048a149c51881df14ce08940908a83134e114c489891517ae222c3b144538efa106c02c80b903be299c2938a3102422a0c11289a70e0e169c2d587e3223e25ec3c781f109c217cc179c7b71a560f041ca41df86ae1df46de8e028243048405c81df0fa20bcc53a8303024202e41fc81df0faa157441e89bc85e70bcc53385390efa36f409542f383be048405c87d10b522a2a090c5f705e62a1c32d89a902410bce17987af03be1ce43ed41218bee077c17987af0fb6196c51881bd09ce29141a68a8b07420024089830708a62a1445483b70242184c318900b0d3325446c046318c22184c3ba86e70c62039c29a412185e6139c3d7800902262a2c2298a850d321a9c560896d12ce34045b48ce7024229d234cc1df05e61ebc6b187da88a7183c22989d28bef0bcc7748a8a89cf0bcc20dca8b23e23ba2179c7af05e60e3e2fb8039050e139a179c7af00720bcc273830987f226f2179c77d00b21c1c53a87af1d56186c112883d07f234345188343037a236c41b8c351b7a299c3998ba3023a169c7c0841a83bf077c2d182f3151600e43e542f38b46077c3e5865b0f221df4184427f82261a6413f87c683bf0bcc60781df02250bce1798a850b4629140ef8113026a2a1c0629315151504d61e687c909b204d41c781a90d1706945f441df8efa077c01c865b1b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4216853515922ef4060838283371ed405ec2bb0335026e13a826f017a006423c84830135066e33f86830c1a125425f8199918611ca0c7c6c5046d060e22084da82cf17fc475880c82ab04841a28a8882870e041c483ad11e9028e18382d105aa142c1c08791067902763c8838080770bf41c6815506be02743aa8a8d07720eec1db812115120d1413f895717ba0c7c636895f120a029c4d3803b05d20b9c0518a450b6e0b843e78a750dfa050c2b182350cb5050e0908a8921de269c251816f03360bbc45588f30a3a16d201dc38d04fe25843fe812115120d141f485f50075028e1ee82e7028500ee13f8957007602741dc83bb02422a245ee8c6d068a0bf41c6831f12c21ff44ae8d67111e05544d383e902ce06f40518a450c7a158c3a48d9f05fa18f41a2838d063e1bfc11c8709104a21b429784c881470fa40b3861b134e08940518293050a1d141b681990975028e2b187490e9608e44208851014500ee04e83b907760484544834505fa0e3413f895717ba0c7c636895f120a25746b3888f02aa269c54190bb03ee07fc0a1816707ba158c3a581c30d7a187443588ab0d52098c058803a8287269c057c16f08a502761c6812115120d1413f89610ffa0f8c17e895717ba0c7c0b381551e460f848c98c6d111e269c1b38cf90396060c05782b11666050c421884510a60bbc1a3820109be1c0c04e4155871a0bf41af812115120d140aa8a8d0eaa2b346ad8e7b16de06341f183e11cb21314411827f12ae2f74447831f0b4a33e40dd81bd16a506361c682fd11462284442888f063e0d9c67c82bd031e02bc0b1818c82ab2a1c1af82ed0b6e0552176ca8702422a241a2878112ae029c2598a8a85c314e42db8a57071a048454483451d56314c5a585c112ae25840248bdd111e1ff454382e1076e0ee429287cf0dfa0bb42fa83e885db295c1dc812115120d1417e838d18a6255c5ee831f01a201245438b4b05d20b9c52282ed02be16ac32d8a6706aa014489b42ed950e048454489a70ac608dc25190ee85c30484544834505fa0e3418f916123260f8483382e105da02bc67c42ed872a208c4d3857501c5012652b8957014e2a2c02485b709660484544834514ae0bf41c6895717ba0c7c4b087fd12aa2da44478a8d0eaa175c1f083e319f2059c3498199815e40620aac12115120d143c0804994ae255c4aa80a716d22a2c73d8a8d14ae1f4c39c81211512269c6eb84b30ade29d40cc87c90e421c9c3778a850596067c30382fd068a0e346298ab512ae257c4b0815514ce2f7445589050ffa10e4636831f09de03440b786bb146215a4176902700911aee0de906710b6413c1dc8760833312cc03383b702422a243e98dd70ade29d452b89a705fa0d141c68c531d3a255c4aa896117b22f743fe8c6d23260f8416d81990d4e1b8c3698a83150a1b0c7348545893e07c2259d1c115fe019a0aac95717ba0484544834505fa0e3418f89610ffa3ea44aa8c33111e29d40aa80ad0a8a1aec3e483b700ce39841b384b304ba01b235dc6fd209105560908a890fa62a2c629815512ad19b61e683070e4e1bbc16581a50cd913ee0908a891506180c313862514ea13ec2b48a3106961e144ab895512c22f7461987fd1f0216dc2e285c30b823aac35d8a85081e1aa49fa8a87221e295a35dc12115120d2c3538769150e1aec54587ab071606f46368e6107d20b84290476982422a24390920118da295a23ac9551866257457a8b41086e11d440e475d82421e04544473d92aa30cc4ae8d67180e12e46f490ee8e53148c533437d861a0df2226c5b7089a3aaa269c6a30d3e44fc2698a0a8a2b184c28a46fb87421f12346c15d0a5a14c421380e700e914860418ee085670acc29046818bfe300416086f888a7158c2fd43d18ad2114a0ccc19915fd0f3e1e883cf00321c9c3698aff09a21a841b887a68cdb3d9c659833c8ccf1f346ed80190ade1a0211cc73d0976061e1f0818707d100a6014802d0471194e396856e89d3020c43f43318a6a034419844ab973a03a429b4235918a08d4288449798ba436448644818ab6495222ec9350a6110f6180814087b3082480543d584ee35ec6cc88dc836306c41e088a8865b114446341a383460e1a15ac71b025506360a18841085d04b6009832c803b0074256412b8ba634ac2174059843a0ad200ec45d14fe04ac2ae801d00b21204096805309362aac33383d5087a125c1ec8a9d031a34845cf43d98aa20f6224bc01d090204b424d8919123e2f6448284aa887b007409685b720e210f222ec567003a2aac2e1812b152a17fc02c8739025a28ec4dd849b0902293c3df834d08ba13a448088fd10ca34045b4869519c2339c5fc91e30f66193454e842f092e21b499e8b6906be0c1c65589ef01560994746867689d304b400e848109362aac2e184ab8bf61374096805300b204ac54a910708224dbc5ae445d8b86242c4898b69120a478c2fd904f07f7207c1ca937680b347c4527801d02562a54555845d0f7e01642ff8f3d025a28ec4dd83fb180639f42558a7f19c2316c40880ea87f72bd44be83fa8957141400e8aab0256159c09691f1149e2a8c17480531e7a10c45bb85b70f6625f46b38c570e924a8c26e89e31105117600e845d0fb6389a22ec01d02562f0c2a8868c87ab00745e1408583560212096c01d06b2) (ReplayFast.packedGroup 6 0x2a2401d8a5701ba2a2c5428239068a1e044ab8bd9134e07646bd80cb03920e741cf8ce50db21b7c3708a830bfe188c3128411062a22ac1f884ef054a13f427b80ab14ea299c30a844315de283c29a82750e620e12152c5ff0c4a07dc31184490a8907260658121151200ec52b82b1150e0d143c0895d1ace226c4b087fd12aa30cc4d381c90ee20bfc1809201017a16dc53a853f0a8219dc0da819107c50726065812115120d143c0895717b2373415281c914ce03643c98a830db2106a0e4c12115120d140e48e43248e38dc54142a582be40d20ecca8d02422a2401d8a5701ba2a2c54282b1150e08e41a2878112ba359c44d89610ffa269c8c8848f03b21bf43e187430e8a060427087950a4245820ecc121151200ec52b8e9b075a4644574838b151a0ac454383450f0225746b3889b12c21ff44af8bd715ea255c5ec81d90bfa1dd43078615150602ac31186250bd610440fa8a67248e14d418c80e5146206f47308117032214820fac5ab0f2507660908a890076295c74d848f07162a1c1a2878112ba359c44d895518662bd44ab8bdd134e2b9c34e825504ea0dd423c847d003202ac0c08aef14ea1f3c3bd85b709de072439e853f14ce19dc21b85ab05fe182c8cd81d903ea1fb211cca8501ba2a2c01d8a57151a0f1c01d8a57079a11d40908a89068a1e044b087fd12ba2bd45428a8b134e326411c86fd0f86060415282fb0ede0bfc18084070ca2193c1098677139629d2152c121151200ec52b8a8b2322123c4ab8bdd150a0d144d3831d079e299c0e482a4879f0a4c4ab8bdd12aa3dfc0f888550bfe07dc1e74239951600ec52b8a8508ea326474d82390f9e11d40908a89068a1e044ab8bdd063a0a4c6e6803b14ae2a2c8c8848f12aa30cc54289a70b6e103453a8fc3015a05bc120885503ee1142206c121151200ec52b83ad23221a9c1a289a70ade09d43508f9f217e10342fe860f14ce02ac4a38a830b5613d40e1851f089108e60908a890076295c8c883450f0225843fe895f120a2554619895d15ea359c4ab89a705f61dbc3b882ff0602101c90085b7090615bc2f290bf04ea114c53383dd1506271c3f88231148a08e42fc8d6a8907269c53a853f046206d433b441b82422a2401d8a5717ee09d41a2841a819700ec0658a5688eb1a9c6728a8a81971f0c18380ca8837106c34e85fd156a1f3c2b78a74883700ec52b8d7b01362fea1e7c659128d0f1e54382b18e421f4c1e787c881bb03747f68a8503920e840908a890076295c1a2827f12ae2e645ee8ac10d4e0f1c0908a891fda2a1413f8957173216bc4d385ad1506435403088cb054621fc12088b703e20d146328a87158225843fe8bdd17b20ac40e485ff0906291483c866b146215a420d81f70c4211d453a896b13cd11d63f784751dce13ee180845089072a0c28c812115120d140fe8b5d083610642ad84fa878f0acc5ef40dd84fe04845448957173216b44d385af15821ae4151887f01ba209c43d88951fda0e849f089610ffa257c482895d15ea2f7428c83450076120c18e83250602038c0de8e611b523b0c1e3807f032a1d82241c95717322b049f08a870d4e0e842418a831fda07bc0b844838906323a292c51d0b8e10ba28ec95712aa2e645b481930f65136e5428607151a171c54287110f6a3e74343856525160afc1fa8473115a0c6a25fc6510cae182421d440f8ad20e6a170c4e31ded0726158815c831714b418141558a2209dc2f140bd83ae480413a856e809304845448049151605543c1895717322b041588a8500922a2c3ba86a7081e1aac6b18a86811b0b0c05e404982422a245e882b1150a01245468747159501260248a8702422a2413f895717b21de43ba82b1150a1464046803b14ae1de413f8049031646ec0ee81db079a12fa0c5ca8712ba359c1588a8503161a9c7ad85151489062e0908a89150e255c5ec87790eea0ac45428519011b2a0c04686a9039232240f7895d15ea255c40b86ff2516084c592818b03d901260908a8904fe2f44887804885630b84158803b079a295a170c2b1076e185c0908a89134e2a34170827709b62a2c0aa8b6d150e09fc4ab895d12aa2e6457a8b690f6a32ac5b786fd0b92379c34f815f0d4e1b443d08a83101a0a4448644db8242185c15882e104ee336c1e587dd0c5e1d6a158c12115120ac4541851d151605543c089571732136c29287cf0e422b0c543452585622a0c28e8a8b151a048454481550f0225545b48d3512ba2bd44ab8b99134e435405385af14ae20342e48caa8a3b1474292906b20bd149613f895516d2149428e8a8d0c2e14bc54386d31a1e1a7a297cbb71519149613b82e08a3b14743e98a8705622a0c2ff81211512185c0e389a700760d146298a5712ba25544b0830d1d3635ec57a87fd1a261bf43e1838b180629d40c0877b080e19dc277878e8a3b336c17042b185620b8226fcca30c810ac626f861700460c3474d82771af62be439687c302ee493c36d82b1085a191410287890679137e30b80230076295c74d8d7b15f205dc00f86db056244fc039842d0f361d448b583b489b70b846bd8af9034a13260bb801e897f050c19e439b82ba0e6c34643d98cca0f6224ac0e506b9120e5cd827e88a709d43078df687bb0c1c4e182ed8f220e22170c03b14ad0af627e88aa85634f344ef420182ba)) (q (ReplayFast.packedGroup 6 0x1eac1c585951c45050e18381430679067628b905e828702cc05180eb00963774029804100720c1c00a814315f20e0c34b835723221dec0648d5d0802089c882913f0f1a303a025c0b3008203ac007804b0c2e336c3e8878b017206741ab80f1076e0cec0a4404b81d602cc02083070ef6145c025838f004d012e05980410a2e012c1ab838f8f16336a025c0b30082145c06483cb009630b4756435781d602cc1838143100e09d4111404b8166003c3e880b90082145c0648039008603ac1db83cb222a3ab44bd804b121e30e4127c595010f29045348a6503fa1f62021c04101d602cc183870d1e6218dc5ef860f0db21e2c4cc83390192102c2008086808303ac05980410086198431b4043818a0e3c020c03901d602cc007804106a616546fd40418ac200e407580b30082093c6c6884f0c2a167408588830882010c04883cb02a62fa2021c0430bde1f44513424f8072055428883f71ebe028c07a873480831b845748211049e1dd4288850f04ee0df46bd8f5f03ae0ccc22085571bc20102127cae9158e0c1c6c6884f0c2a1a44045838681d712b407a80b307be03aa07ac7d119b60312075c4ad01660c1c05c83571c0a1d4c01c8a6d0e0e003c3d989810ffa25fc482897d1ace25ec61a899f06ae299429385cb01d628b407880f5037a0d0c2cd8337209e0edc1274443902e359c1bd43df8b2a003a1b8c1b507820f8a167ced908a603b40628eab00721df41a4939112f2205c4be8d67060e11ac1ef81a32322078c1b883350f1a0d6422182ce834700e41a980ed060e1eac35381a304aa19fc54c8c5723e229220d1c1a3070111ae01185091176100c29688970a69114e01c8ef9060e1e947ae8df508a5031601c87d10189114e2b385370887263c56483df8c3222ea1e3c11314bd0d2605c8aa8856b11c4235882084ff17d42c042658f0600b439c81ff03ee07f44aa8edf12c21ff44aa8b6912ae2f7427986dd09fe140443e84670a3620a41328a63071a36a418f81bd0376038a132c5bd03bf0ad43d94187868a45220b7d04f03e205bc63f416d83fa26741a4831d02da070a0b5c5ed04f207c2090c2e9080e0fa40c381bb0ac6077a01dc23723cd005e3848e4a801f04845448345001e2a2c1328a8500762a0c00b89a70b5e16b43ae895712aa2f245cc8b6902d643548ec83bf03e21c8c1ca871b17b509960078a8b02422a2400b89a700930e841a28783124a16bc2d6895517921ae45b4816b046e47641df85248077003c5458fed009200ec06b8a5681131b443078d62801f048454483450076295c00b827f12ae25744aa8bd917ba2bd45b491d91a6a2b6c217886d011217fc1e38671001e245c5fe86fd150e1b4c1fb83df05fe07dc409908304c90fde30b8b4e87bf005c0908a8904fe255400789a712ae2da48ec8adb011217fc1a28b65057a29d401d8a57060e10c41e38d35085e2dd45ec83df128e0c0423383eb07da042c3138b3706321ca21efc9a707ee198c2338a6713de02aa15ec67706020af2007c3c70ce204845448089002e09fc4aa8b6923b22b6c69a83c5105e30cc4ab8bdd17b21e744d3800f0f6e1ecc69c864d08860f7c37c8a750d2a02da221c5ff068a0bfc01881f71fce420c0b7881b09421fa2007c1211512022400b827f12aa2da48ec8adb1a6a10bc4ab83450b86110c005800f21a2147c2814443802e1ebc75581211512022413f895516d2476456d8d35078a2d5421789610ffa257457a895717ba2f641a289a7079e0f7c8b087b50b26086a1efc21304fe25545b48121002e2b6c69a91d90076295c1db83070df20cf419a8225233d0f3e2ff83452106125c0ff83010f62206c23383ed18050f1e044801704fe25545b491d915b634d4217886d12ba2bd44ab881717b200ec3d78a8519ae275c65290eb09b50226090801704fe25545b491d915b634d41e28b55085e22b44ae8af512ae205c01d8a570f5e2a0c0448eab078e1ed41db8307079e2a1430383df07e2106e652840d843607440078c8087e308941ae933487bf04147de833c879f0c1c36c8bdf0a1e14440aa8e9b0c6a0b7c5c080a30ea21cd21e3c017150602243d78eab0076295c37e87110d162a14371860f0d3e09dc38f408984fe25545b4803b14ae048454480170f6e1ecc66b8d39076e1bf45428a87060e32ac369860f0d3e44a404d83832322129c72d865f01110dd627285ed0b690cb664e85dd01fa0e747f442a5877a1a4c1ef8841046e0a0c81941c9877a2e0c8ad8e7a8313156c81340dd8eda187c62640cb836a06241f1404980920572058c49f0831005e06e8a8b02422a2401d8a57068a2a3406586710c0e005c0588a870f021bfc35486ad12ae2574541881715ea34c45708213039242d427782a48563184448442a5879a0c1c19e905b0ef6050c308939f021608e687982731bda07663b39210839300ec52b89a705f60bfc18083cd067a050c12a8687097a0fd40ccc32d08e502c601d80b114ad005e3388121151200ec52b8345134e005c18081c9150e02c61e687d32382199c33687c8802f0484544803b14ae0d144d3910f150e1e0485a86ff002e07244ab895d09c6138400680b1102e359c6e68de505f20e7c0cc41c98c0e1e0437f801712ae257427184e1102e2bd46f2867f1a622b841fa847303a20cb2065c03b14ae2a341e68a8d0242) (ReplayFast.packedGroup 6 0x3bc90085b701262a9c1e68307002602541ee82cd04ce306419f812d0b0e4e7c47a8071091a029453f8ead17c604a41858a70814b004c007854f014a0b72096c013079a02541ee8267076a03bc0098095240201c424680130ece042c2a780a5060503be1e68307025a03bc0a9917504e5054e00988f500de05dc6f681d6825b024c1e68307002604b40a4c38109920e22096c01501260b4400c872709b23e92089c0150fbd03ce18082b481270f340098093012203cc0d481a107ba480477d88e301ea07ac920874f0ea21902079c3cd060e0cf407792011ece069465940ef802a0c1c1e68337067e0cf41098aa7153a1bf45d340c5820201e201ec7750c2e18540a9803c8173005437e8aa7066e0cf419f901e81371a7c04d869c8167005419b833d04462f4c11e87650fbd018e00a938080a700547a28aa6808f09d41e48bb880770054553873914760d4453f89bb0026003c27c849b10ae1e0c4aa895f12c2166c2cb8c33120a1ff42e785411bd600dc2fd80f3086e00ec272885b119a0e54224860b0432095c17f8812807315a448d40358f020d2200ec161002b005408980350ac234ec00480470b52007401a8039002a1f447ba8052808f011c8f880630166005400e8039253201060098040816700e401a855d107a0c22031c035050e00d41d78207006a00e400a87d100a71d040f94047806a00e400a8a6d0ac234ec83b80470e9a1f44330874106a635a2023ca41068200e400a801d008e04b40314035802a014c0598247017200d41fc8527037100d602980348173014c00a81130166003c07780b90b2a0312077c053016603bc0a485a30fa20c0a0a4c0530166003c0a4801502260e3402980b3001e091c17e8039039a068c536899f145a38ec53481bd0686049c3b988491096222c3fe8aeb15ea240418f8407223e02ba0d1c05301de16a4122801c81df02cc00785950166003c01c81c10fae299451681e1148103166718a6480a747c40298ef9040e004c00787d10b320072029c1a3039a1f5c0298039002a044c17e838d01de004c007820d09f203144cb8a291496291c0de81270bfe1d7c4258cb70b3624144518439209e1cca077c039002a044c05c8e7b1e5203ba106c1a30fae014c01c80150226004c00784f9018a08340f08ec7152108367638a3283c313e400a8113071a07340de8f3b024e2fb42cd88a3114e219461a89050b9600dc82784370a8203cc40581e10ad9068e0298039002a044c5178a4314f60e3479d88a3018a22144c28a76807300e48f881a3040f005421441a38fce00e601c84ac833b004c00741438b2e213209ac67f04b219f2091ce7b014e25e2087c607037a16e41c68f3b024e228c45288a7186a34046b3890518b60be48de904f095d03d60ee829a81db1ee413040c58ace198448d40a390e643aa01ec409176227ca013c26f07020e143bb8409264e2b74202803c802b009c00a8551014647d41ac801501da0c1c01385070ef6159c404806f0dee031430990270cc2056449a891b079223e2062c0150146009c1ac8567101201bc062898f060e141c2ea877a818b028c1ac80270ace0054283880900de1bdc13540a3802a03b401380130be101ee13988f5009701bc0bb82a8802b012c1e680f5002a01ec6bd8af902ee31441ea407b804e012c183801513de03d41e6815d00f6159c22e401580960f340138307014622ec06280150216100c8b4401582ba043c9cf80150806048a087c239071103160258027060e22ec0ae80f5079a0cdc1ac893508ba372429a878d0806303c3e485d90ddd028e0258135079a0c1c051833d044238c45f481770e7e007a051c04b01ea04d41e68027060e021c60c8359126a028c6e4810e814749040d49200810f078c1768e3080f705742b589e68097010400e804b00f6009c18388bb007247c42b3820d073601bc043846b0c31021e1d586e104de0ab416482f680f7010400e8027050e01ea025c027060e021c0258b00810f009c8f880b9001e16f40438041003a02e4007803901d6028c685819d028625e45ec897d1ace205c0138519018a292c5238997223e2924354837b2131067630b837c814725f46b38979102e1eac05186e10c2e08441be4143860e0eb41b988f5067903ae6559390818b021c06286170a86342c1be40c58082007401c80b9060e4e444bc897d1302205c6b387fd01460e2c1d680c507120edc73083411e86151a062c027060e07ac68982ce81473b6401380390f5637d40d140878082007401c800f0172009c183821303ce078c10e877b09de41ac2828087014632ac269897912fa1a9c57488931ace35ec2a18333065604dc2c084690d4a1bf445887f91031028e00e8039017249cc5bd8463098d021e013830703ce1dec025c50500f5010e282830713de213c08540418b32003a013c4ad004e00e41a980eb006a37ec062803901d6081a01ac0b307bd009e0598041007203ac00780430096009c6ee80a315a602e40e08595133e2994043897b0069028e07587d7016600e400783b7079a02e475587b712f620dc4fb824f1f55009e07580b300820674051822300960c1c6ee8053044e050c3bd83cb1bde0064266846508c2100406480270f1a336a051c3c90145089e34480eb0096377402086fd0166067401c800f0446050c1db83cd01723aac3dd89810ffa))) (q (q (ReplayFast.packedGroup 6 0x54009830500f6004c0078305008e1dfc4aa8c331d2246f4028856901e205341aa813080e71dfc4aa8c330b9613e44b087fd12ba2bd45d0895717b22a54527859b0b2e00dc8de85ff069e10dc77380b50cf606dc0c88c5d0fd1011e023807301220c1403887390ce20894009800f008226ec5308a9505fa0e342ff83451b9a1e044ab896117b22f7444788ab0a761ff48418c6d09e614040fb86dd089221bc43e882304c636a40de813e808f02443909201008e15ba048c053060a1c840098091012a025c04e827517ee1a7c35086151b32122204ec0150026003c03883050b322a9c5308a951dfe293a04bc3d301231c842b787cf060a004c0338e250605021e2cc803a80a70054009800f00e20c140298087012201ea049c0f9086e146c41840918b32298454a8a7f09f217fc83740879caa0c14043809100260414049814d0606157c07489748127004c68983028123005402986a7060a024c0208aa714c228ec0488c5e8127014c1828013001e1b5400a8721076e1f3c2b782af0b6e01c418286a71caa057c009800f077601044dd8aa7152a126c51d85ff06a21dfc486859712ba257c4b08af5120a1ff42fd885b03e224bc1ca409192ae25845cc87fd22b24cb2043c7410e420c1472a87750eee185c30a80910d1e1d6404385e5030502460098109028e033c0738302810f1a442fe86a7060a01c439080190082005455383d317723d12029c0530e42021c72a40538026003c2cc83050d4e01cc39092010e26056c0488dc70eb21d5c0388a95192617fc208805308c2014401d4091879a0c1c34d84d5067a0cdc00c8223067e0d5472b912d0075021e90080bd02d215ba039c015060a024a038c07300e21c84368860f0d3a004c64884d1240101c630787210da21a7403880130cba190404b879a80e719743cd40718da20612025c3550cd60144099402180e20f34183801300960244039833d04420b341c0838911f605dc0104073809602541e6801307ba0b44138920100e6042c2888d8d0a96100c0c540738096004c04a83cd07ba0b440a9404b802a0c1c1e680b907060e2c025801300e602940f5877b013a01c40438aa71526399452687a112da243c0fe8118810f00541838013079a012c0398087183202e419f80a503d61dec04e84ef04aa077407883b306ba040408281291da6145c23d8781014225549008c330b6e150205cc30700260f340258073010e306419f80a503d61dec04e825503ba03c4038800f034223d47698175014248042db856f1aba145c0948537082202cc3c08bd112aa30cc75a40b3802a4fa2050c01500e21bf439392a301421bec55340a19db21e044ab88170cfe29244ce8a8e813b02740508bfa813b0f3465d83551aba303c90086fd067e0c1c0098087014a07ac12a81dd00e20e2c04e810d017203bc01d92a3016503be0928924817300545538a9b21b62a4a059c781124a255c54e8ad727c5027600a809c814300541e68cbb06aa35746079201060e004c04380a503d607740d0809d84a63b4a039c27301660272025c071079a0c1c009833d00e6087413980a10e7e23ec025802081430c1c1e68071066e0cf410e80ef047a2f4c05c8f670ade19b4050828a81df44247278d7481730c1c1e680710026003c900859901722a5204fc0150127004c03dcea5154d01ce00a8307079a0cdc19f833d042601c400982231db2078c718814907120e2c0d292010dfa01cc54d8d3d11ad01ce76c8ba480e30f34183807b067a027c71881d7059a088c00a807b060e0f3419e809f1c62075c1668e4f04f601cc037829901de03d412a8337067e01c45e9864700c61bec37e842b012503be18383cd067a088c5e9806b0eea184426080190e4e4804050c4cb0ec9027e18383cd00f60cf404f81e3059a0de4139409f860e0f341c4817718a2027c18383cd071205dc1c5807b066e0cfc03880a1076a0f6400980ef0f06255c5cc837f1c7e0bd2077c0150921028604f807b060e0f341c4833d00261cfc0a493b9002a0c1c1e69014813f0c1c1e6838902ee01ec19e80710dce03bc09681a3044615bc0ed8ca30c8e027c05041a380e201ec07781770dce0c1c1e6833d04420b5416385110d3219743b286471d2e111c2aa412d860e0f3419e812d02c3088c16a81538ece4802096c307079a0e2419e80130c26076c0a481a509bd03be0bb86e7076a0f640098fec814302842a9407b879a0c1c009807b05da0e0203dc07b079a0c1c00980b305a248043b3810b0a9a0c3a066c61108021912059c27304f601bc47a407b879a0c1c00980a504e201ea052d24f0291024e009878312ae0bd440b8013001e167c1bf86ab0f0d01ee00a807100f648046078093021a094c00c409380e20c1c00983cd010e306419f80930f0625546198e9101e2004c8de800e812700540098ea480f700541838013079a021c60c833f01e216dc2b78ea50026003c3c1895518663ad47484071802a0f341838013001e2a9c04980ef240201c40a4827103c615bc19e8a7f01e2241a038c3cd060e01c419e892b060e0f34038833d01de4804049801300f60b341c081770042033405f876703120f0a03dc307079a01c40778dc72402024c00c84cb00f60e040bb80630dce02ca03dc0ef2402024c00c84cb060e0f340388dc71c9e02ca038c3cd060e004c03d801501e2) (ReplayFast.packedGroup 6 0xce418b831301c2091c1b883e107c60a8c0f8870f10e62c9c343846d07ea05ec8cc8bce867316ac1228522865747645b7842e85b70d2404e80a505fe0c041e083bf0aea1c5c2e387b312f2205c2d582a303e221cc224826108da2c4a141c169078e002c04e830f06921ad43598601014a06e419584f709e2024414183b7077e0f04183833900f606f416d834301be20d44bc81171a6a152407e4339820a3fc47a0833d01720cfc10981fd27f24722141c00b065613d427b809d0c020c3c1a48169037226b435a80a51ea625ec4bc88db110a340440b8283017239f48e48c0308a221bc46390eb162612f4640428380160cac2788091046a002c04e86b50d660294141807a86570c3c1a481690016027435a8601109625ec7a98349013a06e459e85c70b92180445589191096249c4d683bf085e21b4185826103a23292185c42f115a18045898c8107ea159216dcb7517ba0a0e06f83431efe341401881f10c42196429141698016027418786b50d6605a41a485c70b9216f417e809d0c0202941de81b91ea625ec4bc884b1f66223c40b84f70506097412f818a85070d9c640839111850696141827b003105a604e8601061e002c17e834906be4d1400483bd12f635cc0a480f3846a01ea005c61b02d2021c187830b0d4e002c12c87ab01e60b6c29a85310656086400781a502ee355c473837711f50b6e1a483c7077a02747a989810ffa25e4447838b04b20ccc197852d06720a6426882db0abe41a403d42db8b6e0d241de809d1ea626043fe87670e6e15a403d81bd198e0f945cf834d05b6137405c866b0ec90ce61c5813702650cce10c9351001d0cbe7c38dbf261a0a62195cf8723fe0a6474b81771b9d03ce3d5838b04b24644079807b02ff15a45e640f3869203cc1db817e864742fc12dc09d19ce02420bfc3070222096485f817f012108ae1398767053105fe04e86010372339c4bc88170456109c23485350d0e2ef470540f3868606f404e88a90691002e04e830f0d6a1acc195832f00160d242de83bf0f7625e440b889312f60274052859b05de0904422859b0c0205fc2bb90d701e6212a0bfc07d0d0e096c36e8143087a212a005c32f0c3605a4195830f069216f404e86b50d66180405286a7066611bc3d9897b12f2221440b86870b361eac17782a3071620a4439826100160bfc0e5831d02fe0c8a199c30f069216f430d8169013a1ad435986a90d4e335c4c087fd066505ee0dd81b502f50cce052859b0f560a8c11b838b10fe10bc1e081b506e20f941a082ea865f0c3c0dc834886570c3c1a4832b061e0d241de861b02d20274353888f065e19e42bd87ab07160daa197c30f06920ef42de80a5013a1acc35a8333102e224c1af86010d0e097c0a18363065d0cce449888f0b7a1c5c38c86750ce6166c11b842f027a16043b8836e865f0d241e383bd0c020bf4197888f06ce33e433a85790f790cbe1a483c7065725e4665430f8c360c2c8298168861b16540ce430b813a025c3548072861329e43548a76860b006c53640ff81fe032419c4303813a1aac04b42cf8b2e0b3a17bc70b0e1212ec1ca88b50162465c35f873b02d50bd621d88bd1182119c24c836484d3067437490bf0ab6019c1cd87cf0dc215bc7548269053e185434f42ed837a01b20dfc7d3037e12ca16ec6072332492a168c63f0c8a19944a842cf8b361e5212bcd311b7624646808817127a19f458f8f990e8a095c10742c985fa4872163c745093a1d22026c5c30099000e17f800283e707cc4ca409b87ee026a002c6ab00090abe0378cd0803f15c400f42ad8ae2145a154c57109190a7e2b88488853715c42f4400f8b22003a14cc58d001d0a1e9b9800e82b30564007414f829e003a0a5c14b001d05460a8800e82af055c00742838bbe003a13ec485001d09ee2ed800e84e3121c007426b88fe003a133c513001d098e286800e84b3141c00742578506203a026c7070fc900a6014804c8007000c1974253a2a2104a063c779018d014e02983c6849f0c1c2b9424d8a121bda124c34511a901ae32f806a848f00ac36b4045829a0112000c0011021091601787f2847b1dfc04a42398a72120202cc30d00b1089e18389c283cb19ac0f241898a0a0622110c345069107ce8f6809c810b3fc404281f28433162c0074211885615a4294852c841b0d1404a420789ae282c39b82d7067907ce0828355067107869958097013a01cc66b829f163d07363088613021507065518d390129005600a83f08373005480e41b7802a12520d4c01511bd068e00a88688323005444e418b802a0ec201fc015007d061600a906c830700541244103802a040a0bac015091505a600a8e6482a700545c34149802a09f20a3c0151e1904ce00a92e882630054962412d802a2262094c01525fd046600a926e821b005442340ef802a0d7205cc0151499029600a89b6814300543ee409d802a2a6a04bc0151541025600a8aa68123005453e4087802a29ba03dc015147101ce00a8a9280e30054337405396ca2962023c015257900ee695806c8027004c1828303008e014c18280710e42004c007867100f6185470e869d080a027c2cc80131d22003c39c89bb00e600ec335824c80f70054023830500e2004c39c808700f61dfc4ab8bd91316004c00786711d22010403940878026003c1828047010e)) (q (ReplayFast.packedGroup 6 0xe44818bbd00a214a400e86650856065c0b984a90b1e07042cc800e80a3409401c8041036d00e63328051007107661e38a5509f242d20dbc19d012a29fc54e8a3b09f20d2c85a82fd036700845304169812a08345ed408b811605a20c8d1910705047e1d980ce8117316c224400b82b20a62003c6a7001601cc003834901160c0c04b8095007603d6215809d021e19941ec85151206065c06d86470f56103c5de8777221a047c4e383cd01ea0e22087c42b0c0e067405c9025012213e40878569036614dc06880e9068206440a681d925f50646011815d0ef60c1c1e3838d0591043e0ce809109f2068c37f8607123a10e408780230562082c15387aa821f01ec04880b90dfe0674052814d0322019c08783c68323416c29a8153829a06dc9e3412d8f56047c29a411983223d22045c0070692067400580731a3a0b5201dc00702c20d22003c08b010e00ec0058073013a1a9c0dc80070232054c07c812d04c6181c3d7916b0142197c07681710b6e069466b82f112f2205c0ed87ab001e464423483ff094a1a1c204876504aa0b5c1c441db82b21eac3088c3f232105c632f80ed053205640b2c3ff0431054e1e3800b0076022c0038119044a027430381b9010e02946ad83bd12f625e44c08fb31096223c3fe84f7025a1e741c6836706d2054c12e828904be1ab423384510e0a21642e3821b0fed054e27b836706d20974144825f0cb2114443c892d10860bac36783e500ba1faa096c5a90129046604e89ad010d001e0458087013a00ec0058073000e0f1c07c89ad04c60c1c6c6872f0c2207340ac829904f606940a9922a81f302440d18f3281db184c6ef409f813e3632070c2bb01d9036e30884250c7d027e0e6833c8117002c045809f00f6025403987af0d4e1e941e880a08183123c07c8f9c813f022c04a87af0d4e0464005803b01160d0c25181bd012a01cc05286a70e72076c04f8283052647dc8ef409f868606f4088809d02be05942cd82590f56027c8c8842d0a6a2ef456490b3131e030445483b7071209cc16692230259027e1e39069077a228444781328117002c039803b013a029435383030d561ae435b879f0b3216bc151887f011609647ff8343037a027418f888711122f7457a8bd7114204746d483e9045a3292045c07307a201ea01dc00b00e605c404580b9013e0d2401d807b037a1dbc04e80a50d4e002417f8301078e128c0d880db0b6e16f483580e1053106c61c583a10f56025206dc34d0e22335c45481b112f625e44c083bf106e221440b87fd23be0fa410080db048207c4228886b072a0984236868684030474117832483b70e741cf828282e300ec03d808b01720d3404f81bd0016021c06f81db094605c20edc293052a304c8ef417182e21ce42d480a50b560a0a0b8c5a9012a1a9c08c408b83b6022c085c5a9010d022e005807303b60c0c147809f0f3a08941a4803b00f606f43b882fb013a1a9c1d082ff06020d0c0b882050412022c1da807511520edc100408b82ba1adc35c86ab00f606f4052815f10f60a8c224887f07d636a4073808b1146033c61a80f1021602440d1854083b7027c01d800b00e61a9c04a81db051e0d248b580a102e201ec1a1865f040a05743d59191085a0cc44408b690645076e0058095013e00ec03d81bd00e60294353808705fa0d0c06f83c703b607bc08c87ab0e720e2c8c88325091e2f7445085ab23be0a0a0edc08703b646c20eec159019d076e2ca81190cbe191c3208423094e1dd43098159001d027e04f800b00e640940b0c0ff0339027e0ce803b001601cc353809f01ff1654043409f813e0bec14783cd00ce1dec580861101fe0584481821f177a09ca07fc3cd049e0cf409683ad2166240a033c15d2376008c0ed820501de03fa01dc00b00e61a9c01d8087061e067403381dd05ab166404a41dd85f60a3c0ecc19d079a07643bd815d2376076c0ee87ab067a0e241d68101003d0766308861324ce0cdc19e835504460b540ec406785f614142af8d231e92041426a856f00ce0bf419e83c7059a00840eb8d8d232210b40d9430f8076021c00580730d4e0f442b4842b060602840d9809522d6065c094428f85fa0f1a01dc76f05f6002c039809d014a1a9c01d830d069216a404a84a30b2a16ac13187ab0f4a02840dc873905060a3c1db83bd1fe20f1c0828d8d20b60cf43088223059a05641c4428f85120e2c1318f5312f2260444788170ffa1a1c62e8469067e003c09b836b078e0dcc7a040f984aa46441c0409380420f1a01dc1110b5202540d180910ee2027405282fd0b560f1c07c88cd02d2025c16d8349094600ec147897b186a14fc25b84e480770c0417e83c705b60d2401d81a3012213b40498c3512f60a3e0dc87b281270c0417f8771014a14fc0498540807702443b8890111fa30d45b48bb5126e00ea0b4c6af0d5a07c207cc2fd078e068c04885ab060202543b8800b013a05a41ce828f0d5e025c07c834905b71f4c259866d1b8d03e616d889f01f20f040da83e481f320ac07c870f1e5a10ca16dcb69176a0bca0b4c095014a1a9c2ca819d02d2128c141c06112661b3a0b4c739023100ee3b88091034600ec2a040e184b22ef429a84250e5e0562005c2830ee205a4005809d061e0d2435a86b30c02029416d82ff06023d4c4bd89791302236c68088170ffa) (q (ReplayFast.packedGroup 6 0x54c4418031044a10c434040b7816e01641a28043170606942db8f1f083e156c29882d50f6e0edc441807720be153c9118152816f01642ad853105323ce45de4059868a010c3c1895712aa2f745b48c3300b22e347dd929f267e0b0c3d88e7b0ba6295401b84f9067501661a2878312ae2f74021895516d2223c02c929f1866257c482817312ba2bd43ce87b70f664cfc37e882d0bfe1b4c10487b30e0e1edc69585191cf60f0452a8ce102d60f140888569105e02dc29882bd038e03920b9c059268905ae73d82f31456233447881bd209e0dd202cc5b727260a641de93048087146402182590a0a057483581c702e60d244df8221152e00745408c5312ae25544af896117ba30cc48287fd006e05ac54f86d30f560fdc1c586fd0c5e01640d48181015a466433b4173808641ac0ae825909de1dd40b98cdb195609dc05089790da6224c16f85e108d23d7c2c0813715f105ce1af804320d603a403980a504b205740e3877909de1dd428c8007013a06140dc8cd7167a25ec4bc8301121e205c68d867f0cfa02e412a8471043a07b422481ef11662bda074c25902ba071c277834517a21e0c4ab895511262da46198bb51a561edc3d989371c823ad4217800d10ce119c05a907e8087010c1a480e9217e464478f87ab08221a9c15840e98086088454b803512c21ff44af890512aa30cc540817309f200dc16685cb086e17fc110803512be24144ab8955003a1ce44df90d1128e0c040748467147a233c0de8597207505ae1a4803709f22f6439c8a97137e180486888ab0602172c21b89d708ce112446788b302d602c427286b3056105ce1a489bf0a321e7419780e9147a06f4183822b076e3a740b98e60808705fc85f855b232205f466d80a10da609d4137822700862fc20bec17f217e46442ad817d00e6001c04e8185035a16f466b897b12f2243c40b83070372346c33f80b904aa08d492d8386835b156c07482d682ff05f403980a50122068c0bf8cdb0672028414d84f90da606b44bd8979130230d486b87fd0bfe03a40d8807b0b9e398472083bf057906b666d80a10da61edc65583b7060e1eac7299191075a103c0d6839a82ff05f40d1809100e60d7c003809d030a096c4bd89791126205c0bf84f921ae212c18081c5077e0f040f5847108de062a0f5c6f30e2e19f20e2c25b12f60274048817f09f2212c18090d713021ff44bc8817121e001c052835f0a3206e433f867d08e21144224886f11662c9c1078629062a0c441f0417f93021ff44bf89050346029428c879d01d201ec1a181bd060e08ac1db8e6122c205ca0becacd02fe07142ad8b8d076e07ac074817c83d742fc8c8855b060e36341c081eb073601bc30c862d049907160bf834505361e0c4aa8b69171a3eec1a58cdb014203a40be86d30f5646441d681ad884e13ac0e281ad0a690d2e3c1895512ae1eb41618c3309f2390415186491e1223fc86882bc801b00341fa86f2867743442ff82bc82ff0ce4074817f0ab60b5e78f82d70a6105fe1a2832f0f0625545b4830719e608aa0b9c39d04c103a62b4817f0a624644074817284570ce419d9191075a109c0bf8535177a263c115433b82e605441c1433999b6028436987ab062e4642197c5b7053205440b99191084e1132130d04f04c10c8e0488073078e0bf41de8054862f09ac007820b8416055c3174313894e46420d6c7ab075a46445de852b2166142c258847900320f2c0d6417d82fa14c423d815d0b9a32aa0becbbd062605f41d5898f07350c4e81a854300de0e6a16bcbbd05ad097612c825c81c3038458f430f877a0c0e9c9934485df4ac455242d584b20b5429842d7801e3e1c14c417382e61bac3d5425f84be007216ac25906660cbc29642cd8b7216f454042c98b7a4d1215cc8f714a90ac66498a96849f093c0eb83cd1c620b3472742ab8dd21bc42c2856f1d290a9e20e90fc80b30d246e6832519e2041c0f7805914a10a8e0ca8d4e852b16f45ed428f8c8a07bc66042898b7e10ba141c6f504e9095e76c80a500e6027400386ff04ad09d603a853102fa1eaa139c5e70ade1ba42ad8ea90ca64d941cd425f971a097a130c5b505de23ca12fc2590f5e0284610825d8f4a1ea4155821905322c1c938422f84fa0862116c007013a0d240dc8cd70c0e4a2c2b288eb0cfa04542e482b907ea0f5a105c1510412379c0ac420984e2185434e420584ea1cb434f420184b2036c076800a824f43542d7880c81eb1bf47cf40e78efe387c649895712ba07fc221405182a2003a002c42b0cca409401c80051206034402881970c861a9c5ce86ed177a07bc3fa815f01ce03d404e809700f6024430386ff014a05cc0ce812717f60f1a093c38d024e0c9409a8923110105ce05087a881eb039c48180510856199432181ef01a214a43c1895717ba378c19040e7868a409401c81b680a3409401c8051068a06da028c0050a2a240c30880e7173a1eac1c586650856191c0f780d11982001428a89030c22039c5ce8529204a1994215809d012e068c198888116d233a407a8348800b409401c85150a520144481801d177a4cac0b985fd0eee18448868201000a02740038095012216646738e29001d001600e932b0f0625545b493910b6e49640bc8299000a3f2c53c4201867e06dc3bf8955066e2da41db914a836f0d0c03d4173a04a) (ReplayFast.packedGroup 6 0x16ec4a680ae80b30bf444788ab0af233e2029c2fd0dba04ec4378397048100f61a280350f02255c5ec898b00a617fc01e4053806a0674000834500ee004c3c0895717b2262c4aa8c3312ba2bd452e80590f02255c2ff88ab09de13e452a805303ee156c27340538bfe1e044ab88ab09f2140429d8bd917ba262c4ae8af50022119c22488c110b205b4029821b010210ec160405389f2014c48b8709087501660098a5d033a146417d82ff060227bc0388a55006e01648de40779db21e044ab8bdd253e01dc01ec38d21760bf40ce851917ba22ac0c38c6d063e140427f81f70dba146c414803d0f0221f41c6895f12c224143fe8fa91b520f8c1dc83c50b7602ba03bced9033a146452d878112ae25745ec88171ace275c05488ab09f229540df80768153296c3c0895717b2275c4b087fd12aa30cc4ae8af51ace205c449819d0a321dc417f830100ee1f4c0df84b30f5229542db838b006e46f42cd82dd056a3c6415e407794b6297409886a906f501c6282819d217e156c3748071053e0e6c37082731d52154c084801880e31ba40ce90bf053e156c28286170ef607a406386a508622b7a01ec1bb11dd009e27f85011c3e44ac0fb8449116602c2011c78312ae2f7494f89610ffa257c4828955186629dc52c8a8f0b72166c27c82fd18da0e349fa84cf063e073c05684491046038c0de885b02dd0006013800102ba14143bc803504ee008c88783cd0e26075c57c87c30e56464457481a1088a109c16f833d066e333410e80ef00e23b72013c0010a0a00d48878519004e00f4048402780020d143c1895518662f4401a819d221e05748de80f10ef2007e0ce83cd067a078c7188389075a1cfc00f4001806a000485f855b0dd201dc8c88585109e0e6c03786e1004d01de85f91910dd2156c887819d05060aa41558409083e10fc14e4001806a00040488077221e146419f834318320c1c1e6877b00f6079c2b4803d1ca60e6a03bc001034600d48878097012201cc052835f033a1ebc28c85ff007a02a445088e512323ad42e580f1060e0f340ad905f067a0cdc109822306aa194403d870b037a173c03b40a98a3200d48878001012200f403985ff0346025c052819d17b22f7418383cd20be27bc72980ab081e01ec054803103ee034464d8626815306f42ff84f90a32447c0548437006e247447488ed186a1c2c57a87fd1202300405f859b209e346c11b91a08153112423380a9120230d46808eb50b9e03c425d8dcb067902a645980b10b36413c315403d80e617fc0ce84f9012e0294003809d04ae1bfc21b803d1292212484a893b12520be41bd403d813a025c37f9235000e17fc05282fb05fe0c042248467079a22cc42c803d123224ec0c18e87043500f65ec88171cd2030420c4001806a443c1af819d0a320d143c18957007a000453b80b7082e02a205fc6a711c102a68878a7b0f06255c5ee8bd90492268c0ce8519060e0f3482f8e53081e28bc2cd8597048220bc45b80a9115614ec05f86dc81d307dc40d40a9837a1e0c4af8bd712ae224c28c877101ca104410785350b020344054811681cb1e0c4b087fd12be24144ab8bd91036188c18a8230817f07dc058881a816f29ec53b8bdd17b209244d1881714f2498c1848e1f093e02dc0fb83010b361a1205bca7b14ee268c5ec8fc114f2498c4558e1f1eae02c428081f7074501de167852107cd01563c18955186614fc21b89610ffa257c482895717b20bdc15181b5183d000602a8035068a00f40ce878312aa30cc8de80f109f214fc4ae8af512ae443c03b85cb086e02dc18383cd0ef60cf482f8e530bfa084c20788ab0ca228cc17f870b000102de76c89a51156194417d82131b5501de01a83450f06255c5ec898b00aa00f40ce8955186646f427c853f0a32434403b830720be27bc05580598b9610dc07b844900b101de01a819d09f20d143c1895721a22f644c58955186646f407885191db222ac17d8301079a1dec19e81e70c320fac22488b30162188c02cc59b038501561a2878312aa30cc01a819d007a255c2cd910f152226cc0ce84f90a7e2f6428c90d10bfe10dc77383010892165c0f881ff0be500f601a910f033a16dc0bc85b9033a146418383cd24021dec02a803d0f85015653b89a314f20c240734043873e070a01ac04300aa0d24110810714c62a5c00e803512ae2f74636805904ca096202cc1070442298c1c6803512ae2f7418f80d10fc2041c1108a63071a00d44ab8bdd063e03441a4818718da25843fe895f120a007439c92cd044a2a041328fa9071a26fc28c879d0a6215a451e81bd20ce31ec1308da90772170427440558086015412c850506460964835815d0ef20d145e880e90f0600244aa8b6918661edc75a83b7043a15f202ac04300b201cc1e383bd00aa01dc2de87b712f6260444287fd130a41a407980b880ef01542ad805900860f1c1de807305aa14c4068833304fa02dc2db87b712f622144c28d53017201ec03b8084816f3c7c20f855b0a620b5485f8299026e4a5405f873102960d8430b826d01e9015602c8043078e0e341de82fd00e6068c04880091cf63cac4bc807b111e04cc09b80550ad20b54007829904fa0a2c165819f10e101661a28b830086016405b85bd068a1edc8ec933f059217443c0895712ba2f7457a905f0ab63c7c298841f01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x6c04e801d011e001c0008087012e029403980d5016214e4005897b12fa243c6808d671cd234c417c83270bba22f2005c001003a006c0588539012e021c04e808f00e6001c06a80a51ab6234c8ec839510024f24005804f046a01ec0de87e30686037c493811d1efa08b2058c073013a181c00380970122068c67387f703c218ec84c897903a20b9c043809109e218e42d588ab016a091200dc77f12be2f5c4aa8b6912ba2bd400d801d265602840008d5b016208548b5882d017e296c2db82631a6210c42ac80f1020a4c42058d16b14b9006e3bf801d265600044ab8bd91316031c4aa8b691ab6006c05880b7151d02c64aa8b6912ba359c17c80b080370074000801a818f4cac4aa8b691ab6255c5ec898b12c21ff44ae8af5102e2f7476c8a6d15322a441778cd70f6a0afc2ca88eb23b210bc185886d03a20f3c87540bf803a4d2c05f8cad057102fe0bc8e7b14b902de5ec8bdd049202c646991d922ba15d200dc01b14d902be5ec8b75115642dc31440ad85fa0e348578c6c801b0f14217889317ba2f648688187079e1a04006803481530c0412290b70c4d005608280148117275c0f8408184862b3495f407187ce0a341f1406f83a6086a021c78112ae2f745ec839502da1be47f380432335019e21d821b10be2302005c00b013a01cc9e480b88017314c1a2801b12ae25744aa8bd917ba359c5b4800b151e292467b8249133a07f484284150ede181412383208017205c380874505ce080c28f800a8037006c535401f8f2a070c3a2401b803629a430083450f0233544ab895d12aa07fc0fb88171ace2da40054017885e0364233400b99d2422c38084b9032a0382002c267001500060008017003e347421580050db23cc4307905105a2065c34f87c30e5a1f043c480670ef20cd419e810101dd019e00f80170002347400286d90c1e10ac168869f0f863cc40cb90510e5a1e243e080670259001604b819d014a001c04e80050c0e1bfc05c8f5b127a24ec4a28c351a02205c3fe867f021e02a403d90251d76024415d85cf1a6239f415e401f8002007c36c8f310c1e358c050401f802e00041a48007013a06e4303801f078e0bf41de83611ab636544bd8009109611a429489030afe0cca00fc017000210ac1a4916b01421b8c1c9865d07a21dd403d902506860244673897b110a0cc200bc0170f5e0d14000801f0856347403786d90c1e41440cb82d103de1a7c3c086fd0f86255c4ae896103022f746b38ba10ffa4a7c6368a5d147e0ba462b8d6b0466138410b8521122101be000902500020d1400b819d003e347403780050856186c3c1895712ba25845ee8d6715ea1ff494f807105fa0e34636831f01a214dc2b481f31eae1bfc5708607216a0be48cd850100b101c652d8a55147e076437f859b1eb60bfc180808a80df2a6452e82fd071a1e04797895701a225240c48070803f005c1a2800122d610ac00f86d90c1e08140379051032e0b443e187c10f12019e1839154803f00042158345003e02043bc85050bee15a40334081803e000400b910f000a000421587ab1ff614d41d68569131e2b240a9401f8002005c887916b033a0d143d182390f06255461980810ef205745e891bd01e2007a054c42b0ad212aa040cffb0ad2093a038c4f914f501be36c83f702ba183c36c87ab07164644216853501a20a3a01ec6a7173a19fc0af90eb10d607c200bc001002e1b8c1a2842b1ac619743ba878312ae2f74198403585fe13ea00bc345000200740508f3122d6005c1de83451706097a00bca5b14ba1c0414a8bdb0b6e0972000c035033a000400b80a500e60f1c17e85ff007a004c0df8007013a024427c8cc31156212c42486eb11ca22444938aeb02be172c03b81350e2a10bc84a89d7093e08da01ec01700e617fc01a8001078e0e3417e819d014a025c01e8341068602e403d8119012213e4455884b1092246449d889115d6166c03b911f00de0ee4160870b093204cc21b8f99027501be2ff84f911562464037403d802e025c01a8001078e01cc0ce803d00e2141482f855b04d2194c50387c280ef04f489340718bfe0e3417e80a5012213e44558849114224645758fa90046166c88f806f8ac601bc35e81c3046e0e5425d8439180501be2ff88ab127624642f582cf0e9500f600b809700e617fc01a8001078e0e340ce80a5000e027446486ff017200f4282811900f606f485f855b183a0a0c173806f049a05346898619038e263c29984111cd2242c48a89231116379463d90c5056900f617e80a5012213e44a4884b1142249c7d4859b0269008e1dc909e802f000401a819d0a321e741a2803d14b20bf41c680230ce2004c54887811b9a255c4ae895512c22f74447853b1ace2bd461987fd18da3ea4038807721b2216c1498285077206f400b836d068e20a409f40778bfa31b4068838d1356067403b8d13029a00447f48a330abe04144ba4011839e069c008846705d224cc25d8745058e1b3203bc1cf135629dc2dc8037015a069c33b83b91e4501c67d4838d05fa26ac83784070a0201c436e8059078a0a4c00b4071839615e41b6405988ce11240908588804700d401e800114b20e3417e89ab068a067428c8ed9151e008c29c81bf152226943c08dcd239e255c4ae895f058a140427f80591ace2bd448283bb05f234c421882f51a46) (ReplayFast.packedGroup 6 0xc1c8c8854307060e1c13383cb04de006403a827d00a1006e2ff878312aa2da44ab8d350a3e3b9c331842e800b006c00080870b2a006c04e83490002021c00283c7077a0bf46b9807b001208d407c4005803602741a480010076021c052802d037200143038091034603e467384f112f625e461b8c35102e14fc33e8437006a231c2d38472805f3644529401b805e006c00080318b2a29ca017c01b0b2a006c00082431abd006e00d8a9f005e296c9998acd26961edc2db8031001100be0168005003600045358a9f135e002c01686e314f2170c1a287831882255c4aa8961087210dc5ee8b6918661ff46958081009a0f1452480350c7a15d200dc607005e00b4005801b00ae00145318345020e4b340188783071a197c0d2895718220bc410f8bdd147a31b41aa824a80af006c0178a8100ae006c0178a81137e002c01686e3068a1e0c4ab895d12aa25845ee8af518661ff414b806d188210dc0268a511d86020421783c5006a18f42ee408199ca032a026c65d0dc603b402682671ece076c14584d1001d01b63c1895518660a5c4ab895d15ea0d7c4df85b70b8a01345288ec30a422ad417f8301057a15d48a7839d238e01b202bc107068a2ad200dc02f005a006c1a2878312ae25744aa8af516d200149a285b70062002451f85830272266c2e487b5076e39f456d8015902e10bc1e288ad16aa198c43b80148063098c005802d0dc6197c0188165029900c6131800b005a1b8c14c865f000a416c3bd8611039a3934227814f050e081c3b28dcf0f550016131905b060e363430881cd02b200140d283c92455006e017802d00160d143c1895516d2015c183878312aa2da466b878312ae2dd400d89610ffa25545b4895d15ea2e8440b85b7009a1c447a98adb076e065406080811486171c2d5842f078a08dc402803081032ad417f82bd0ac9015e1878f52809b1b8c0b8865f01da099a018c39d03f20b8c997402f800229cc016834501021e0c4aa8b6919ae339c2db8a6504c6363482d8611000900b60168001010e1654016834900e60274000803b010e00bc277877109ea13c427b80f9006201ec7e485b719ae25ec48781f48063029406f804d0116171c2e48030809b0d0c0de83bf1ea622a44bd839f121e1e4a018c0df06860d1c0c58831006203f45f5402f805a0d240dc8073030a0274000803b010e00bc29c8263009a01ec7e485b704f6335c59e897b05f6243c0428d1b0171013605280df00ae0134045ccd712f625e441b888505b21d8a02bc8ab128e20d448588811a361d8a026c5c90b8e16dc02683bf1b2a11a410c404d85fe0c041e2818b105e105407e80af096900be0528091034603e45868ce7186e02d44bd8979186a205c2d38f9b022a19f421b81d5033100b63bf802d152e255c5ba8bd9000229cc54f8601137e0d1428f85ab13ae013432c88ab06020914291831924d100b63bf802f005a000466c859514d500be3bf802d12aa2da40178cd7151d00be045853912aa2da401680011db2015c66c8d2b135e16ac73d895d15ea25844ab91d911d60d1c1e2842f068a2114418802f0a3e051407d8575017607fc22884151035022e4aa8b69005a000400587391db2015c66c8d2b12be2414619895714f2367427882970b4e019e8ec88ab07f602d417685fa80af3534535402f92be2f5c4ab8bdd065900b62de8ed9005e17242e385b7068a1e0c4ab895d12aa205c57a8b69005a2a3c26187b515b60edc99f808306ca0c1c42e88cb002b098c5b3928b0862103400a8558805b00041a285c70b92022c3c189610ffa25545b4895d15ea255c76c802d00ae26bc03340578f0625545b48d5b12ba2bd44ab881717b21ed41df808306ca217443988cb00ae245a016c3450f0625843fe88ff0059022e1a28a6b14d2090c040891706be1e044ab895d17e62f6440b8af5077e275c04180a30615015e206830b1d9e43aa026cc95011500be2e485c70b8629e453b8fc10e221dfc5b3895712ba25545ec881715ea2da49458f5315b6356c18d8083061621b4456885d21d63b3c206400b8142002c798804d005e0004043801d00ae0f1c09483bd1ae603ca02bc00b0142336a026c02f00e617fc02b8001010e025c052801d0122068c278891d086e16ac026890f223e169c12080351af9015e01780970e0e0072017c0a100163cc400e8001068a1e044ab8bd9131600bc047805701622f6c3c085c90b8e16ac4b087fd12aa2da44ae8d6715b6169c43a8795271a0e7495b40b1800200741a2802f011e015c3c0895717b2262c4aa8b69016d015e1a282950f02255c5ec898b12c21ff44af8bd712aa2da44ae8af51ace2f7453489831f320924602826308622f6c2db85c70b9215640788105145a06f4642811b0f2a015c1df83e6811f1e044ab8bd9131625843fe895516d2257457a8a6d15222f6c033c5ff16ce2f745ec851f0f6a2b6c18d83cf0b56169c334402f803a1c1c00e80011c7a002c1a2878112ae2f644c589610ffa25545b480a1152200b473d8cdb14b900b638e871b0b921ec424b8574805700bc015802d2395006e5d489a28017028400e80010036025c0438007013a023c00580b10a7202fc4bd897912fa340440b8d67022a379462b80d515c2226c69881d107ea019a05fcd5b22d60f1a058c09d0c0e024467384f122d625e476b83c68017)) (q (ReplayFast.packedGroup 6 0x255c5cc87a1074e25545b488170b5e16b44d580110a3a064c0cd88748037000400d802b02c2051a015c001003600ac5388041106500ae00093d1005a0d14015402d8002006c11e895712aa2da40008aa3137616540ce80b70039006e000801b008d00ae3c1895717ba2e6486a802d17b200ac01d402d8ede00b200dc3450002006c5388a69133e1e0c019895712aa2f240098b9916d229cc86a85ad0b5e08dc8ec8251077e1c8c60b842e803700049e8830d0f06255c5ee8b9900a200043c1895516d226ec5558adb23b2006a028d0d500a22d24016803a80a31e0c4ab876f0ee20142016c6050c0616c4016405380020bf4049405197b22dd45cc851f115643542d980a8809f0ea47e9404580c207c445c8449083203a201fc001041900f60a88e55041500ee3c289570a3e1dfc4ab8b9921aa2f642d9931b03e219647738301048a4f6440d4033800229c41d08174806318fc15086468023171c38b8bda800b13fc280846708be0ad40028142801b098c0d28003845e0a640ab801880030004001800d010d002e11a80b8800700440058d1d00050046001819d0b2a000400183450f06255c5ee8031169225843fe895d15ea359c005861b033a1e7453680330ce2183c01e8dcd063a03440f7905107b600fc5298fa90a7610840a68d450ef6116c22c866520de290471182e90c7a0fa400881af015600ec097403f80160f6c828860f0db2000c18383cd0ef6033401f8d7b06260b7a01fc0c9067a2f4c4cc403d80160e2c7214033800229b45ee8003068a2d24005861b033a1ebc0198a6b1bfe194417c89491eae084c27783fd0a0200f4529838d18da466c02c403d8006002c18383cd013d00c600183450f062554619895d15ea359c4ab8817033a1654018403b820a0ab2018c00305fa1dbc17d800b033a00045368a53079a00ec53586d90c1e2f7c102803114ca0ab48de80f100f20cf419b80ef047608fc1ed403b8006000417e8a53079a267c3b782fb0016067437f82f915c20304109803d18320cf407891bd14ca0734082877b01de144433280ec806314440aa871300321bf463789ca805f0bfc17e876f0b960af41e285210caa2d5491e806e804f128c42a839d1c91002e0008003033a03fc005800d861a000a005c001068a1e0c4af890517ae257457a8d6712ae223c5ee8003033a1ebc4cf8a6900161dc41fe850109fe061c0df8a6d004e29ac017859b001900be4cf819d030216fc0da80770f8605bc52980bd0c621122006c001000606744cf87af07fa06fc536802714d62f743b8818709fe223c0068a5318da07dc2cb8052801b000400181bf14da267c01782370019002e0008e3b068a1e0c4aa80030016004c0df82db27ea294a005c003033a166c0008003068a002c3c1402f891e3e648c886fd017900361e68307100612ec8e4821318320cf40788105145a03bc0de811b044a013a005c95712ba359c4aa8c3312be24145368a69033a2f644cf8bdd0492002c532802f1c7625843fe889321a20034455906f060200c40c0807d00fe16fc0da87c301ca413c05e81f1071611241f183ef0de500c64ab90d10b2e25843fe895d15ea255c44981f1046e20fc22484bb02824724601843507ea1e541ca827f057e0f9a005cbdd17b229a41248e3b133e06742dc80370b36015421b8f99048200d4005402f94da29a44cf8a6b060a039a016c24701ba0c82006ce3b20de294a005ce3b115500162dd82888007000401680ff005a00040188001068a1e0c4aa8b69005a002c00286d30006183c2de8b8d0f660edc37e800d00761654017403b860e026c0c8400d8c1e1b92001c3450f0625545b4859514d2267c2de895f120a255c4498bdd0b36165c00687710af215dc0c38143046e000c468812a801b165c2cd878312aa2da4665859514d2267c2e985bd1a562e344b087fd12ba2bd44ab8bdd1c7617440ef8ee7104a08dc1808069073a00341719378805b0014005803b005a0114004803f078d01160288057005a183c369865f01da0f6c31f82670dca351c210806b04fa053c3d582990fea0114145403f8002002c002803b005a0d1402880570f0625843fe895518662da44ab8bdd0da6298c529939314aa0204695803e80af098c5ef4051805a183c369814d041209c439286a31a8e02641ed8751168900fe52985ab1336295401f85a7052e10dc32e842f078a00d41ed823703de44c201dc0050016000401d8349010e01cc01683c7077a0bf46b9807b00a2015c1a080b90f6e17fc4bd82350291015e01683c7071a0bf41a483bd0ce21edc2ff897b12f22604442884b111e1ff42d59193063a13dc1ad405180760d240058005005a0f1c1de8001010e35cc03d85b7034601361318fc88077002c002802d0ce21ce4000879d007626fc5398a9714c61dfc4ab8bd917ba0d1408381871efe0e3418f80d90f26169c3f4403b80160014016800100760ef499f83bf0782266c5298345003717fc3c1895516d2257457a895717b223ac00d83c50aea00d40ff89528077002c002802d0ce200ec1a2877f12ae25545ee888f16d2013429e832b10da02b2026c77f12c21ff44aa8b6914b2266c24b8b6f23b22b6c2ba403b80160014016800114a619c43bf895712aa3f7c5ee888f16d2171c2e48adb010621cc056402d8da6082c016826b062e0b7c133402d8a16) (ReplayFast.packedGroup 6 0x362ca850b001900de3c189610ffa25545b4895717ba2e64021899f158216bc69a83a100922b6c8ec85ad072a20544118329052606f4658402b844a1e0c4ab800f0b2a16a4015400f8086029c52940098022003c02a8349010600241e380930122022401b409381460152041c34900aa00c41e390250122006600c8037813a001c8678ce68063015405389790125003e008800f006200dc52883a11e02255c2cc8b9904b22b04353842b0cba402c29a81ef01a23302018c00f0022020c3c1895712aa2e645b480890142476439c842b0cba34d456d8395125a00c467389a3009100c630d8ac10b5a1a9c36482810061020e0078009010600443c0895516d2022405180591c42027a051c599013f0c1c2828d8d0e5e18440e6815303b9020e008861b0e72007c1d0899b147e3c044ab895d12aa16bc2cc85ad17ba25a457a8b6904b22b6c3ff8a5b102a183c6f1863c801f02643c1895717ba2e64008865f013e00dc05383a11582298c2cc86a70402096407680db0566056400784d105160b2c0d58083019d00661838018813f02643c1895516d2255c008865f08561e6c04f80a180d6335c02c409f8cbe10ac3cd80a706060c1c108842b089a1edc1db809b811e240a028c0590c0e014204cc2390021006632f86d117be03b40ae4011800a0154020800500c2001402a83a1069201cc0528011034602442ff809912f625e44c08d0117321ff4670801906e210bc1df871d2332340a04cc7391a6a34ac04c82f30c662b0422a887912e607fc17587fd07d216b40bd409380aa029c1de8e7b1142419c0864011800a01541d0834900e6006c28c801106be026c003809d0372024c560845508ae2c6c86d896d12ce07dc6808b6919fe124c66b409b80aa166402b40998d8a1b1c69a82f30b5e07c200cd0d50b5a16bc11b401180aa0f1c00886b1003100060008168812b00040e0402180020082049c0010165018e0008062811f000449a408d80022622045c0010935020e00083b281030004963407f80023c2a03ec001239901e6000936680e300046cc406f80023cf2036c00124b901ae000925880d300045e140658002415a030c001028d017e000937080bb0004032405b800226ea02cc001153901560008094808f00040894045800228ea021c00114e100ee0008aa2806f00045554035800229fa019c001149d007e0008a60803317fc17e80a707322dc448c897908aa23ac6528cff1c8a07dc37c4011800217fc04a80a5078e0bf40538399123225e44758cff1c8a0f14041842f104e21cc00c80110f42040c22a896d12ce42ac425888d1c8e058c78140118b5e004200cc001012a0f1c1cc80a50b5e00443d0810308aa25b406981ff121e094a008c6c7031d00160008005152a0104002801115222a5c78a800116da2a543c0895516d21ecc0ca8957173240b44ae8af51ace26ac69a91d10b5e0b8443a8241057e22fc25f40118002001454a8011002604948d640118002001454a85990002001454a83a1152e1ce44d5801b04b2004453b877f009224942d791d112ae258400c85ad03921a9c40a82930dfa2f743fe8a5923be0c941fb8209007a10244a680d10185004654b80110392015c52c401980022a5c54a895516d234d44ab8b990b5e205c4d584c3151e04943d987b50b5a404c2e4808d10e900460008a95152e130c547812517b617240084005800200640ce801b0a3217fc002878112ae25744aa8bd91ace30cc4c5801f1546447c01981130e8207ec2cd803709f216e421b88ab00aa0c047cc8044806700043c0895717b22a8c88f898b12ba359c40b92a322de0dec54e401f80820062002c0010032004c39c85ff033a1e044ab895d12c22f645ee8af50ffa262c2cc8a9d005a275c3b88005073e06ec16e831d07d207f40fb803305d50016000819d0f0217fc009802d12ae2f6454e89d712c21ff44ae8af5102e224c5ee81b3071a31b416e81f7000a1b7423b86b30481006600080190f02255c5ec898b12c21ff44aa8b6912ba2bd46b3801d003617fc4758cff23b20e541e28b55006a3cf45518bdb1f32194400f85b724b2010c1cf8f4900de3cec3fd40359732049a00cc00100361e044ab8bd91732262c01a8aab014e0a9c5318599007a0964007829904e209f4204803b034a006416581ab15f2047a01dc00112ae2aac053850b14c500d639c803b008e1e044aa8b6912ba2bd467f85ff11d647641ca8879085e22bc1e289610ffa255c5ee8bd900b601741cf81bb1b5207f468d8b5d063a1b2c01a83ed0ac9011e3c0895516d2257457a8cff0bfe23ac8ec842f104a25843fe895717ba2f6428c8047073a07fc841806904520c0481b91de808f1e044aa8b6912ba2bd467f85ff11d64764217895717b209e411b403b8e7200ec3c0895717ba011c0fe8e3880771e044ab8b990bfe2f6401d895516d2257457a8bc902ce0f041284057801a00f42854051800223ac1e28b5506ca232c54e90571c42106a023c78112aa2da44ae8af519fe255c9e585ff17b22e6401d89610ffa011c72c83c122be0fcc03840478bfe23ac67f816701060e9443f844a80771b1c3d082910c4900ce36e887c805b00044aa93f5036500ae00089bb14c24cf417e838d159a356c73d8b6f031a4c1c4bb83e3056e131443c82eb00b6017c8c99005054900460008a950f02))) (q (q (ReplayFast.packedGroup 5 0x1400a80031952170c995882d01d6183c560830702ba1a6404786a70c824a4429a40158006003400e80070002004c1a2800500061e0c4aa8b69222a0edc2e1882d060e026a006c001068a000c00e80190f0625744aa895f12c2359c5b48bd70ffa27dc00a800d011600ec037804323b2234c6b58c570b56477c2b1400d844a0d143c1895712aa2da4006830701de0d143c1895f17ae27dc4aa8b6912ba2bd44ab8b99007a2b04816870716da34e436083b7066a084c32886570ede013c4698668802b0d14001878312be2f5c4aa8b69003a0054045803b008601148ec88d31a6a1dac1ca9206802b0d143c1895f17ae27dc01e8b6d1a7206543c18957173225545b4801480330d1404c401591a60052000c003003a00040038019007d001e0018007003900661a2801b000900060148111068a000c00e80990072016c01d806f008600cc3c18b6d000225742d383bf0782171c5d0842f072a16ac00c4039868a00e414a8bdb0b6e013201cc0031e3900a61a28005000600740148039000e00fe1a280030f0625545b480131e3a32a201ec00324d9004e0018a7b068a1e0c4ab8b99205a25545b489a30b5e234c8ec801280530d14001801d0f02255c4aa8b69005200341838ff1076e1ed478e806e801b000c006806c8053000c7a48d230b6e135441683070109006e2cc82592051006601482e5046d005681685af0027457421785ad046d00462508854801f156c46c400b81ae0082004c2af00e9001e03580948007000c0ce80070b3200fa001c007001206dc0058009034602441a48055000e000c1a080b9024600ac00c83c68007002c00480730036068c048834900aa001c2b48341074202e40f2804b02460f1c001809d1322339a001c59904b2000a005c007001206dc00480070682002a004c345000f003c02a83a10012004c003809d00a606743038011012213e487d4011801200440ce800f0026014c00380550742167c4e28015010d003e0048013033a003c3c18599006f067401a805909f2181c016400f8012004c008800f033a1e0c02c8607005a13cc021895717ba1dc4010801f071a0c7c00ac0d10311003e0208008801b16a40074009801200ac004807f0e72004430d8009001a00dc3c1895712ba25544af8af516d230cc48285a900b601a40198d350b2a2b6c8ec804900ae016403286071ea6335c73e83b70b6e0052006c009001a00ae0858054801b002403f87390022002401582250c361e0c4ab895d12aa205c57a8b69006e16a456d91d900a21ce43c1895712aa2da4619895f120a2b6c0248595007a0032024cd35006a01ac040805d1f361ecc2d3864900cd) (ReplayFast.packedGroup 3 0xbf48378077004614ec18f860b002d003600080090006314c0ce8007008613cc00580470e81002e4ae8af50002000c046807d00f2192c016400780020d14002819d000e0064004801f006a314c1c682fd09f2255c01b88ab17ba183c01290dd03de3c6a004c0410001001e1838021079a06744f7800b02ba1c4c6bd8af90e5601c40bb829f00110006001801d000201840158055000e0d0c00d807a800f00c41e38007001e024a003c003012e1c1c02a83a10122068c654897912fe260400d8b99120a1ff403d926b15810006001801d001a001c01f8003003a003400383450f0625545b48013222a0edc00089571732)) (q (ReplayFast.packedGroup 2 0xc1c0318d7b0dfa1f0c062818100be0044169400f8006002401d800118a6255c5ba819d000e010c00685a1006a255461985cb09e6002c1a280050ce225843fe895d15ea359c5ee805b0c361ebc007801f079a018c37e87c303020b4c013876f080e00ba007c00118a625843fe8957111e2f740ce84f3068a) (q (ReplayFast.packedGroup 1 0x6740018345000a186c003800900b600ec0218c5309e6255c4ae895516ea359c619800b0ce2183c012800d006a172c2d0800f07160e341ce801f079a) (ReplayFast.packedGroup 0 0x2002402a40018002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305314 : (runProg 6 (evenMask 217) (s2305314,get4 s2305314 0) p2305314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h115 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305314 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3987,Z868,Z868⟩,(R u65 Z1675 65),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z297 7),Z3563,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,Z1889,Z2723⟩,⟨⟨(R u91 Z506 91),Z3760,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 (R u26 Z1226 26) 57),(R u57 Z2083 57),Z2808⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,(R Z1476 u125 125),(R Z2302 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3410,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z935 91),Z4011,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u100 Z1722 100),Z2560⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3615,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4162,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨Z556,Z3792,Z556,Z556⟩,(R (R u26 Z1293 26) u58 58),(R u46 Z2135 46),Z2834⟩,⟨⟨(R u71 Z723 71),Z3918,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u26 Z1494 26) 32),(R u46 Z2336 46),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z988,Z4037,Z988,Z988⟩,(R u100 Z1777 100),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z402 65),Z3651,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),(R u7 Z1976 7),Z2767⟩,⟨⟨(R Z601 u5 5),Z3830,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1386 26) 32),(R (R Z2193 u44 44) u59 59),Z2875⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3938,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1544 32),(R u48 Z2387 48),Z3246⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4088,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1848 100),(R u100 Z2687 100)⟩,⟨⟨(R u26 Z440 26),Z3715,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u32 Z1172 32),(R u48 Z2019 48),Z2788⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1433,(R u100 Z2257 100),Z2906⟩,⟨⟨(R u65 Z828 65),Z3965,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R u32 Z1609 32) u64 64),Z2422,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z3995,Z884,Z884⟩,(R u65 Z1682 65),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z303 71),Z3569,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4137,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1900 u69 69),Z2727⟩,⟨⟨Z513,Z3764,Z513,Z513⟩,(R u121 (R u91 Z1257 91) 121),(R u121 Z2098 121),(R u51 Z2812 51)⟩,⟨⟨(R u7 Z695 7),Z3898,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),Z2320,Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z954,Z4015,Z954,Z954⟩,(R u100 Z1731 100),(R Z2566 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3619,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4166,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1941 70),Z2754⟩,⟨⟨Z563,Z3806,Z563,Z563⟩,(R u91 Z1351 91),Z2152,Z2841⟩,⟨⟨(R u71 Z730 71),Z3922,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1500 26),(R u48 (R u46 Z2341 46) 48),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3477,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4043,Z998,Z998⟩,(R u100 Z1827 100),(R u51 Z2606 51)⟩,⟨⟨(R u65 Z409 65),Z3668,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1144 71),(R u71 Z1991 71),Z2776⟩,⟨⟨Z609,Z3835,Z609,Z609⟩,(R u26 Z1390 26),Z2201,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1571 91),(R u48 Z2392 48),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3515,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4116,Z1034,Z1034⟩,Z1852,Z2691⟩,⟨⟨Z460,Z3721,Z460,Z460⟩,(R u32 Z1181 32),(R u100 Z2043 100),Z2793⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),(R u100 Z2264 100),Z2910⟩,⟨⟨(R u65 Z835 65),Z3971,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 Z1613 32) u64 64),(R Z2429 u112 112),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z897 u90 90),Z4001,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1693,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z311 71),Z3593,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4149,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1909 6),Z2733⟩,⟨⟨Z527,Z3780,Z527,Z527⟩,(R u26 Z1271 26),(R u121 Z2106 121),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1484 32),(R (R Z2327 u110 110) u125 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3427,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,Z4023,Z972,Z972⟩,Z1746,Z2573⟩,⟨⟨(R u1 Z377 1),Z3629,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1113 7),(R Z1952 u110 110),Z2758⟩,⟨⟨Z577,Z3816,Z577,Z577⟩,(R u91 Z1362 91),(R (R Z2166 u110 110) u122 122),(R Z2854 u115 115)⟩,⟨⟨(R u32 Z745 32),Z3930,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1529 u90 90) u96 96),(R u46 Z2346 46),Z3231⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3489,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1002,Z4047,Z1002,Z1002⟩,(R u100 Z1833 100),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z421,Z3696,Z421,Z421⟩,(R u71 Z1152 71),(R u71 Z1999 71),Z2780⟩,⟨⟨Z616,Z3841,Z616,Z616⟩,(R u32 Z1394 32),(R Z2217 u123 123),Z2890⟩,⟨⟨(R u1 Z804 1),Z3951,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,Z2396,Z3291⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3522,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4121,Z1041,Z1041⟩,Z1869,Z2700⟩,⟨⟨Z474,Z3742,Z474,Z474⟩,Z1196,(R u57 Z2067 57),Z2800⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3878,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1456,Z2276,(R u57 Z2928 57)⟩,⟨⟨(R u26 Z847 26),Z3975,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1649 1),(R Z2433 u112 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z911 51),Z4007,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1715 u36 36),(R Z2537 u115 115)⟩,⟨⟨Z315,Z3611,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4158,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1918 6),Z2742⟩,⟨⟨(R Z551 u44 44),Z3786,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u26 Z1277 26),Z2117,Z2821⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1488 26),(R u48 (R u46 Z2332 46) 48),(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z88,Z3436,Z88,Z88⟩,⟨(R Z977 u52 52),Z4029,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u51 Z1763 51),Z2580⟩,⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1122 7),(R u7 Z1967 7),Z2762⟩,⟨⟨Z583,Z3826,Z583,Z583⟩,(R (R u91 Z1372 91) u123 123),Z2170,Z2859⟩,⟨⟨(R u48 Z752 48),Z3934,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1536 32),(R u48 Z2383 48),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3500,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4083,Z1013,Z1013⟩,(R u100 Z1839 100),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u26 Z431 26),Z3708,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1158,(R u71 Z2004 71),Z2784⟩,⟨⟨Z625,Z3860,Z625,Z625⟩,(R u91 Z1411 91),(R Z2222 u123 123),Z2899⟩,⟨⟨Z814,Z3959,Z814,Z814⟩,(R u32 Z1589 32),Z2408,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1881,Z2710⟩,⟨⟨(R Z495 u27 27),Z3754,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1215 u96 96),(R u57 Z2076 57),Z2804⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,(R u46 Z2283 46),(R u121 Z2944 121)⟩,⟨⟨(R u26 Z856 26),Z3979,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1656 1),(R u48 (R u46 Z2450 46) 48),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3988,Z872,Z872⟩,(R u65 Z1676 65),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3564,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z4133,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1890,(R Z2724 u61 61)⟩,⟨⟨Z507,Z3761,Z507,Z507⟩,(R u57 Z1234 57),Z2086,Z2809⟩,⟨⟨(R u7 Z688 7),Z3895,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),Z2313,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u115 115),Z4012,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1725,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3616,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4163,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u46 (R u6 Z1925 6) 46),(R Z2751 u125 125)⟩,⟨⟨Z557,Z3801,Z557,Z557⟩,(R (R u26 Z1294 26) u58 58),(R (R Z2141 u44 44) u58 58),Z2835⟩,⟨⟨(R u71 Z726 71),Z3919,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1496 32),(R u46 Z2337 46),Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z4038,Z992,Z992⟩,Z1783,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z403 65),Z3661,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1130 7),(R u7 Z1977 7),Z2768⟩,⟨⟨(R Z602 u5 5),Z3831,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2194 u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3940,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1549,(R u48 Z2388 48),Z3247⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3509,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4089,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1849 100),Z2688⟩,⟨⟨Z443,Z3716,Z443,Z443⟩,(R u32 Z1174 32),(R u48 Z2025 48),Z2790⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1436,(R u100 Z2258 100),Z2907⟩,⟨⟨(R u65 Z830 65),Z3966,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1610 32) u64 64),Z2424,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z892 u90 90),Z3996,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u65 Z1684 65),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z308 71),Z3570,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4138,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1901 u69 69),Z2729⟩,⟨⟨(R u91 Z516 91),Z3775,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u121 Z2100 121),(R u51 Z2813 51)⟩,⟨⟨(R u7 Z697 7),Z3899,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R (R Z2323 u110 110) u125 125),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3422,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z956,Z4018,Z956,Z956⟩,(R u100 Z1733 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z368,Z3620,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4167,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1944 70),Z2755⟩,⟨⟨Z567,Z3809,Z567,Z567⟩,(R u91 Z1353 91),Z2158,Z2846⟩,⟨⟨(R u71 Z732 71),Z3925,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R u48 (R u46 Z2342 46) 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3483,Z141,Z141⟩,⟨Z999,Z4044,Z999,Z999⟩,(R u100 Z1828 100),(R u51 Z2610 51)⟩,⟨⟨(R u65 Z411 65),Z3670,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),(R u71 Z1993 71),Z2777⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,(R u26 Z1391 26),Z2203,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1572 91),Z2393,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3517,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4118,Z1035,Z1035⟩,Z1860,(R u100 Z2692 100)⟩,⟨⟨(R Z468 u90 90),Z3722,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1186,(R u100 Z2049 100),Z2794⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3875,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1452 u61 61),Z2265,Z2911⟩,⟨⟨(R u65 Z837 65),Z3972,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1640,(R Z2430 u112 112),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4002,Z898,Z898⟩,Z1699,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4150,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1912 6),Z2736⟩,⟨⟨Z529,Z3782,Z529,Z529⟩,(R u26 Z1272 26),(R u121 Z2107 121),(R u51 Z2818 51)⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1485 32),(R Z2328 u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3432,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u52 52),Z4025,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1757,Z2574⟩,⟨⟨(R u1 Z379 1),Z3632,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1116 7),Z1958,Z2759⟩,⟨⟨Z578,Z3817,Z578,Z578⟩,(R u91 Z1365 91),(R Z2167 u122 122),(R Z2855 u115 115)⟩,⟨⟨(R u48 Z746 48),Z3931,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1530 u90 90) u96 96),(R u46 Z2348 46),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3491,Z188,Z188⟩,⟨Z1003,Z4079,Z1003,Z1003⟩,(R u100 Z1835 100),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u26 Z424 26),Z3699,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1153 71),(R u71 Z2000 71),Z2781⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1395,(R Z2219 u123 123),Z2891⟩,⟨⟨(R u1 Z806 1),Z3952,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1578 91),Z2398,Z3292⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4122,Z1043,Z1043⟩,(R Z1874 u5 5),Z2703⟩,⟨⟨Z478,Z3746,Z478,Z478⟩,(R Z1210 u96 96),(R u57 Z2070 57),Z2801⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R u46 Z2278 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z849,Z3976,Z849,Z849⟩,(R u1 Z1650 1),(R u48 (R u46 Z2437 46) 48),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z919 u27 27),Z4008,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1716 u36 36),Z2541⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3612,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4159,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u46 (R u6 Z1920 6) 46),Z2745⟩,⟨⟨(R Z552 u44 44),Z3787,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u26 Z1286 26),(R u46 Z2122 46),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1490,(R u48 (R u46 Z2333 46) 48),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3437,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,Z4030,Z979,Z979⟩,(R Z1768 u36 36),Z2583⟩,⟨⟨Z391,Z3642,Z391,Z391⟩,(R u7 Z1124 7),(R u7 Z1968 7),Z2764⟩,⟨⟨Z590,Z3827,Z590,Z590⟩,(R (R u91 Z1373 91) u123 123),Z2181,Z2862⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3935,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1537 32),(R u48 Z2384 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3501,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1017,Z4085,Z1017,Z1017⟩,(R u100 Z1841 100),Z2684⟩,⟨⟨(R u26 Z433 26),Z3710,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1163,Z2005,Z2785⟩,⟨⟨(R Z627 u69 69),Z3861,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R u100 Z2251 100),Z2900⟩,⟨⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1592 32),Z2419,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4128,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1883,Z2713⟩,⟨⟨(R Z499 u27 27),Z3756,(R Z499 u27 27),(R Z499 u27 27)⟩,Z1216,(R u57 Z2078 57),Z2805⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,(R u46 Z2285 46),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z858,Z3980,Z858,Z858⟩,Z1661,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,Z3993,Z875,Z875⟩,(R u65 Z1679 65),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z301 71),Z3566,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z4135,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1892,(R Z2725 u61 61)⟩,⟨⟨(R u91 Z510 91),Z3762,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1235 57),(R u121 Z2093 121),Z2810⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2315,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4013,Z951,Z951⟩,Z1727,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3617,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4164,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨Z560,Z3803,Z560,Z560⟩,(R (R u26 Z1295 26) u58 58),Z2145,Z2836⟩,⟨⟨(R u71 Z727 71),Z3920,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1497 32),(R u46 Z2339 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z994,Z4039,Z994,Z994⟩,(R Z1798 u115 115),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z405 65),Z3663,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1132,(R u7 Z1978 7),Z2770⟩,⟨⟨(R Z604 u5 5),Z3832,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 (R u26 Z1388 26) 32),(R (R Z2195 u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3941,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1550,(R u48 Z2389 48),Z3257⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3510,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1028 u5 5),Z4113,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1850 100),(R u100 Z2689 100)⟩,⟨⟨Z451,Z3718,Z451,Z451⟩,Z1176,(R Z2034 u36 36),Z2791⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3868,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1449,Z2259,Z2908⟩,⟨⟨(R u65 Z832 65),Z3969,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 Z1611 32) u64 64),Z2425,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z895 u90 90),Z3997,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u65 Z1685 65),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z309 71),Z3589,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4139,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1902 u69 69),Z2730⟩,⟨⟨(R u91 Z519 91),Z3776,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 Z1260 121),(R u121 Z2102 121),Z2814⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 (R u26 Z1482 26) 32),(R (R Z2325 u110 110) u125 125),Z3097⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3424,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z957,Z4021,Z957,Z957⟩,Z1736,Z2568⟩,⟨⟨(R u1 Z370 1),Z3621,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R u70 Z1947 70),Z2756⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,(R u91 Z1354 91),(R (R Z2164 u110 110) u122 122),Z2847⟩,⟨⟨Z735,Z3926,Z735,Z735⟩,Z1517,(R u48 (R u46 Z2343 46) 48),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3486,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1000,Z4045,Z1000,Z1000⟩,(R u100 Z1829 100),(R u51 Z2613 51)⟩,⟨⟨(R u65 Z412 65),Z3689,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z2778⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,(R u32 Z1392 32),Z2209,Z2886⟩,⟨⟨(R u1 Z800 1),Z3945,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1573 91),Z2394,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3519,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z4119,Z1037,Z1037⟩,Z1864,(R u100 Z2693 100)⟩,⟨⟨(R Z472 u90 90),Z3724,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1190,(R Z2061 u112 112),Z2796⟩,⟨⟨(R u6 Z650 6),Z3876,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R u100 Z2269 100),(R u57 Z2926 57)⟩,⟨⟨Z840,Z3973,Z840,Z840⟩,(R u1 Z1644 1),(R Z2431 u112 112),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z902 51),Z4005,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1701,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4151,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u46 (R u6 Z1914 6) 46),Z2738⟩,⟨⟨(R Z549 u44 44),Z3783,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u26 Z1274 26),(R u121 Z2109 121),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1486 26),(R u48 (R u46 Z2330 46) 48),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3433,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u52 52),Z4027,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u51 Z1758 51),Z2577⟩,⟨⟨(R u1 Z382 1),Z3633,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1118 7),(R u7 Z1962 7),Z2760⟩,⟨⟨Z579,Z3820,Z579,Z579⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2168 u110 110) u122 122),(R Z2857 u115 115)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3932,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R Z1533 u90 90) u96 96),(R u46 Z2354 46),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3495,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z4080,Z1004,Z1004⟩,(R u100 Z1836 100),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z425,Z3701,Z425,Z425⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2782⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,(R u91 Z1409 91),(R Z2220 u123 123),Z2892⟩,⟨⟨(R u1 Z809 1),Z3957,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1579 91),Z2399,Z3295⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3531,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4123,Z1045,Z1045⟩,(R Z1876 u5 5),Z2704⟩,⟨⟨Z481,Z3749,Z481,Z481⟩,(R Z1213 u96 96),(R u57 Z2072 57),Z2802⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1459,(R u46 Z2280 46),(R u121 Z2942 121)⟩,⟨⟨(R u26 Z850 26),Z3977,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u1 Z1653 1),(R u48 (R u46 Z2439 46) 48),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z926 91),Z4009,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u100 Z1720 100),Z2548⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3613,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4160,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1921 6),(R Z2747 u125 125)⟩,⟨⟨(R Z553 u44 44),Z3789,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u26 Z1291 26) u58 58),(R u46 Z2124 46),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 (R u26 Z1492 26) 32),(R u46 Z2334 46),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3439,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z4031,Z982,Z982⟩,(R u100 Z1773 100),Z2586⟩,⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),(R u7 Z1971 7),Z2765⟩,⟨⟨Z596,Z3828,Z596,Z596⟩,(R (R u91 Z1374 91) u123 123),Z2188,Z2863⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3936,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1538 32),(R u48 Z2385 48),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3505,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4086,Z1019,Z1019⟩,(R u100 Z1846 100),(R u100 Z2685 100)⟩,⟨⟨Z434,Z3712,Z434,Z434⟩,(R u32 Z1168 32),Z2011,Z2786⟩,⟨⟨(R Z628 u69 69),Z3862,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1427 u90 90) u96 96),Z2252,Z2902⟩,⟨⟨(R u65 Z824 65),Z3961,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1595 32),Z2420,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3547,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1054 u69 69),Z4129,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1884,(R Z2721 u61 61)⟩,⟨⟨(R Z500 u27 27),Z3758,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 (R u26 Z1223 26) 57),(R u57 Z2080 57),Z2806⟩,⟨⟨(R u70 Z676 70),Z3884,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2287,Z3052⟩,⟨⟨(R u26 Z860 26),Z3981,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u65 Z1670 65),Z2488,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z878,Z3994,Z878,Z878⟩,(R u65 Z1681 65),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z302 71),Z3568,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z4136,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1895,(R Z2726 u61 61)⟩,⟨⟨(R u91 Z512 91),Z3763,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u121 Z2096 121),(R u51 Z2811 51)⟩,⟨⟨(R u7 Z694 7),Z3897,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),Z2317,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨Z952,Z4014,Z952,Z952⟩,(R u100 Z1730 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3618,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4165,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1938 70),Z2753⟩,⟨⟨Z561,Z3805,Z561,Z561⟩,(R u91 Z1349 91),Z2147,Z2840⟩,⟨⟨(R u71 Z729 71),Z3921,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1499 26),(R u48 (R u46 Z2340 46) 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3462,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z995,Z4041,Z995,Z995⟩,(R u100 Z1826 100),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3665,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),(R u71 Z1988 71),Z2771⟩,⟨⟨Z607,Z3833,Z607,Z607⟩,(R u26 Z1389 26),(R Z2196 u59 59),(R Z2883 u64 64)⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,(R Z1560 u27 27),(R u48 Z2390 48),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4114,Z1032,Z1032⟩,(R u100 Z1851 100),(R u100 Z2690 100)⟩,⟨⟨Z454,Z3719,Z454,Z454⟩,(R u32 Z1178 32),(R u100 Z2038 100),Z2792⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),(R u100 Z2263 100),Z2909⟩,⟨⟨(R u65 Z834 65),Z3970,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 Z1612 32) u64 64),Z2427,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z896 u90 90),Z3998,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1687,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z310 71),Z3591,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4148,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1905,Z2732⟩,⟨⟨Z522,Z3778,Z522,Z522⟩,(R u121 Z1261 121),(R u121 Z2104 121),Z2815⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1483 32),(R (R Z2326 u110 110) u125 125),Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3425,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,Z4022,Z963,Z963⟩,Z1744,Z2570⟩,⟨⟨(R u1 Z373 1),Z3625,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,(R u70 Z1950 70),Z2757⟩,⟨⟨Z575,Z3811,Z575,Z575⟩,(R u91 Z1360 91),(R Z2165 u110 110),(R Z2853 u115 115)⟩,⟨⟨Z739,Z3929,Z739,Z739⟩,(R (R Z1528 u90 90) u96 96),(R u48 (R u46 Z2345 46) 48),Z3211⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3488,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1001,Z4046,Z1001,Z1001⟩,(R u100 Z1830 100),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z417,Z3690,Z417,Z417⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2779⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,(R u32 Z1393 32),Z2214,Z2887⟩,⟨⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1575,Z2395,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4120,Z1039,Z1039⟩,Z1866,(R Z2695 u115 115)⟩,⟨⟨(R Z473 u90 90),Z3735,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1193,Z2064,Z2797⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3877,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1454 u61 61),(R Z2272 u112 112),(R u57 Z2927 57)⟩,⟨⟨Z845,Z3974,Z845,Z845⟩,(R u1 Z1647 1),(R Z2432 u112 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 Z905 51),Z4006,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1710,(R u121 Z2532 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3610,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z4152,Z1079,Z1079⟩,(R u6 Z1915 6),Z2739⟩,⟨⟨(R Z550 u44 44),Z3784,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u26 Z1275 26),Z2112,Z2820⟩,⟨⟨Z709,Z3905,Z709,Z709⟩,(R u26 Z1487 26),(R u48 (R u46 Z2331 46) 48),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3434,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u52 52),Z4028,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u51 Z1760 51),Z2579⟩,⟨⟨(R u1 Z383 1),Z3635,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),(R u7 Z1965 7),Z2761⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2169 u110 110) u122 122),(R Z2858 u115 115)⟩,⟨⟨(R u32 Z751 32),Z3933,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1534,Z2382,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3498,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1005,Z4081,Z1005,Z1005⟩,(R u100 Z1837 100),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z428,Z3707,Z428,Z428⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2783⟩,⟨⟨Z622,Z3859,Z622,Z622⟩,(R u91 Z1410 91),(R Z2221 u123 123),Z2896⟩,⟨⟨(R u1 Z811 1),Z3958,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1584 u96 96),Z2401,Z3301⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3539,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4125,Z1048,Z1048⟩,Z1880,Z2707⟩,⟨⟨Z487,Z3752,Z487,Z487⟩,(R Z1214 u96 96),(R u57 Z2074 57),Z2803⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1460,(R u46 Z2281 46),(R u121 Z2943 121)⟩,⟨⟨(R u26 Z854 26),Z3978,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u1 Z1655 1),(R u48 Z2444 48),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z929 91),Z4010,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u100 Z1721 100),Z2551⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3614,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4161,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u46 (R u6 Z1923 6) 46),(R Z2748 u125 125)⟩,⟨⟨Z555,Z3791,Z555,Z555⟩,(R (R u26 Z1292 26) u58 58),Z2126,Z2830⟩,⟨⟨(R u71 Z721 71),Z3917,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u26 Z1493 26) 32),(R u46 Z2335 46),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z4034,Z986,Z986⟩,(R u100 Z1774 100),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),(R u7 Z1973 7),Z2766⟩,⟨⟨Z599,Z3829,Z599,Z599⟩,Z1375,(R (R Z2191 u44 44) u59 59),Z2869⟩,⟨⟨Z766,Z3937,Z766,Z766⟩,(R u32 Z1543 32),(R u48 Z2386 48),Z3245⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3506,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4087,Z1022,Z1022⟩,(R u100 Z1847 100),Z2686⟩,⟨⟨(R u26 Z437 26),Z3713,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1170,Z2014,Z2787⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1428,Z2253,Z2903⟩,⟨⟨(R u65 Z826 65),Z3962,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1601 32),Z2421,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3550,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z4130,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1886,(R Z2722 u61 61)⟩,⟨⟨(R u91 Z503 91),Z3759,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 (R u26 Z1225 26) 57),(R u57 Z2081 57),(R u51 Z2807 51)⟩,⟨⟨(R Z682 u110 110),Z3885,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1471,Z2294,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z863 26),Z3982,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u65 Z1673 65),(R u57 (R u51 Z2490 51) 57),Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305314 ok2305314)
