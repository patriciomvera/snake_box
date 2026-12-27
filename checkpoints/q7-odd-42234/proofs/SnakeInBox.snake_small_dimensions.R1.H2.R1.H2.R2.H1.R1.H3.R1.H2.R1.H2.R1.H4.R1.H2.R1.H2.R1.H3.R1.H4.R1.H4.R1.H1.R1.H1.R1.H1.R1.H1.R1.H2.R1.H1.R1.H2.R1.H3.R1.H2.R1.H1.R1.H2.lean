import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2023603) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 9298167940976811344028)) (node (node (lf 647215) (lf 3178765) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 16107044881) (lf 1400875) (lf 1400875)) (lf 15503843527) (lf 59930162274341)) (node (node (lf 1677910035) (lf 3359035) (lf 1677910035) (lf 1677910035)) (node (lf 7583703085) (lf 126458065109076) (lf 7583703085) (lf 7583703085)) (lf 14966989007) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3457387) (lf 10805813397) (lf 10805813397)) (lf 3825541145) (lf 8120967241) (lf 1957999))) (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 11274616839) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175925887434800) (lf 15101321375)) (node (node (lf 663569) (lf 3293461) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 131951596797976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175328519692063703115) (lf 1062977070778040516)) (node (node (lf 88520954929301) (lf 3195205) (lf 88520954929301) (lf 88520954929301)) (node (lf 483379) (lf 136354475212896) (lf 483379) (lf 483379)) (lf 62128917192777) (lf 129207851638955)) (node (node (lf 10805829783) (lf 3473779) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 12765570287955624935450) (lf 132507192090855))) (node (node (node (lf 1237127) (lf 1153060608667254972) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 141302345490641)) (node (node (lf 12013707411) (lf 3178789) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 12080185396) (lf 15906218155) (lf 15906218155)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 10404224882845128286226) (lf 3162451) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 138555109113976) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6107586579) (lf 68727060930661)) (node (node (lf 123705863954589) (lf 3473789) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559963) (lf 68725987057755) (lf 1657386792662171728))) (node (node (node (lf 1417361) (lf 3187075) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 12482723857) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 6913024035)) (node (node (lf 86321931657363) (lf 3260715) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 128655343566906) (lf 11879702695) (lf 11879702695)) (lf 15906480325) (lf 132506789404841)) (node (node (lf 1286173) (lf 3490145) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 120960574849172) (lf 130307900350637)) (node (node (lf 87650737709102135901454371) (lf 10201636888) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094124061) (lf 139103322218715) (lf 132507057856689)))) (node (node (node (node (lf 548883) (lf 2040055) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 15704563818) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 1826911)) (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 16912449553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4899528713) (lf 13134568224772871192612)) (node (node (lf 10268893331) (lf 3277117) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 138552693194836) (lf 132503030849709) (lf 132503030849709)) (lf 16040714443) (lf 13355938164705535475786)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (lf 3825639449) (lf 1794139) (lf 7584211047))) (node (node (node (lf 303109) (lf 208915598770236) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 12482723847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441184869865881632) (lf 1843297)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 102265856147496) (lf 3020251173) (lf 3020251173)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 720660063086346376) (lf 3424585) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840787) (lf 131956697071716) (lf 3959840787) (lf 3959840787)) (lf 123709085573325) (lf 1062978719843958954)) (node (node (lf 12819095707) (lf 3375481) (lf 12819095707) (lf 12819095707)) (lf 136351858360472) (lf 122610379350171) (lf 132507192058031))) (node (node (node (lf 79790579942186610048679940) (lf 25636487262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583082487942) (lf 16107044871) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1613893) (lf 1013431976714698912)) (node (node (lf 801725406134829203) (lf 3211559) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 6241755205) (lf 127008828350631)) (node (node (lf 120407194837147) (lf 3391829) (lf 120407194837147) (lf 120407194837147)) (lf 101716973740181) (lf 5704933397) (lf 68727060930605)) (node (node (lf 1008894837821505680) (lf 3383707) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911276715) (lf 51133398294557) (lf 1657386792661942320))) (node (node (node (lf 1679493) (lf 3260675) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 14227767313) (lf 128104447402121) (lf 128104447402121)) (lf 1026937276495052932) (lf 15772459235)) (node (node (lf 117108525670547) (lf 3244337) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 14227767368) (lf 12819226795) (lf 12819226795)) (lf 5436465227) (lf 136904835899561)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (lf 170428060811286) (lf 16577519767) (lf 132507057823949)) (node (node (lf 15235063971) (lf 12080685108) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 121510733455517) (lf 132506789224625)))) (node (node (node (node (lf 1335429) (lf 141303956300009) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 16644087928) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429913244) (lf 6510338079)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 102264782405656) (lf 102815948431523) (lf 102815948431523)) (lf 12101424440460528091144) (lf 128108474425509)) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 1080961229026328720) (lf 128657491050586) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8781650092566125297862) (lf 13355938164155175485482)) (node (node (lf 2214846491) (lf 3408241) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 51133398278219) (lf 7584210991))) (node (node (node (lf 1351813) (lf 141304224653533) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 14227767303) (lf 3154452519) (lf 3154452519)) (lf 5033746499) (lf 6510338081)) (node (node (lf 3422724115) (lf 3277083) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 123156577386536) (lf 4094042157) (lf 4094042157)) (lf 129206509461699) (lf 1612349146651181126)) (node (node (lf 828750302635262088) (lf 3244363) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550824099) (lf 131956831289446) (lf 12550824099) (lf 12550824099)) (lf 1008921229322190992) (lf 68727060930667)) (node (node (lf 14966841503) (lf 3473785) (lf 14966841503) (lf 14966841503)) (lf 33539064422427) (lf 999920078253801626) (lf 1080995317913796782))) (node (node (node (lf 756683911430455428) (lf 141304224751841) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833174565) (lf 16912449543) (lf 31338833174565) (lf 31338833174565)) (lf 46734412161093) (lf 1153045214430625952)) (node (node (lf 46731190509587) (lf 3408169) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (lf 14027432139) (lf 8781695141208057757862)) (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 6241820741) (lf 110016824881924623630434348)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 68725987057741) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 3416479) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 15033171985) (lf 128104447385737) (lf 128104447385737)) (lf 43435608825923) (lf 15504007363)) (node (node (lf 117110136316053) (lf 3424565) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 15435874376) (lf 16040583343) (lf 16040583343)) (lf 5302214727) (lf 1080992019110461608)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 16510402710) (lf 139104127590605)) (node (node (lf 12013887651) (lf 1089608) (lf 12013887651) (lf 12013887651)) (lf 4094074909) (lf 139103322218709) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597575) (lf 140754200477928) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 1105937) (lf 99517413531813) (lf 99517413531813)) (lf 12819316894) (lf 15101321435)) (node (node (lf 1187857) (lf 3178773) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 123155503644696) (lf 129204361715875) (lf 129204361715875)) (lf 58829979639883) (lf 130307766132933)) (node (node (lf 3825410071) (lf 3391811) (lf 3825410071) (lf 3825410071)) (node (lf 434227) (lf 125359358771296) (lf 434227) (lf 434227)) (lf 62128917192783) (lf 130307900334251)) (node (node (lf 6375596059) (lf 3539313) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 52232909905947) (lf 7449960495))) (node (node (node (lf 188423) (lf 140754468831420) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 15033171975) (lf 6912598055) (lf 6912598055)) (lf 97322144410151951708749891) (lf 12986944728738600452128)) (node (node (lf 3422773267) (lf 3178785) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 131952670539816) (lf 7315365933) (lf 7315365933)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 50029725442067) (lf 3457357) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661834789) (lf 136355146301546) (lf 33538661834789) (lf 33538661834789)) (lf 6107603027) (lf 59930565189709)) (node (node (lf 2214830105) (lf 3375485) (lf 2214830105) (lf 2214830105)) (lf 11584825526706189451290) (lf 122060489179290) (lf 1076488969238724782))) (node (node (node (lf 368669) (lf 141304157634784) (lf 368669) (lf 368669)) (node (lf 10920724715757726105608) (lf 11274616849) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926090784102505085681668) (lf 6778806339)) (node (node (lf 46732801155093) (lf 3522857) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 837756402579759250) (lf 3211615) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 121510330671253) (lf 132507057873101)) (node (node (lf 3422871587) (lf 1187845) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 105180088500219139439820828) (lf 141303419363505))) (node (node (node (lf 253959) (lf 3547567) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 15435874321) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12027628456416746422278) (lf 8634112179769926238370)) (node (node (lf 7822230218758660702340) (lf 3408183) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 16912449608) (lf 62125695688745) (lf 62125695688745)) (lf 7449862223) (lf 1925227)) (node (node (lf 10805813403) (lf 3539303) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 6510256153) (lf 8855504637150434525356)) (node (node (lf 29139809902627) (lf 14630821978) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 139103053717709) (lf 811059))))) (node (node (node (node (node (lf 286727) (lf 1859763) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 15435874309) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 9298167940976811278492)) (node (node (lf 9961593105864873607174) (lf 3195149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 16107315312) (lf 58827831877675) (lf 58827831877675)) (lf 1035941177349128326) (lf 1603340847750594628)) (node (node (lf 2080579607) (lf 3391803) (lf 2080579607) (lf 2080579607)) (node (lf 7583703081) (lf 128657088397396) (lf 7583703081) (lf 7583703081)) (lf 16040730831) (lf 59930564976683)) (node (node (lf 12684894365) (lf 3309933) (lf 12684894365) (lf 12684894365)) (lf 8120639529) (lf 6510157849) (lf 62129856929895))) (node (node (node (lf 1089541) (lf 2072701) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 11275395112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 175925887434784) (lf 14967070927)) (node (node (lf 1187977) (lf 3162391) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 136349643374616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113813212455107) (lf 1062977070778040484)) (node (node (lf 101715094462613) (lf 3342661) (lf 101715094462613) (lf 101715094462613)) (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (lf 101553310987325458780586000) (lf 1071986469458690250)) (node (node (lf 12819112095) (lf 3506547) (lf 12819112095) (lf 12819112095)) (lf 101716906541208) (lf 12765561280206010400794) (lf 132507192090831))) (node (node (node (lf 1368199) (lf 25636487262) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 15436144742) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 141302345490593)) (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 116560312827956) (lf 11879686309) (lf 11879686309)) (lf 7315497035) (lf 135805324288167)) (node (node (lf 10404368998033204142098) (lf 3227987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 12470404363979179180050) (lf 62129722662989)) (node (node (lf 123705863954585) (lf 3506557) (lf 123705863954585) (lf 123705863954585)) (lf 103916399648939) (lf 53332555816989) (lf 1657386792662171696))) (node (node (node (lf 1679505) (lf 3195139) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 12483436602) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 99516071190675) (lf 3309867) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 131953878499386) (lf 12819243183) (lf 12819243183)) (lf 15906611405) (lf 136904835915945)) (node (node (lf 2214830107) (lf 3514795) (lf 2214830107) (lf 2214830107)) (lf 3422871575) (lf 120960574849172) (lf 139104127639757)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 8389107771) (lf 123709890977949) (lf 141303419347153)))) (node (node (node (node (lf 548899) (lf 2023655) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 16107044869) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971869) (lf 6510338139)) (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 16912621692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5436416069) (lf 1603340847750348836)) (node (node (lf 10671562903) (lf 3350935) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 123159932829786) (lf 132503030849705) (lf 132503030849705)) (lf 14966972615) (lf 13355938164705535475754)) (node (node (lf 14832607389) (lf 3309935) (lf 14832607389) (lf 14832607389)) (lf 8120639541) (lf 52233044189267) (lf 62129856897103))) (node (node (node (lf 565253) (lf 208915598639164) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 12483354682) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 6510338141)) (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 11274879016) (lf 4094009387) (lf 4094009387)) (lf 129206375243971) (lf 1892455)) (node (node (lf 828750302635278484) (lf 3457353) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550840499) (lf 136354743648356) (lf 12550840499) (lf 12550840499)) (lf 132505178595533) (lf 1071985919098699946)) (node (node (lf 14966579355) (lf 3408249) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 121510733373595) (lf 131407411994831))) (node (node (node (lf 79791760533807327459983364) (lf 25636487262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 16107233392) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55530236715075) (lf 1153045214564941984)) (node (node (lf 1220629) (lf 3227943) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 126455917625396) (lf 15906218149) (lf 15906218149)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3424597) (lf 102814874558611) (lf 102814874558611)) (lf 103915996995749) (lf 51132995625029) (lf 68726792429645)) (node (node (lf 1008894837821472912) (lf 3408255) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 105015911276699) (lf 68725718605901) (lf 1657386792527724592))) (node (node (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 14228267092) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172895966150788) (lf 15369789635)) (node (node (lf 117110136283283) (lf 3309873) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 14630469704) (lf 16040452267) (lf 16040452267)) (lf 5436465223) (lf 136905372803241)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (lf 1396146674166186006) (lf 16510599366) (lf 132507057823917)) (node (node (lf 11476983971) (lf 12482723845) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 139103053766861) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597573) (lf 141303956299961) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 16912449541) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429847708) (lf 6376087631)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 10201137176) (lf 129204227498147) (lf 129204227498147)) (lf 1663051) (lf 130307497681093)) (node (node (lf 18143619768341) (lf 3473729) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026295952) (lf 131956025983066) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1712209) (lf 131407546245347)) (node (node (lf 2214846487) (lf 3441009) (lf 2214846487) (lf 2214846487)) (lf 3825541145) (lf 51133398278171) (lf 7449960551))) (node (node (node (lf 1613957) (lf 141304224653501) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 14228185172) (lf 56628003282983) (lf 56628003282983)) (lf 5570617411) (lf 53332689952801)) (node (node (lf 5570207763) (lf 3490077) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 125355600674856) (lf 7315267629) (lf 7315267629)) (lf 129207314800843) (lf 1612349146651181094)) (node (node (lf 1269787) (lf 3293515) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (lf 1080978823360118928) (lf 62129722712141)) (node (node (lf 1318945) (lf 3539321) (lf 1318945) (lf 1318945)) (lf 32439015923739) (lf 122060556427418) (lf 8855513644349823500462))) (node (node (node (lf 237585) (lf 141304224686305) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 16912539772) (lf 22542605918217) (lf 22542605918217)) (lf 55530505183301) (lf 1859683)) (node (node (lf 46732801122323) (lf 3424553) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 138550545711156) (lf 3288719403) (lf 3288719403)) (lf 13758980293) (lf 9076843046387410583718)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 6241820693) (lf 110016824881924623227781164)) (node (node (lf 3422855203) (lf 3539327) (lf 3422855203) (lf 3422855203)) (lf 855787295844221082) (lf 68725987057693) (lf 132507192074449))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 15033573472) (lf 128105521225897) (lf 128105521225897)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 117110136348821) (lf 3473717) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 15704342600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989323) (lf 1117020816129425576)) (node (node (lf 6241361941) (lf 3408231) (lf 6241361941) (lf 6241361941)) (lf 466997) (lf 135254830006422) (lf 139104127590573)) (node (node (lf 15235113123) (lf 14227767301) (lf 15235113123) (lf 15235113123)) (lf 8389107765) (lf 123709890928797) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335443) (lf 1153058410315186360) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 12819218590) (lf 123710025195727)) (node (node (lf 139273) (lf 3195157) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 125354526933016) (lf 129205167055019) (lf 129205167055019)) (lf 58829979607107) (lf 130307766132901)) (node (node (lf 18143619751945) (lf 3424579) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 126458870415456) (lf 3959857203) (lf 3959857203)) (lf 53331750395977) (lf 130307900137643)) (node (node (lf 6375596055) (lf 3359091) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 50033349713947) (lf 7449927759))) (node (node (node (lf 319495) (lf 140754468700348) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 15033491552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13356277955) (lf 123710025212113)) (node (node (lf 5570256915) (lf 3211553) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 136350717116456) (lf 11879686315) (lf 11879686315)) (lf 1053962173398221003) (lf 128108608643271)) (node (node (lf 50031738724379) (lf 3490127) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 138554169589866) (lf 29140480991253) (lf 29140480991253)) (lf 5704933443) (lf 59930565189677)) (node (node (lf 6509830173) (lf 3391869) (lf 6509830173) (lf 6509830173)) (lf 1414162721943142426) (lf 1810525) (lf 1974385))) (node (node (node (lf 630813) (lf 141304157569248) (lf 630813) (lf 630813)) (node (lf 10920724719606218145800) (lf 11275477032) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926681079912863791333380) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571348) (lf 14765695172) (lf 132507057873069)) (node (node (lf 6644097059) (lf 1089553) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 105181121531399715324264476) (lf 132507191877809))) (node (node (node (lf 647175) (lf 3383707) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 15436226662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13893165251) (lf 1876069)) (node (node (lf 7822230220957683957892) (lf 3424567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703087) (lf 119860995244116) (lf 7583703087) (lf 7583703087)) (lf 100949364644900102929465414) (lf 61030211084387)) (node (node (lf 10537361557) (lf 3359083) (lf 10537361557) (lf 10537361557)) (lf 466985) (lf 8120868937) (lf 9298240007368015970476)) (node (node (lf 55528088969251) (lf 15033171973) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 139103053717661) (lf 679987))))) (node (node (node (node (node (lf 548871) (lf 16510632114) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 15436128358) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 9298154428528259072156)) (node (node (lf 1302673) (lf 3244301) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 16643981329) (lf 58827831894059) (lf 58827831894059)) (lf 40136939708425) (lf 1603340847750594596)) (node (node (lf 2080563219) (lf 3440955) (lf 2080563219) (lf 2080563219)) (node (lf 91882494582086001678942224) (lf 131955623329876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13893198023) (lf 61030076801099)) (node (node (lf 14832378013) (lf 3342701) (lf 14832378013) (lf 14832378013)) (lf 8120639513) (lf 8120967193) (lf 7584211051))) (node (node (node (lf 73733) (lf 68726792364093) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 12080021511) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 175925887369248) (lf 14967070879)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 120410416455883) (lf 1044961022799544484)) (node (node (lf 101715631349911) (lf 3227975) (lf 101715631349911) (lf 101715631349911)) (node (lf 417811) (lf 126459138850916) (lf 417811) (lf 417811)) (lf 101553901283135817486237712) (lf 1071986469458690218)) (node (node (lf 14966595743) (lf 3539315) (lf 14966595743) (lf 14966595743)) (lf 136351858458792) (lf 12765570287405265141786) (lf 132507192090799))) (node (node (node (lf 1630343) (lf 3129454) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 15704342535) (lf 783718705347707014) (lf 783718705347707014)) (lf 15235375299) (lf 141302345474209)) (node (node (lf 12013723795) (lf 3309861) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 119858847760436) (lf 12685025453) (lf 12685025453)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 87421711769747) (lf 3277139) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608667668) (lf 1744981) (lf 62129722662957)) (node (node (lf 123705863938201) (lf 3539325) (lf 123705863938201) (lf 123705863938201)) (lf 103916399648923) (lf 51133398294605) (lf 13577312605488510795824))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (node (lf 101716705222823) (lf 589841) (lf 101716705222823) (lf 101716705222823)) (lf 954875284410613892) (lf 7181459491)) (node (node (lf 117108257235091) (lf 3326251) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 1946378261) (lf 3375461) (lf 1946378261) (lf 1946378261)) (lf 1396146674166186006) (lf 14966907031) (lf 139104127639725)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 121510733455565) (lf 141303419314385)))) (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 16107217008) (lf 95119098552483) (lf 95119098552483)) (lf 851282596235411612) (lf 53332690034719)) (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 92369177608216) (lf 102816082665643) (lf 102816082665643)) (lf 44535120437257) (lf 130307766132963)) (node (node (lf 10671546515) (lf 3375425) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833321) (lf 125358956118106) (lf 132503030833321) (lf 132503030833321)) (lf 16040714439) (lf 13355938164705535279146)) (node (node (lf 8117414157133615939732) (lf 3342703) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 52233044189259) (lf 62129856897071))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 589831) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 53332690051153)) (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 116559507521576) (lf 7315234859) (lf 7315234859)) (lf 129207314784459) (lf 61029808365607)) (node (node (lf 828746454143238280) (lf 3490121) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170915) (lf 138553766936676) (lf 12148170915) (lf 12148170915)) (lf 132506252353743) (lf 1941613)) (node (node (lf 12819095703) (lf 3424633) (lf 12819095703) (lf 12819095703)) (lf 33539064487979) (lf 122610245001371) (lf 131407411994799))) (node (node (node (lf 6198790635083801870468) (lf 25636487262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 9445746397716005126304)) (node (node (lf 15944596496403) (lf 3309863) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906349229) (lf 128654940913716) (lf 15906349229) (lf 15906349229)) (lf 7315628109) (lf 9076870068535266394310)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995733) (lf 51132995624981) (lf 68726792429613)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 68725718605853) (lf 132507192107241))) (node (node (node (lf 1679517) (lf 3326211) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 14630469649) (lf 128104984289445) (lf 128104984289445)) (lf 1026937276964839556) (lf 15369789603)) (node (node (lf 99516339658901) (lf 3375413) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 15033172040) (lf 12819226791) (lf 12819226791)) (lf 6376005711) (lf 1117024664621465828)) (node (node (lf 4093911069) (lf 3506533) (lf 4093911069) (lf 4093911069)) (lf 170428060712982) (lf 14899789974) (lf 139104396091597)) (node (node (lf 12013854883) (lf 12483338298) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 139103053766813) (lf 9445818464107210014896)))) (node (node (node (node (lf 1204359) (lf 136905775456441) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 16912523388) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022027194524) (lf 6376087583)) (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 116558433779736) (lf 129205167038635) (lf 129205167038635)) (lf 58829979623499) (lf 130307497681061)) (node (node (lf 18143619768329) (lf 3522881) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961228892078224) (lf 136354072559706) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (lf 8120639529) (lf 51133398212635) (lf 61030076833839))) (node (node (node (lf 1105927) (lf 141304224522429) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 14630469639) (lf 6912548903) (lf 6912548903)) (lf 5570650179) (lf 6510321697)) (node (node (lf 1812127763) (lf 3522845) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 126455112319016) (lf 4094009381) (lf 4094009381)) (lf 129207314768067) (lf 1612345298024710182)) (node (node (lf 32437673631771) (lf 3342667) (lf 32437673631771) (lf 32437673631771)) (node (lf 837768498751226002) (lf 138553901154406) (lf 837768498751226002) (lf 837768498751226002)) (lf 1080987069898670224) (lf 62129722712109)) (node (node (lf 2214846489) (lf 3187075) (lf 2214846489) (lf 2214846489)) (lf 1414163272303001642) (lf 999920078253801626) (lf 1080995317913600174))) (node (node (node (lf 368657) (lf 141303956250849) (lf 368657) (lf 368657)) (node (lf 10920724719606218145828) (lf 10200743953) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042054213) (lf 6913040483)) (node (node (lf 29139004497941) (lf 3457321) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 12482838586) (lf 3288719399) (lf 3288719399)) (lf 14832738507) (lf 9076870068535266164902)) (node (node (lf 120409073901723) (lf 3277149) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 51132995510293) (lf 132507057873125)) (node (node (lf 6644080675) (lf 1105925) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 68725718556749) (lf 132507192074417))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 15301640209) (lf 128104984289417) (lf 128104984289417)) (lf 56630151028807) (lf 15772442819)) (node (node (lf 6641530511650192507012) (lf 3522869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 16107044936) (lf 1450033) (lf 1450033)) (lf 6375989319) (lf 1117024664621465768)) (node (node (lf 6241624093) (lf 3424615) (lf 6241624093) (lf 6241624093)) (lf 3825639465) (lf 6510256201) (lf 9298240007368016167116)) (node (node (lf 8338730055520019054755) (lf 14228168788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107757) (lf 139103322218701) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597587) (lf 140754200477880) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 10200743943) (lf 125906229469349) (lf 125906229469349)) (lf 105015844126878) (lf 123710025195679)) (node (node (lf 270353) (lf 3227925) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 126454038577176) (lf 129205167022243) (lf 129205167022243)) (lf 12175256455500821782594) (lf 128108474179749)) (node (node (lf 2214797333) (lf 3490115) (lf 2214797333) (lf 2214797333)) (node (lf 3557187619) (lf 128657893703776) (lf 3557187619) (lf 3557187619)) (lf 62127843418185) (lf 131407411962027)) (node (node (lf 10551960966121102983190) (lf 3391859) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 136901614280873) (lf 12765570287955625001034) (lf 7449927727))) (node (node (node (lf 581639) (lf 1153060608667254972) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 15301640199) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 141302345490653)) (node (node (lf 10134659219) (lf 3277089) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 138549740404776) (lf 11611234469) (lf 11611234469)) (lf 1679437) (lf 135805726957799)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 136355548954736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5704933395) (lf 68726792478797)) (node (node (lf 6509830169) (lf 3416479) (lf 6509830169) (lf 6509830169)) (lf 105016045559987) (lf 53332555817045) (lf 62129856946257))) (node (node (node (lf 9887797121271134814212) (lf 141303889133792) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218129416) (lf 12080021521) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111747289283) (lf 7181492323)) (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 15906513101) (lf 128108608659625)) (node (node (lf 981886983818403986) (lf 3342687) (lf 981886983818403986) (lf 981886983818403986)) (lf 828761849185206420) (lf 14765695124) (lf 139104127639781)) (node (node (lf 3422904355) (lf 1187973) (lf 3422904355) (lf 3422904355)) (lf 4094124085) (lf 123709890978005) (lf 141303419347177))) (node (node (node (lf 385055) (lf 3211529) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 15704342545) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 59930162520101)) (node (node (lf 7822230220957885309060) (lf 3473719) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 123159530176596) (lf 3288703017) (lf 3288703017)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3391851) (lf 12684861595) (lf 12684861595)) (lf 466969) (lf 5704851481) (lf 9298226494919463764140)) (node (node (lf 55528894275619) (lf 15033475168) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 9298167940976811344076) (lf 203416228479026))))) (node (node (node (node (node (lf 286739) (lf 16712130791) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 15704342533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 9298167940976408625308)) (node (node (lf 1433745) (lf 3260685) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 16644186232) (lf 58827831861283) (lf 58827831861283)) (lf 5436416071) (lf 1603336999258325028)) (node (node (lf 10256524826167014998022) (lf 3522875) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97318524526761) (lf 136353669906516) (lf 97318524526761) (lf 97318524526761)) (lf 14966972619) (lf 61030076801067)) (node (node (lf 12684861589) (lf 3162479) (lf 12684861589) (lf 12684861589)) (lf 3825639465) (lf 8120770585) (lf 62129856929839))) (node (node (node (lf 172037) (lf 208915598770268) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 175925618933792) (lf 1008928926708908190)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 98967321215016) (lf 3288703019) (lf 3288703019)) (lf 129206509478091) (lf 1062975421309026468)) (node (node (lf 101715631349909) (lf 3342663) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840803) (lf 128658162139236) (lf 3959840803) (lf 3959840803)) (lf 101553901350691461298487312) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 136351858458776) (lf 122610379350219) (lf 132507192058063))) (node (node (node (lf 40134926082057) (lf 3129438) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 15704580202) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1017924579749298371) (lf 1153045214564942032)) (node (node (lf 12013756563) (lf 3162407) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 123157382692916) (lf 15906250925) (lf 15906250925)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 102815008792731) (lf 3342675) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740197) (lf 6241820755) (lf 68727060930637)) (node (node (lf 725166411895472272) (lf 3359103) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399583387) (lf 68725718605909) (lf 13577312605488510795824))) (node (node (node (lf 1417349) (lf 3227907) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 1187912) (lf 128105521160359) (lf 128105521160359)) (lf 1026932878448541828) (lf 15504023779)) (node (node (lf 99516339626131) (lf 3178801) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (lf 1695823) (lf 132506789388457)) (node (node (lf 4093878299) (lf 3391845) (lf 4093878299) (lf 4093878299)) (lf 170428060811302) (lf 16577716375) (lf 139104396091621)) (node (node (lf 12013838499) (lf 12080021509) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 139103053766869) (lf 141303419314353)))) (node (node (node (node (lf 1204357) (lf 25233924152) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 16643981317) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913260) (lf 6510338127)) (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 98966247473176) (lf 129204361732267) (lf 129204361732267)) (lf 5436416009) (lf 128108474425541)) (node (node (lf 711652314142883974) (lf 3408193) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 797232803100295312) (lf 126458467762266) (lf 797232803100295312) (lf 797232803100295312)) (lf 16040845519) (lf 13355929156955920744490)) (node (node (lf 1302559) (lf 3375473) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 52233044189211) (lf 7584211023))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 1105992) (lf 56627600613411) (lf 56627600613411)) (lf 5570601027) (lf 53332690051105)) (node (node (lf 1812111379) (lf 3244315) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 119858042454056) (lf 3288703013) (lf 3288703013)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 828750302635278472) (lf 3162443) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170899) (lf 128658296356966) (lf 12148170899) (lf 12148170899)) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (lf 33539064487963) (lf 122060556427466) (lf 1080995317913796814))) (node (node (node (lf 684626317392527492) (lf 141304224751857) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 1153045214564843680)) (node (node (lf 29138736029715) (lf 3375401) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 131953475846196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 100344827939109294114947140) (lf 9076870068535266394278)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (lf 99517816152213) (lf 46734814781461) (lf 110016382146554406048989228)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 68725987057749) (lf 141303419363565))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 14630920282) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 15772475619)) (node (node (lf 117108525703317) (lf 3391797) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 15301640264) (lf 16040452263) (lf 16040452263)) (lf 7449747535) (lf 9150666052579048063144)) (node (node (lf 6241394717) (lf 3539301) (lf 6241394717) (lf 6241394717)) (lf 170427658059798) (lf 16510599318) (lf 139104396091565)) (node (node (lf 15235080355) (lf 589829) (lf 15235080355) (lf 15235080355)) (lf 4094074925) (lf 123709890928845) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 1187847) (lf 125906229436579) (lf 125906229436579)) (lf 12819316910) (lf 12913153249393756454942)) (node (node (lf 927837191354318982) (lf 3326223) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 119856968712216) (lf 102816082649251) (lf 102816082649251)) (lf 58829174300739) (lf 125909316706469)) (node (node (lf 2214797335) (lf 3547567) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 138553095848026) (lf 1466419) (lf 1466419)) (lf 62127843434569) (lf 131407546245291)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 8120639513) (lf 52232909905995) (lf 7449960527))) (node (node (node (lf 73735) (lf 140754468831452) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 14630838362) (lf 6912532515) (lf 6912532515)) (lf 6644392003) (lf 53332555735073)) (node (node (lf 5570224147) (lf 3522847) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 128654135607336) (lf 7315234853) (lf 7315234853)) (lf 981897982156300482) (lf 1612349146650951718)) (node (node (lf 50029859676187) (lf 3375437) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482805) (lf 131957099724906) (lf 1482805) (lf 1482805)) (lf 1080987069898653840) (lf 68726792478821)) (node (node (lf 6509830175) (lf 3219847) (lf 6509830175) (lf 6509830175)) (lf 1414163272303001626) (lf 120960977551514) (lf 1080995317645164718))) (node (node (node (lf 630801) (lf 141304157634800) (lf 630801) (lf 630801)) (node (lf 10920688686960707141640) (lf 10201735192) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042086981) (lf 7181475939)) (node (node (lf 46731190542357) (lf 3506473) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (lf 15906480331) (lf 9076870067985174806694)) (node (node (lf 120409073868947) (lf 3342685) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 12544200348022960848916) (lf 139104396091627)) (node (node (lf 2886000675) (lf 1089543) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 68725718556701) (lf 141303419363537))) (node (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 15302008932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151012419) (lf 15772442787)) (node (node (lf 7822122132367603810436) (lf 3359031) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 16643981384) (lf 3288719401) (lf 3288719401)) (lf 7449731143) (lf 1117024664621449384)) (node (node (lf 85837127663781805736280084) (lf 3457383) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3825639449) (lf 8120967253) (lf 9298240007368016167084)) (node (node (lf 1351717) (lf 14630469637) (lf 1351717) (lf 1351717)) (lf 8389107741) (lf 139103322218653) (lf 811091)))) (node (node (node (node (lf 1597603) (lf 136905708339384) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 10201653272) (lf 125906229502117) (lf 125906229502117)) (lf 1441184869865881632) (lf 15101321423)) (node (node (lf 401425) (lf 3277077) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 128653061865496) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175328513094859710530) (lf 130307497435301)) (node (node (lf 3825410069) (lf 3178821) (lf 3825410069) (lf 3825410069)) (node (lf 3557187603) (lf 131956428636256) (lf 3557187603) (lf 3557187603)) (lf 62128917192781) (lf 131407411765419)) (node (node (lf 10805829787) (lf 3424627) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 12765570287955625000986) (lf 110620845065368920025317422))) (node (node (node (lf 1122439) (lf 139104060407996) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 15301927012) (lf 127004935774371) (lf 127004935774371)) (lf 15235326147) (lf 123710025212065)) (node (node (lf 10403094675) (lf 3457315) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 102266661453876) (lf 12684992683) (lf 12684992683)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 138554572243056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6107586627) (lf 68726792478765)) (node (node (lf 87046200935750735069642768) (lf 3441021) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 53332555817037) (lf 62129856946225))) (node (node (node (lf 1286289) (lf 3162371) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 12080783412) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 6913024067)) (node (node (lf 83418980732527781374738436) (lf 3244331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 981886983952621714) (lf 3375457) (lf 981886983952621714) (lf 981886983952621714)) (lf 846776247694688404) (lf 14295793812) (lf 130307900350669)) (node (node (lf 6644129827) (lf 10200743941) (lf 6644129827) (lf 6644129827)) (lf 4094124077) (lf 123709890977997) (lf 132507057856721))) (node (node (node (lf 647199) (lf 3227913) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 15704662122) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15503777987) (lf 55531981545509)) (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 125358553464916) (lf 62125695672361) (lf 62125695672361)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 14832345243) (lf 3441003) (lf 14832345243) (lf 14832345243)) (lf 991289) (lf 8120868889) (lf 9298240007367613317292)) (node (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 8265136760400524181660) (lf 2023651))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x12da662c4811989334e26f846499a3007c23f86cd0da61ea41224ccf89be11aa666c7a90fe5332e33386a49993182c58a4b7b8bda2dea663c781109523d64d8880e912f23d444b880e992700a40138c929257265c4954cc58f4e1b32661c9a9101d3306321812e997f281c39b89fe997b0b240384cbb8ca608ac3674cb9873e207265bc39f103532d64048cb386e22072658c847195f32ac4134cad86e2207a655cbf7137104665078809023125ae3c48bda8233283c08c8371103e0dec4f186eb12d6282a654c6a11062156a621c9bd11a1046607f8a0f101215bc08c89e70052009c18c8c42994f27244b24c918052009411a8258989f0c0c12e4c23979a2592469cca514050466404811913be0e7c40f881d00520094611884f10a2282c4fd896b13c60c0c12e88cf11a621ec43989c71222211c318842692d71ba437189ff140632143c4887592d6211443a89ce984704644ef80ff13b2275401480250046308c4f18c4f14160c0c12e88d310e624442138051036604ba627c029004a313c36f86e504b2280c64889fe98471ba437186eb13fe280c42d8c85125a308a652cc8513fd328e10e86e70d4532863348804993f087437386690eaa1a8a638c4ed18e1225e43c89b290df020c4378896993b0fa41db4c9b90061c9264cc1570b71325e404881c992b10ec2414c9386320d02648cc791909312e0ab83d8823304646254c8f8ed201c246cc87911b132363cd884298bb26bc4694c4d908e24b65fb89648233313408c80ff18ba0d8c4964c4d8232045c07f8c4c9917320c4154c4d989a279c18c88090052009c2b78c438c12310a626c8090052009464589e3189a27ec42a8a0b0606109c488887311a60972645c02b0052300437586e90dc6282c4ff8a030f121954644c845138e21ec4b28686990f183c4254c85805600a45f54c698eda31a2641cb5111e132063c48c7f8caa1ac263ec6550d6931ee32a87890d6531e663588d092bf210c5fb895e98ef0bb404b4c758dbe2062639c8ef121d31c6277884291df26f44774c6f98a6210a636c6190add31ae4de896698d31dbc0384c6796c6233a632c8090add318e407878917b931865f1884498bf1e244224c4b9896283a62ec8090ade20743048847005200944e389cd10f621cc46788fb04b20d9c4f18319073a279a62dc7930d71316647b8c579392243262ac8731359314e5fc880e915726d44554c5187b6108a60ac9ad135e2442496c80910322074496887b138e3052627c6df0dd6313c501492d8052009c46788ed1259313e11a89e2989b160c4f74c4b8b0e27ba624c1b10835311e42384f91089223e0418143111e22b64db88ac925b311c4f1839d1259311e0148025046a097450183030dbe282a622c7411791310e1a08c4197b223b261fc40307a530f646a842110ea244a61dc9b112ee1aca61cc46300e130de1f1882a986b21d446a4c338ffa23b44e4899a9863188c25985b8985f18642d94c2d88ba156a615c77300e130a64d58c27937a26ea612cba3138d308e42a88450f12282a610c6210add307e5b188ec983b21c44b94c1b8c16211a60cc6090add2fa65f488d4982f18942b94c158ade304e304884698231e043674c0f8f022112606c4b50b71302e2ee85b2981321e447a4c07935626f44778340980b214440e4c0388de15c24a4c9bd129130061ce881e97ff2e0c4794bfd8cba2fee3c986b097f326a45fbc9c9138d2fd63a089fe97e72f344d44bf1935a26bc4c94bef8b8220aa5f6c4750d612fae32a868697d3265c4d848cb934e232a5f3c3b5120321ec48048d78052009c1a0487790ee235a496c34113cd21de43b892c97cb1d7441c4be3935e2732492c9a712492f8632e87fc97bf2f644d44bdd93522f6e43d89c710892e5e5cb88ee97b321ec4e3884697af14e44f94bd590aa20625e9c8b111c326244704bd186360fa419e4bcf86320dd411a83410d6a23b45e6c9c912e12f2e22a8686979319543424bc781d615725e2c5390ff92e8626a8ba097870c644e389cd10f621cc476890d11f60cfc211811306d12f061698288977f24bc4da891e977b1a9435184e10ed601c25ddc6a50d4613842324bab8a1a2eaa5dcc29d0e552ede32b872f0e152ed63d0872a9767201c4024bb18cae1cdc3844baf8cae1cdc5ae8709175b26e44bdc9c912f52eae1788096975319cc0104ba789ae16da5d2c971174727244674ba189ae20da5cfc3c50b652e7614683d4973719b44024b9992ce2e5e4de89aa972b2a6406c8ac697270d9c3598b9191fa25de4cb8976971f08dc11c8b5796ae00325c6c1f70d4d2e2e065834097130f4c5c3c1b10b652e160ab85b2970721d44b54b81846a0d9a5bfc66f10092df635386a10dd208825bdc5eb00e12de62038b6096ef0cc4199802096eb1c9439582cd09ae01c25b9c2ed03e92dc625680709107223c432c05d10ca220a5b7c7830d652db643080d310bf217c0064b6b8cea12d43944b69801a017442f89b511012d9e1b38b6593522d8e4e488f696c31d943b1807096bf1d045aec3f310512d6e22a8aec96b312bc2234b578106218c4db888e96ab223c0414b53904e2d4643989be969f10fc21e8722969b03ac2af4b4b842e0cbc1a7802108c2157a5a4c20f06b92d1e078855e968b03cc078807106fa295a5a1c02f017e05ec0ac808500e1) (ReplayFast.packedGroup 6 0x26e44d789c911f6271c42287810f0a1e2453f8a7b0cd21b6c367881f04560dc41b64df99376209a6f4cde914cd37de62988449bd31ecc5438de914e617c42bd8a6a9bd711fc2b54de98b022a1a5a5c7851b7a352a3d9c7b314de1c1405480a51bca2a0c6f48a7f16961b6c53d865d0f0637c453986db14f6182c42189cd135e25d46f54df5939e1f246f9c997132937c6428864e969720243d9870500c2017c4ee8a1b00c6207c40c883110a217fc6f88df30cce1b3c351880504c207b45a582209be7286c0448c950ad537c650d80890d42199c33584830ad537ae3748d5d9aba1aca6f4c08700c2277404480630eba19a43928723096e007c21e829f0d422df41958403100a204441c47b3810e018402f89dd143602240318de90f6637c45438df31bea1edc40386db0d421a8c40c8deb10a217fc23084b7100a1ca45bb829e9beb021c04487b49be7021c044875d0f691ece04380890cd2199c3d94df19ac637be2f88da49bdb0cbc4024deb8112018c00f81e5096e1ca26f4c705015202946f28a871b4a379e429864e9bcb1d9c05480a7109e1b943fa4de38cce087436e86a49b27364c3534de18e5e377e32b86849bbb1b743504ddb8ff20d9a448c8910105376636c86a09baf1e043f84dd59aee0da24b0c96312c1374e0428a1b01e203ac0874dd18e62209a6e7c01d02ae34ea5d6cbad0e15373607f83689b9712d45b583cf0b71372605280a3073e36ba621cc43137536d639686a29b3f0f0c3944ba387d220aa439c7fd04b22e8c4cd47059b6a21cc3828c97150d1c1638286091b62371a439cdb51b3e2a2c38286090b760dc44398dc7150d2d4e407874116a5371e5ec8cc29b8b20ac438c9bb10e236764d5880e90e7202440c8d9d0ae211bc4398a770dca1b6c3748a8314f6296c3c4823510f7210c6b686b690e7211c4e389cd10f621cc4dc8975104e1d0454186eb0dbe296c53d86551a313676404881906e203fc6e28d9d1972297c42383f31b59371637286db0dd22a0c53d8a5b0f1208d442189cd10e623ec4ba836b0ff21aca6e1c0851436048c05e810e9b8320ac1018dbf938a302419e4db59b3e18242dd8089010a18f431385a91b6936f63e08dbb938e36e64e4898e9b6b36d45454db78f6e1c8a6dac087010a106c42389c710f626e441583db07e60f8c52f8a631b670cac1e94db1814a028c1b88379070a297c52b8daf81e204c26d6ccab105536ae4138da99956210a6d3cb53101d3696539858114cd36866d08a729b470f0c4024da18b06299a6cfc705011202142f385f10c4d36760428a1b00c62774087801d017a119c2af4c0381fe300a6cdc3190679353e2378d4e9b33032c6c74d9781fe15c26cac0eb06bd364e10e86f49b230e9407883a89b1f11242af4d8d9abe2012653c203179123de65388f69ae735cc539471d8e3a0f626c5c0a9014e1fcc41887ee9b1302a4053884f0dbe1fca6c3c80910311c163828d8314e536164ba8873139a210a6c1cd7314d5360636d87b69aff1cb43414d738aea299a6b8c0d90681358611a86b28e0b358453586090b7618f430c8a6f0a72358c5438809103a20643828a7b1ae6297c6bf8d8114b60e846b84d8194f629dc32a820314ce2f2c4b2887b13360c643fe4c1d846a1ff43598c1d133935fe3748a5b06e20c646bec2351af7211c6bcc3671aef27346bac9af11f535ce65c8d7194ae35be2be8a669adb27344b3c9af12e91c164048819103a1b7c37186db14ce2a0c52d8a7712ce1cbc53f866f0e0a35ae18b88048e0b14e440e881914ce1b7c54186e314b61b6c53b89670e5a1c1262bc203067a2ffc5e5470586e220e41ed83030842315c382496786e20c0c4b3820314be32e46b5496788aa1a2c4b3887111a2264412e848f891e1f2a6b5c57d14ad35a63ab87b88e0b25344cd89c70b3a1ff442184930ca61c143c0872314fd359e3c4878514f629fc6b2c66f0e45358e535857b14cd3586031805f0c0e18643024d5f8036007433c4d5d846a296a5d4ca1b13ba19c45d44d5b87b620aa6acc2351aaf0c0c12d4d55873e04c26a9c3030f8535461ed833c9a9f1e043584d4d983e0da26a5c785108535262f385ae9a8f24b43424d4587b620fa6a1c39d103535065cc86849a7f178441d4d3d897216ba69dc4b90b7134e64e98915884621e643c89149a6f2d4468a4d3586320d9a699c7c11a6314845334d2f8f0a2112696c32106d134ae12787c296a32d444b44d298a421f02693c5210f9534962dd85609a47114c3414d218b9e209a68fc85310813476396883e9a3706f42114d19846a1ad268bc32d065e008268ac7371051344e1ed83589a230d9c687cc6111f5343632b8d0b8e5e1a0a431c9b710c5342629087850f81220e44180829a0f0c641b44d058f262112681c1b7084d340606a833e99ff1e4c53f4cfd8f261aca67dc3dd084533e61c58cf786360f7419e4cf591020172679c78515052d4e5a989ac99e311543414861863e217e430885e99df0fcc4154ced81b20cfa675c45519d31a0c673cb5312d1262e041879f112a256c4c54ce585060a1c2cf859d027604fc24d849516d124be4da892e882310f4269846a881f1044035840e99c720ec41c85fb18d1338632a865716661e8459c4cdf905633765ed89b899b703140874cd989ba13643504cd78f52090c3674cd59742)) (q (ReplayFast.packedGroup 6 0x3a3e74788429d5f18642b5486390c6003264dcc9b07a13ab616a83669d570a6c1e84ea981960cfa490c9b712413a9e3978b029d4b02fc0bd80fa9d4707b40f583d09d4336ec3e14e9f8b82209a74ec789160126ee4de89bb10513a6e15e83d09d3308dc33086b29d2f182c74ac79310853a4e14e83d09d23202440f4d69866635a2747c6090ad53a362dd8dd09d171ba440d4e898e8220a26dcc7411d0125c66dc89709d0f2bf4742c58315d13a0e25884469d031f0c73fc8291cfb309c4c84e7b87b20f440be8b749cf31cb43e54c8f8e5a1c923bbc76b191d1dd63ba806f0eed39de342868b0cb211624bac9af12ea1aca73ac321076d39ce036806b0ef139c62f3883b1cdf16cc2d782cd02fa2e840384419835a06c42b744178832024420b4dbd9b7a2112736c7f91cd7384c4224e698d6e318663089749ccf2ac458f8e65860610825cbcb970679398e2fd85f900e139862fa85f700e1397e036806f0819397629087830e621f0272dc35d06b2061c07b4e5987c62b825ddcbbb1caf00cc3524e5589ba14c2729c37b1ca30c841b34e4f8dd6350a726c99d0ff9392e11a8b938cba2e4a724c2110d4531de0218c7699c7338c723c02f0066157a722cad71c872b54720c57515b538fe37286a8978b11545e286831706268271ec2031c6a329a71dc01d003e2f8a71cc6550cae2cba71bc17d0b6d22364da888c9c6b2ffc19e4e33887a12e2611c6b118461a0a718c02f030e31a2717c02f006615824c3c9b5130d38b618d833c9c572e441b34e298e6e209a713c3030f95345e4ee8a1b1a2d252e4d7894a9c4b0f3c4024def8f8237bc4c84e23904e2d443424969935e25a2709ce13139d38764408e1d0bce29ac2f08d729c3b2a2c70e8a5f0b76358c5438705101215bc710c0ff1c3538764408e1d0bba29cc6b18a870e0a20242b780851436372452b810f19b620242b780c301fe2a2c04380850112018c20d81bd06fa388453183e30642108c62c83689c43373c1ec88051c3f1c842dc4e1d8e0a358c54388090ade03fc2b58a8b0152029402f80630b76181c32788551506386c52f8e1d108a272c4de89bb1ba2209c61b8a7f0e82298c6ff8a769c3b2a0c3c48e0f14f611fc6fc4e1b863233bc1b98e16925326bc4944d639ac622042ee8da49c3319743c98d609c2f26fc70acd7506d123fe48b88fe9c2725dc3584d3b803a030c69d4e118e420f62707c7890f0a29ec3378a7e9c1b021402f8e0b818e0562704c75d1b95381e405801d08fe043c2b94e058caa1d046784df993ba286c68b88049bdf26f46fc4d6981860f4a440c7050152029402f8063110217fc302864f10a637c44188a83150e35a46f5c8451b6327344d789ad1b170dfc4074d698112018c3c48d6714f612dc6aec80b1bd523562ac8128910323545438def110134ce5fc884297c70cd440249958152029c3c087930fe21d5c53f48d5910217c45398a6f0c1636c446a8a77132a2a0c5f18c7514f6195442189cd135e25d467f80a9014e021c0448d8b1ad21fd267fc6eb1ab931d64038c7497c702a405387810fe236243ab8cff14f52f6607f856e938f1ff44218be3133d2656537860b132a0f6c42389c71392243464b8371084610840de830314ae0e8452d499594de182c41c872d17b229ec3c48847139e265c4ca8d3297b3201c40c86e314ce296c1818d2717b2263a6d8c8810be229cc46a8a7714de1c144ee80631062213c541860b101215bc6d8856b08de380453d847f08ce370c2af4e01990237ee6b688469acf1e046b34db1901215ac40f846f14de182c0448063108e27344e789af132e25d44ca8c8114f611fc35f86bb0dc6299c25b872314b629fc181872f1a4d220646a8a770e0a02a4052805f00c616ec54586030c9e22041b88b7715061d0441389bf135e25d46d88a87101215ac40f846f190229ec3718a5b07260e1c52b8dc914bd36c66d888809753295c2c38a6696ef21541bf8a8691031c1405480a500be018c301864f1516235453b89dd143616ec4408a8710aa20242b78a830ad61d042378827137e26e44dd89af139226f44ba89c7121e320453d847f16ee119c531855f07c602f44228421175200843c0830314b61b8c6f4c23f0d9d2dde40489dd1436018c23f846716ee157c05e8ba91009220646a8a77151616ec5378a170132276440789ab135a26f44d789bb139a33bc413882b186e297c3a6874b0e6e0fdc531805d14fe0cac44089b5111a211442384f90c2a020c3ce8a7b11f7202c5bf48d59bd2017c03186030c0a2a2c38285bb11f62a1c46a8e0714bd235654385bb0e0a38145458e010ffe20046d8880f135626c44de899713762354413882b0e5a0f6c5338a7b0e0a37ec704855901e21a9c52b81f7043a296c11a804704b138262af869d06bd37ee53d89dd143637ec35086a30ada11840fb821d042e296c0108235021209640238a569c0338145438a1b011215ac241843b0abe299c0788e009c0b02a4052864f1c0a1b6442b4e0799de26fc4d789ad1b62203a702ca8b150e02a4053885706fe203c4d589ad137a26bc4dd89cd104e1cb4701cc0f0fdd38062c38a5691f702a4052864f10aa202447d856e9bf7286c0448c950d4123ee5418dfb14c623ec6778dd114be29fc6ffc32b194123ee07f88fb150537f636d86ce9bf703fc61b88fb937e) (ReplayFast.packedGroup 6 0x3d0e0d5815a9e831ddc03884630d4d3cfe17582ef03e93cf612186d69e770a7476987249e733b4c3914f378e56275414f4f358a16141c2234f33808a01042b84f3195422a7472e8a929e5f140429a4f2d9542389c5464cfd8cba33f2795c7830e113ca60d581589e4f38e4792c7370d053c8e4cd89531e43195c3414eff9dfe2cdc39b8b289caf00c472b4f1f95b63c7656a858315213c6e56f832107693c662878627012206bc3db86bf0ae13c5e018802f06b93c5633b8f13865a2012788c7d10fba1c8a787c67510093c2e7858f0d9e1a16042c38a989e1b2bb42c28a929e172c84551858315ed3c2633886cc9e0f0cb440281e906b13c161ad8361065a088a028c0a300a13c0e1bd837d15193bfe3988741164d3bf658c85851535393658c85c11619334600f81f1096e1caa641c6750cee0082529c55f0312156a527c43d08ba28ca525cba3104e1d045644a4787d21d045138a43990620a251fc06d02b128ee018802f06c128de02280430dad28ce39189d50efd28be35389c983ca2722515c6690e4a1a8c0f889c8944f080c5e84a2386ba0d6c1648222943f12d425685a71437119c2ad4a1986360e1c50ac203067927e61bd842093bb12d422349d58e460b0439549c9857a08824dec32106f608d41b38c59084126de5a7866908c612dc39149b584022f224d7c3191dfd269e3388cd08043283401049a593ea26924d1ca15134526864fe89a0933f28444cf499b9412266a4cbc9f1132d26264f4898892c727844b1495b940a256a4a9ca0112a5253e4f2894e929b27b44a6494793f2251a4a2c9dd1289250e4ed8942807f00b401f403593ae00d2485c0231215025e16f8efc80a300b4028404d805a0132027c02d009d012e04d804a8093026c024404b806e012a024c0370091006600c8096802f005c04b4015802a025a010ca4b0041269651980209347294c01049a1947600824cfca4f0041266e5238020932f28bc0104989944e00824b1ca1f0041256e521802092a728fc010494f944600824a6ca2b0041251e51b8020928b286c010494394320082046c08d0041022e0458020808b011401040438086008201fc03f004100d601a802092172754010408f811e0082020c04100410176485805c801b242c00648e592162392041c95b010521ae4ad886a9267256c49948a192b62282443c989110d21b64c4886c90d3262443448b5934e22d2433c9a710cd230e4d388c2914f269c453489d934e227243fc9a710fd23764db88dc913726dc44d48bf936a22fa46dc9b511b5231e4da88c6914726d4451491d935e247244ac9af112925064de8e4c887326f421c493b937a253a481c9bd1205246e4e4891a922f27244a6419d922e06720bbc91702ed241e48b890689f7258c27d489392c6224a445c963111524e64b189529167265c45941e1932e07823fec9a50ff924de4d187fc923b267c3fe491b93361ff248cc9a10ff9150e4a28542917f25042a148b7928e150a45ac9430a8513ee49d84fa899f24dc26748b39272133a21cc9190871225648d84389127247421c41e1917e07820cec8b7033905de45a8176911722cc0bb4083912a020a443c89301050176445805c910b221402e486d910e0172006c86d001921ae435800c90d321a4006486790ce00325dcc67717713c0632b8bc497870ddc5e14e238e82388a611c6551845334600c8cd0971f00ec5c74e078032381a5a2c02f1689316e32e8c5a987f0cac61f4cd78ce6335a083c039020d2ed63378bb4860b027c18241bf813a06fa06fc02701bd082e014820a840f00a410342098052082211dc03b047511e601e847888b700ac22d445980561162291c0a10a45012e012804a8093009402445278142149a292c0a10a49037601380dc8833202420c4efd814e3bf272ac0a91ca932560228c9499a700cc6694ccf8066333a66dc04119b514d60548534890701142414469806611a2028c03f00a114de05485368a6302a42984533815214ca07ac02f01e903e601780f881ef00bc07b40fb805e03ea187c0a7061d0c4e0538312862b029c18a41c7814a071a0e5c0a50395013601f804c809f00fc0274bc1854e2f025d5c0451755043e020810e8493010c124424580860912232c03308c903f601780fc8623029c1884229806208a20e4c0a50391091e02182468497010c125446b806611aa233c03308cd11b6019846c844f00c411342238062088a112c0310449088601882209d4b00bc7524e3389a638ca208c03308213bfe3fc8323040e1a1277ec2bb06213bee0de838908453be60c586071def01bc20a4ef589021b5a5f0cdbb108926764de899d17c13bce3f685030fe93bc6259866f0f561c8a777c6e3103d3bb6374881e9dd710ec3694981932e2602774c6090c913b9e38b86a2998b202c6624ee58e3616da771c33d11e326bc4784ee19016201276fc21b0d4525f64de897c9dbb2a542c38ae89db73b2457e4ed9851a0bca76bc807103d3b560d583d29da71d643ad80709da32d8441c4ecf852a0f42766c4810a213b2e5838ec98b022ba2446c88d01053b1e16082a09d8b174c761c3fb10553b0616e83669d7f18444234ebd82e60cfa444c05d12b622224d6c9af06f226b44074ebb98aa203a75cc73110513ade2e08afa9cff39fc3e04eb59a9632ac6e84eb38dd23a42758c65515fd))) (q (q (ReplayFast.packedGroup 6 0x3ca27fdc2cd0bce38bc2b084e108ce01c421e8e36917f0b342ae8187081907860f088bf1ff32b1c5618f978aea2b0245fc1e1117e3e5c7fbcb2115fa3fd62bd8aec9fe71e843664f9783c222fc57e8b0b0a722ac47cb8f679632202440c86db0dca2c6c7b38b1e9fe3241c4e94f97956232d418d8a1911da23bc48d890f0caa2c6c63a8f969fdf2a642be8aec9f971b6c3728fc996361e2458f48bf83c222fc7e48fcb0c1615dc57d4fed871e0f9618d83e49fd70d042a7c7f70a9e1a1a7e5cfb1117d3f267e588470c162c547e48b0d1fd3202440c86db0dca2c3c62f8b129f932024304831b1f913e6e2908f9a9fcf14ec29e885e9fcb15d45754fcb93a621e44e68d7511e20c6c1ee838708423f2c7164e859d0a2a5245fcaad117e3f4e2bb8aba917f2abc55685bd0a7220243058a2113c60c6c1ee8847139a272c4e98d75123a240c49d8879076e0ed42ce8efb027e04f40ef843710c6229440e810706e20da20f0c1e1117e2c8c5588b0b16322b1c7f28fd316413f9618d8ab1101220741b88fe5163a28641ee8f5711da23bc4808bf7121e0edc1da88451cce166414087810eae246c32987249fcb0dc418d8ab10406195c6cc8fe391f2272c7f0c84706d23f7e3048fdd81fe319245fc8bf154e2b4c562860b108e27344e789d31aea37cc43c8fdd1fae2b427eec809103a0dc47288235159631d45608acf060627e41ed88390e5a349a7edcfb712823f662a088669faf0e546e34fcb849e0d9a45fc1e1117e3f2c1c78fd3161a3f563058dc69fa70e3c40789ab11de28627e8c75100ba26127e5cfcb161a2cac3058809108e20744e689d306e23f3e4788d7510f20f747e6c4211c5a093c7284fcb9eae0c6c304860b162a20247e4c81d18ca0dc407f8fc79a9a28627e0c583154922fe45f831b03c215145598aaf0c160f7442389cd1396274c4788d7518aa240c43c83b7076a3bec09d813f1f822aec7e2cf53101d3f061ee831b101220741b884211c5a0cfc1578ead03fa037c14588e1113d22fe0f088bf15662abc3058f451576202440e8fc1156a31d45558ab91f871cbc5a5c52116953f061b888090cae0c6c3c98843139a35d44b386b108de37342b848bf83c222fa7cecf8b166922fe18d88bf1f3a18243058b0d162a195c10188090ad6207423783711b3225cc4c88bfb161e31d45758b130e5e34227cecf9d1ed93efe53c8a4111053e7645f8f9d06ea080c32b831b1b313e765958847139e37cc5778f8b164a31d459485211f393ef62c18a9a917f0c6c2a2838f1f62182c58689f714da195c101880f135631ac47789410d0a1a1c19e834101661ce439d842f07ce22fc67a4f918406366663588ef0d0e36641a047b38196157a0f0c7b31f223ef459189fd14e62ac45858ac719aa184c30a8b1d16420e3c53889fb1472203c4d589b1135223bc0f08bf71636199c6978b1f0ece1b647d986a29f7b3e443d9860b1f772c547dcc58115d53ede33187958a7e25020f0c977063619744a085410a7e08bc35987951122219c14381f903c108be119822f16ad3ed61ee833e9f6707dc67c4f918f663e445588b21158e3ec61c78dc69f5f1e4c6374f918f663e447d6cb411f4f160457c4f919f222b447cfc58115813e467c88847139a31547cf8f8b15753e467d38847139a274c4788c5510f23e443338fad0716203a7d6c3dd15763e941c387671c5a07dc3514fab8d4a1a8416582209f5333642984fa787ba211c4e689d318aa21e47c886d91f3e3e9655d8f8516793e7e4078f99871e3d127c8cb33156a3e0e1c7880e87cb0f94537c1ff06791ece40488190db61ecc58b8b2315a62af459a860b1f151ece40488190db61b9472387b30c1215ac2378a6f0c1629cc58f8b1b19aa1e247358b1c94df29bc5898b0f0f1233545888e6b8cba39aa66ac75d19aa398c41b47b39012206436d86e50f662a9c5638acf15962b0442387891ef314844e78df31f351ece40488190db63e6418d8809103a0dc440c8e47108e27344e589cf13a623c44b389031be621e47c888d70f66398c66a8f831f3e1e4c7bc865d19fa1ac401d846f0ad615c40d7862709ce0f7419f8e2d076a0edc21081cf05a6108c04f80b3086606445ab4fa38a8214fc09e8b569f43160c5464f9f9f162ada7c1c6db0dca2cc455a8f83165e3e763c28f9b86061f227cccab11f162c6a7cbc3dd1ccd3e5659b852115e533563b9866910720b2415f86a70e4a1ca4230850919a93e4e4978cf49f071b6c3728f830a422cc27c8c809103a0dc440c8f8f8aba156c0658699067e0f6c4204f8d90f2274a7c5c84706ea08d46bb8e509f130bdc4414f878dca1a8a7c2c303070e10827c1c6db15e13e064e689cb13a623c448188791eff0cfc1db8efb0846058c05781911efb050c06f8f7b913a22ba7bcc65d0f26271a7bbc6670db6201c3664f7588c2111a7b9c6670d413dc627f85309edf04fc5b44f6d9396211a7b5c89d11093da65378019002a005c4a34f6787ba3d9618189bc9ec723fc1b34f61863625027afc8a711213d764238f5b9282272a7accba1088e138426f8836924f00344934f57988228627aac8ad16a93d4e1c18379154d28661ee8a189ea30a3c3934f4f8abe10ec2b84f4d9e66110c2b84f4b87c610827a4c29d1cf5146628f851911053d1e1c2838315193d1655885811555) (ReplayFast.packedGroup 6 0x422c1c3831b07d2423c42389cd139623c4613833f0aa62e8a847c31b07d206641db89051ecf23c45138f66a117421c5588589211e0e1c53889fb06360fa4848908b1089424618d83e90f221e643ce82db163e2c7458d83b50cde1b7c482890711e227147168a27105207dc6da8b18a11f2ac453889fb147216241c3908d86360fa48448c47211727344e588f1184e240c7d683e517460edc2ea907f115633d2844c31b07d2221c44688b121122e8c41485d50bae33d45f3c3e5055a2f9c4765089863626fc4dc88f1120241fc1db508795620c6c1f48b21071e403c58c9087135626a4613890317ee20a41da88450e5a1bfc140878120de1c9458e5087901e2c82842c31b07d2173c5d189b912022fdc1db83b5108a211c3088575155626fc2c483e906ea0b6c478831b1c5a0f9419f907f03f21524458891d11c2420e383828aa103036c1a14fd38c1e18447e985cf174626fc478858907d215dc5268a8516aa22b41ba907f86363eb419f80d30285229e32a8c5683c30eac0f088a714be2b4c83f8e71158541fe7cb8ac6a0fb201c36b507b8cae2b3283ccacf0f122b2a83bcacd0f0a2b3a83ac0ff1ba941ce7798530a0e320ec41c877316f541a632d865910c5229e0f083ab114e2c8c53990691ce22bf2834cab114e228e42c4906920d628647b3506f8cce19a4836cb1b0f262c72835c3dd063623b44808bf7076e0ed4422884703320b6c27c895d90de257430b50699fea2c8282fcf5f03360da245fcb1f0f0a2c72453c8bf114e417a833c5791549419629d853d10c5418e33486a2a0c307ac14f505f957a0dd455e831b0aee2d041ee905d14322cb440488190dca1b6c59f8f65166941764778fe2a0b723e44e58369108e306607f8c18914f22fc45381e0a0b30f7481950579236259434248a7914e41562bb9050a0a7026c04f825ca0a315d457b504f85ae0b7412a483da09e20f2825c3db02660eda824cc5512093d7e1b48ec11ebe041a821c4490d4d3f3e1ed883a9eab22bc458886711c238f681b828a914f40941ba9025114e3f3c18d83ab20864124304904b1eaa24144888e3d1076413e1ed9041876e40be09985b28c6318c42114e3da0821cb43c0831b075617ac2f683dd084238f4181904f141a40bc5bd504f98d231d4502504b8756410c3c0831b107220dc1ed8e5f0bda38b420688ed11de0b14480890f076e04cc8258781205d41363378724a05f3bec2108303205d412e3f8853109fa16e2824d0251f9e3d54823c9cd108d411622a868a9f9f3f3c10183ab108e1824821861120824112821c05f00c23874206883aa083410c820877316f639ba820d0431cde17b46349040a08b0eac41c88371cbe17b42068839058a20dc2f68e1d07b61824101878107564124477890f1df610848228303208e40ba824c839058a20dc2f68e1d07b607fc0fc82030f020c6c2c483ab1f5a0cfc06980d9208a411c81783030f0a1e44210890f12060edc1da8bd382862f4c145502f80ce40bc55050478dca1fb2822c067205e2a6a821ca010eba1d9c5048785141941065b0903996521e1459348a7914e21144e68f5591e233da453c845204a40e43078611139a23c47d682030b12229c4e9887907ba108c210809d06063d5451e87671491229e4e688f11f5a272c4818d750636162441c83db067e0edc06980d9028622bc453903f820e0da281ec57515dd40ee0cb8368a07340944218fcf939a3f3c4e950378a7640d6331891ca067036477d903198e60cfa817c8090ade15ac085810902b216e4282844109723ccc816cb61205719dc1498724a0530f74813c1b7084540962ba8aaa9f5b0c6c1f38f7181b60cfa7aac9d310f2272c48189cd11e20c6c1ee83b7076a0cfc21080af02860b4c7aa48bf83c23dc445f8faca047006400a8042a0430cfc0b283b6a03f202c2b7501d808e096a80dc70b09861c4280cc8ad11ba0a2c1dc80af0285405e46e8b549f03199c3aa8f80a02b19a43b086a6a027199c7c0c6d90d4522fe45f8f81160d40463a1851f0f813e06556838f146229a47c086110c1e203c4d589b311de240c43c900186360f74800500f8406225c716500d830e1572805c2030d15400e4e68fc791e20cfc7cec0cb0ab93dc60f08f71157a0dd47ce86091b0e319407f90031f8e2cb437286db20132cfc62f8b349f8f0dd418d8fc6a0070c6c6ea4f9d957a400c7ce8b2ca00f2cfc3c48b349eff274c43c89cb12062734478831b07ba3dfa7cecd870db63e72801cf5715793fee2c18af89ee30c6c2c488bf14d627d45568a6914623e0430486110c1e39bc2f58b7b196a3fec57f877307ba400c7b888451222243c4788903067e0edc1da80af02ca401616d888ea0070f7418d89cd1396274c478890310f2400619f83b708423bec21180af02c60bdc06f889d11213fee53589f51f0218247378b7b0bda17ac7fd8911139a3dc45b08c69160634bc5824f71901220e41ed82c5084221141818781160a1fc47b8856a9cdf20ec73788369ff7080c4fa8a6b12d223c471683db107220ec39685ed16c2377c5814f81863616241ee83871f02211a7bec0af1ef922fe1d585e7107622fc41b4e718bce20ec41b82cd1c5e39c47fd875d0ee201c40be81870b6e15847ffc5071c653ff67f883b69ff7179c41d8837059a38bc7388ffb030e01c45d085b7017e)) (q (ReplayFast.packedGroup 6 0x3e2e4e68c551f0642aa129c31b0756436486d90f921e62aec5a082531f162cca880c8db0515094e55d89cd11e2094c1ee83871eae38b459581f7212f1b6433387670d45094e84b8aa31576273c6f989cd125235d4478831b167a202c880805115ee14841b3836901fe15bc2b8846f0a1611fc31381a50252032c0728341133e07dc101824f04a619cc59587cb09221cb4821510186ea2aea875c5c321d543fe59c8657165543f61ee8efaa1e73d1487990daa1f316242a290db21f22aec87dc3871efd43e67a290f3939a31547c150db8636436c5588b21071e211c30490f3101615bc07f836916ca203a87bc785163d43d628e87330f8143ce86e8b1aa1e319dc40250efa1c61572876c3db1a3943ae09d859ea1d3438c2db50e7835616da86dd0db108d439644388bca1c705ec05f80f4a1b7292c18d83ab21b3436c55d90d91681438618d83dd1df60edc86fc903121d43663058b150c120dd486c88ed11de2d8c82d8367101608d459950db9496160486d8af8a1bb08d44078b651ca1436e2c0860b1e8a0e3c407860906360eac4d588ef15d643662f38e2f0ab615742d985af019605ec05f8159087a134c19f8093010a0f6c25c8b61107d3af618d8ebc9fef08d45984a4b94963fda802c31b067e0edc1da80d30332401286bc75d107d3af61f38ebca1ab133443250d396aa434646e828aa1971d743534d0186360f9c680505986364162855c57715593d9e4d889770d6d292e82a8eca83c30a04392400583c200145538ac71ece2b142e090c9215627344e58d75149542ae5638c1b15893d9e00281e1158e2a9c2c490cb1ece27344e58d75184e240c52585d30ba242aa867c3eb10520ab41da50ab864229744f388091b0e2074867837119ea0f8c1b488ab215639d2867c3eb10521d343a48ac90dca2b3a525cc271012361c40e83711ca208d45658c750db6292c5674f67800a07848658ac71ece43363158846936b1d344da4f67908e21147b38c27101232cc85e50cb800a432656890c79f3e2b1a5b3c23516ce203a7b3c82b104e0fac1f68f66a1830f8c68d50bd90124286190905a9fd3297c00a8019002e26227b3cac71012183c308872d14ba28944f387811ece2d54432874b0e8e1cf45648acf159a1b943348a2b945620127b3c7810f3a1e643c88acb159a2b3c33786df0e461fac66290a0800b00140f08fe906ea3d9a75bc5cf1d6d3d9e00281e11ece3fa655890bb155d3d9e002831b03c20fa47f48b0b1ece23b4604890117ee27141db88470b1e2e8a7b3d0bd1ece2bf418d83e9067e289c0658b19218226e45fb88451f96361a7b3cb0b0b8e2e8c7b389bea17b2c2c18d83e916423fdc4388ba3218a23b448090bca18b0fa418d90c3867e032c860cba3217f16ec2ae50bd97ee0edc2c78846a15341bc3514fe9800a078484c90bb13ee28d45368fb9162a3fa44768c0917ee271485488469fd342ec85e8a27161a42ec85889b917ee3fa285ec31b07d242ec4fb8a3514da2bec2e78ba3137224045fb83b5108a211c62382db0c22422285dc5c10c162e8c85cccab108d33262e78ba313722fdc2bb8cc9108d42ae0cb80b50285421611a86b6800b42142c481e1000a2ac41ba888f94e227ec51c831b07d242ac59090b7137e26e4478890117ee0cfc1db8845108e311c0b280af2122066444750b786360fa45d18829099a2f9c856816902e60edc85ac33f11e22412856c5d910da2552855c87107d229c44fd831b174620a48558173112f225c19f50ab899a17644ab805d112e0f92002d0850b12078400290ad215542be00b894ea15b0dc47a98c97157542ae4f18a5906360fa484c90ab108e27344e588f1184e240c716833f17460edc1da82a903a202bc2e88885111221b446188e3116208240a18d1500fa0a2a855d0991442296418d83e90c22183c85789bf137223c44808bf7067e0edc1da8845015e4012002c375000922d600b899e800b42b42c4831b07d2426481d90b1137e26e4478890117ee235c71683e5067e289c1db83b5108a211c0fc80af05b618440a188af1162227447080df05161e4c383891d116a00148558a7514f242ce36d8d86a1630c6c1f48ba30b7642bc80188469a9b04646a688d6a1330c6c1f49020a077162418d83e92162162418d83e91746174484c90af108e27344e588f11aea240c46b83b72076423a858c9bf137223c44808bf711ae38b41f2833f076e0ed4422884703f202bc16d8611028622bc458889d11c2037c1458707123a22d400290ab0b0a2a12857c62b174542b67658fe386ea0c6c1f48fe320433b144df89b911e224048104fe394d227cc2c4831b07d23f8c42389cd139623c46ba8c2712060da45d183b7032e17448474fe3946229a44f98589063642a46138fe2a157183c308831b07d242a44df89b911e224045fb833f076e0ed442280cf200942a6307861106360fa45d188290ba22f9c432888916aa260c8548845139a272c4788903211e0eda854c31b07d21e6416d8791076a1d3c48288f1144d2f9e18d8be69ed73dac06f50a796a220a2852c7931665428e380828aa14312b4298509f89a214c284ec0cb0aba28c284dc55d160d4266542858114c9425e0888f0aa12b38b41f281f916d1424e230855aa11f0c6c1f2833f10da02bc4588142a117001c0058542a10b07848428ab1210e) (ReplayFast.packedGroup 6 0x2dc488791131596202440f86e504a22b225b8ca8f0b76157407780e50ab6297c4f48ac70f02443c8898acb0f262b345a789890cee1c94391829316e1444e40391118dbe207a887c371221b18d4211510b87264302128c65517d61acc1278251084134063c882f91a0144262e88747104d441e2e983ed1055001600283151046216a882c0ff06dd440e1f590ef8e9220a2695cc7b0e8234ac5e4431584a62b1c553800507562b4c73b884f159e0c0c87786090c162b145608521062a34066fa8844862b213c56788090f021e143c48acd159619bc6808805096612d42c18a8f082e15bc062810b13123fa40f881ed05e61c941638314a1df2a9c563837b21dd43ee2dd8d44a1f30ca41db50ef908e274c43c89cf1be62a9c1818a5d144a279c210842707c20f7c0db8ac10a42349c3e4872d0f021e443c287890f1e2b345658b550cde1c9443289c90e862b24873c6db0d4543961c981bd084d438611a8e509cef094c5688ac70b0239da854c55b212310f482cc4d308cd39de1298ac09243248443282011ced410e87185609ccf07dc8214e21819615825c5c0ad020d22660fb8b8a911f179c2ae4253863600141298899147227ec5388ab11cce2c8c1f490e7070e223c57e8e21108e311c422909121c241644df89b9138a23c448088791f5a0edc211819920d743940df505993f629c47108845070e0fa451c8ba31052171c396906b14322f4458c81f70dca42a2710c38707d20c6c4e689cb13a623c4613890310f23eb45d183b70846171c2ea8191211d223e1c383e90a8a4164304888f18ca42d47105059870e0fa418d9059108d439e44c800504a6399c42d50e187d20c6c1c6909911da302448089c5076e2e8c0cc85c7211142ee45888e30cd22dac39484ad216207dc1a180d30a9a050c48e807d2147077c85150b5863616ec2c7855d076e032c85a500591e20cfa733cab114e228e418d884f163e0f741c38e671222243c48688f112062fdc1f28e2d076e0ed44238f7d988e21140fc819905b637365aa878521a122667be900511320fa4129831b21763734423860918ca03fc1b983691c362d8c317890d084537362a28dcc9fc7309c47c4f7d9132094c7be831b1fc6173c5d18c2710120dd482d4fe3a1763f8c57d50b188ca1a9a84cc38d19d941762bc8a689efb22641f4831b0a8a4174305861121c20dd484c90b1137e26e44788901067e3df41db50e1871a42c41c690db938a21e4860505d908e272c613905c9c271e6c23a8e131919430e477905aa17f309c82d507f804e00a41a1505d86ea42c2826c2810f021e4414588e3111229f48268a788a33028428c5059939a272c4788c27218540b606590bea0331b6c7484b438b062bd244ccb43113240168128aac9eff0e2482c4f55825a04bc0c081c89133094c5a18abd07562264304860b155e179c63285b30aba069c06190e301de056244cc545168628844f18847139a272c4e988f110f243f47aa8aaf06360f7448183b7027e04ec1da83731af638b419f82d903ae0aa444c4f558a8a16246e6c3731efd2d0e129800516863734584857515f1373618d884f1b9a3d541ee838706061084488890f121a23c44818bf7067e38b41f283b7108e2114623816503f2066430587910f0a28d4536901916a93d5618d8b05162629245058a81205a182c29c85bd07ba272c7ab8941120624ec5948653076a33942ce8281166e124c3ae87289b9b16246e689cd1396274c48188791f0a23c418d8b051492282c1ee83872052108419f8e2d076e0ed41f282f7015e07e47aa907e9b9b162418d8dcd108e18441ee83870606211421087910f0a244448788f112060f9419f8e2d076e0ed4057816503f22f4a6e6c58906362c145248a8107ba0e1c4238845188e202482d88ef12063eb48024d018e4620c42d74b43863615145a18d0114a2284c58b860b07ba0e1c42389cd1396274c478890310f238b419f83e5076a0edc87e842103f204ec09f82f7113134062a28253000a213c6808dcd139a272c4e988f110f241747c2c3dd1f09421e32a891ca0bb240c18d8b131492282c1ee83870846108419f8e2d076e0ed41f281bb05ee02bc0fc889981be226446d885f1f6e0a2a6e6c00504a6213c18d902d07ba0e1c1818847084218244888c651aea3732816cc1b1625340600282531a0240064e9887921f934061c6884f0636211c4228c470c16184451a8a6d16260f7487e90e10f22244444388f11162340419f80cf02852d0e12985450b122d0c87d8a8914a2151418d8847188e1824308880918ca03fc1ba836920b641745b18903121a40025a1c5890a8a2d0c87d8844968716242a283ab0f0243ec2f38e2f108e18242d785b30aba156c269843d21c603bc0728b4302b20184049808b205a38ca82ac55d21c616ca81dc50509713f4e87785b69d97439c2d74cc9960e415459042539d962aec129837519913ee63aa86a09f33227406f4cc996420fa418d8fb9160e33242e78ba3137224045fb83b7076a21147cc88469f732c8455d903b21762c52765c2531d96421a7ccc2db1fa53b2e7cc8f450aee3b2c12990db1396309c5d185c11f71436e7a285771d96094c423860b1f733ee481dd0990a8a40ea129d0db139a31541298ab11f062c82879c6a71f1727243944253a1b6094c7c590d9a0a22c1a855c5771611)))) (q (q (q (ReplayFast.packedGroup 6 0x34c0cc82db1122020c43388e31c792f9e1f4831b174620a42ea85d717ce22244328983202e1d3c51388ed12022fdc1da83b7108a311c0cc82db16a9405e18d8fcd11e240dc19f80d321293f3648289cd1f993f6e1ba8b051502282c52483e9063618a47ed89bf137223c44808bf717a20cfc1f283b5076e211462381f9019602bc0cc82db1122020c433913d11c62c4c145859920693f6e5828a8114160fa45d190b5216d26f685e89bc9b9b1d043e549bd87d20c6c3148a4914162a0442389cd1396309c4818ba31052433c1da83b706ea05a426688891306221447883e90636289c5e8833f0e9e07e4057870110ce3f6c81b90ac85f3094400282f906ea26f480b8a85149a283c1f4831b20be184c30a907f137e26e4478890117ee2f441f283b5224e21140fc8dcca0ff185430983e906362e8c881858f0b9617341db8865120e2d544e99126a0bf26f480b8a85149a283c1f4831b162a417c4df89b911e2413419f8b07019644f282fc9bd202e2a145268a0f07d20c6c3148ba3105242dc3a385d7209a23b482f819903360edc70a8904a0bf0fa418d908d211e3ff4893504d87d20c6c4808bf7076e449c6238199211140fe3a087c0a02f0fa418d838f101e26ac4d48c2711de240c5fb8ba31052440c83f833d1d7a1cb43a3873103f20ed4422878920993f361da86ff108926f659e838f1502282c52483e9063618a44de88ed181224045fb89c5076a0edc4228ba305b606642c7908d216d26f659e838f07d22a04524831b067e032c4de8b05071e314c1f4838f06360cfc0699099108a311c7e68ba3137e35d482f4fcd871e3ec618d83e91a03154c19f49bd871e26f217cc25107d20c6c00286291f62211c4e689cb18ba23c462a8c2712062e8c4149103076a0edc3a3873106ea05a418d83e920fe2f4419f880f03f22a144328cf510da24f446d889f051601f404082f91a020b64847852304b6171c0238f7c9f1f241c4e24f7d827e04ec06f487790ee12424dec55d0b7621c45d14251800a09444de8abd15723df430488511442296418d86290756451c1ee8373155e184c30a8f8f155a14e47e688ed11de24045fb891b121e0ed4893884503be10845aa8785060243427e6c3dd1442296418d833f1f5a03640698fcd1aea3d7c1b48845020e274c4548879110e0bec2104fcd92222734211912720d533b61c48cec9efb0f7418d88471396240c1db89d310f227346ba88f10c520dcc19f8423019605940578191222a2ab406c81bf1172228c81f4b7190a217c42b186510c96140426c8532937b094418d80051f9a26f45288a89167e0f741c38f7c937b26f442886090756451c65a8b7111de243c73b4f8f90a217c488a8c651f1e04843254f8f90a217c488a8c650c9602f40c080f496e3214418d91490c2618547c7901716e20f7450c8e77067e426451e8a75122224340698d7517ee3d7c422501786360f7419f80cb22293e3e30a861307ca214418d90b31f1e452c29c83dd1cee38b4488890f121a07e448e890317ee0ed489388450e0e1e241458a4114f2405a8a5cb011cee1e245ed890c9f1f0c6c4288f8f1b0d452618a8e77216624344b58b0e937b0e1c1ee8a8114922144304831b0756451c58986130c2a26f447688ef12022fdc48783b5076e2114210859905b60bf448d8b550e0e077c86849bd90a2202440c838707ba2a045058a4906362864716833f165207e48598f8f16622c1429c80d3137a08d417b8e5116aa23e4431865f1281451e2f0864b106e20ec0c19145859a10328a1d0c3068145062ae855f0bde44fe21d8466a27b17742ae513b8c12319289ccf5b108944de0c1864b0ca2140429950bd870e42f27c7c5f11f1d3f361ee8387108e27344e988f11aea21e47e650d38bde119a6f0c2031bc141264218d4b0f122cba128c31b04a22af452c8a2115762ae47a983dd18a6211c8938845188e1e043c28789156e2ad433790d315661d743928281076a412440750d387ba0c6c40789ab11de240c67c83b5076e07f4102819921a544d6310861f204544ce6869131925a352a128c387063609427becf7d1ced24665c18918a25f2bbc896c57b15fd44ae050809f0f9144a6579857b1605449e3c8884498571dc46155125a0a6080c53a512383021942890c9690d09447e2bd8aeea233161c54f47058e0a446288ec02f006627d42f885628e0b029405487050ca1446e2bd8b049f633ec459e5119814a02a4327511799022c0288ac5f10ab9443e2d2859d027e04ec2e28b68a1030c6c1f3908096db2db467a4fa588ae1d0c80542519f4a443c88a8a4d150a094288ac80f136621e473b510f870e0c6c59e8a4914162a041ee880f135626a4477890317ee0f9467c833f076e0ed4623884503f20664057816505b6020c4438b5510c6238c458828b1f6e050a7d2c3871f4a42f673b8fd79f1a211a7d2cfd71679094612883dd1efb2444487890d11e2240c5fb83e51c5a0edc7be83b49cef0f747324b7194322bfa18aca19161909461ee8fa4800b0eac1298aa7158e0c5473b800504a218243058ac5217a30dc6138b70a17b20242dd85cf15861574632855b0ad602f482a810b01de048c0ac91130b62141464a4b7186f642f2128c3e3158e2a9c42389cd1396274c4b48967184e21e461b88290b76173c2e0872d15862b14885855b0892) (ReplayFast.packedGroup 6 0x123e4f88e4713ea11540078011002628544d183171966123c50691950dbe1bac1ed895b129e20e432a82030eae2fac50489650f2608d48ae4cb3900232ca247c9f11c8e27d400780110026123c8cd88011c6b0e8440e448f8f7627c472389f50cf6003c0088013142a268c18b894f0de2080c1818e3512de31ac46c8c091322097419e83db10721cb42474e3588aa0cdc401806700ca004c0088069001e402c6f0872d133620dc41c840d07861c9439487ab096e17848cb4a15802600440078997142a391c4fa919f140238d48cb80130022003c42a80211a561d045ae8a05137e1b8c8aa894e9c6b200440e83f31c8e27d48cf8a0108aa0dcc50a831700260044007918500421d048ce86e3129e080c71a900aa33b467c50a919d0de1467e50a8e471006004c0088069001e00c485886db0dd21b94396895b233e00828d0c0930905467e0098011001e253c1f983031caf1e247404a15900232b440089f1142a23cc5c18e5713ca207c8cece4713ea004c008800f0742466e2be89629caf200c72b8a011c8e27d44f884551002004c008800f049a080c8058beb0e5a1d0439b8a05141a266c3d087250d9e0b9c1224a159006395c5008e4713ea200418b80130022003c8cd80d913c2207c1d0894f07e628528cdc31723330fcc19f51978aea27f2521ca43067d465637291851401464e18189f8a323080c1819149122210828c7c39f13c14636400881ca31704c409681a1039146266958020a30f1d0401051858026004400786df0dd6256c4a788a713e120be4c88c27105d460e22b844f16d1460639687410d4e28028bfc91b137145f60e4819f22f216ca8bdc5070b6d45e60d281c89bbf08146ef51778ec21d7c038517581e20d6a8b9c3db06bd45c6204840b00e132f641c88370d46062c65e516d880a101c8b6516fa2ce0da28b6ce6300e2138441b4e719ce2179c41d8837080a101c2708070a2d7053c2db5169937e20a28b3c94111f1459640083d307b20afc20a516387a60afc1ec516187c63d928afc7c117e2203a8aecbcd0d65456e16c81d7051145666d983d705d23b1a8abc21d0d4545561f98387040645228a9c80501820cc40224e178632385c5ae51518cae1e14341914f9aa6453663589909243148c490893ca2970fdc0dc8428a29325a447891478d0a43463fc833c830717c441b883b059a060c03884dd16e3191c32881a5038d060e0c1818716e1431625f8458a17b246434150bb94e6005c00a89a09fe719bc7f950b787f242d63a68828a133196c18e89409a571e2442287890caa1d044e689cb139e25a44b38c271be62f243418c8518f634ac413882922560ad40e784c902ea22244628b5d040d42562dd855aa11f25c43e1508d834e043a844c6710ce6266a840c0cf063e0cfa83fc3f3071223c44b48345067a035406787f9063a1a14343874b0e9a112c5b44c398aba157c0c58c3896df19745b7505f8d361a742724f3790063cda826c5f10c8d40d600b80190081405e3098c8ca01f15f457b4fdb871e403a7d8c7a10d9d3df661388ef218939de2b8850b192938f62868c949b6b11242ad4d4d88c63762680c61310852f9e2248e20948f14e42cf4a2b817a03d217cc853107509462f885dd162d01ee0028251000601ec55c41d587ca0ed203dca2113c629641f4831b00f6075455d8a2b108e449c4228c470f021e143c48ab7156a0be44df89b911e224041da83b70332221c0418b551162238c1f28bd1068642041b880d3028614e448e906920322aca515c54513c629641f4831b139a272c4788c2712062e8c4149103076a0edc2e385d50bae1cb43a0873105022abc4368889156642ec55b41d580f6077c51581d5137d28ae51089e314b20fa418d8ba3220617542eb8865145623c47a98d00945724144e683b7224e311c0cc8b5483bf211c4e681d598aa3f1203dca2113c629641f4831b0c52075455d81df00f6272c8938845188e1e043c28789156e2ad417c89bf137223c448083b5076e06644438083113e238c1f28bd1068602bc0b289bd8712037a1f2c1d105520a2a17cc8070cde0fa4414872d0e822acc36d8a2a83bf278c52c83e90636211c4e689cb11e2309c4818ba31052440c1da83b702d21d1c3a090ad10da22242c9889f118a24740ef820917a20d0c08f8f7c83ab28844f18a590c520754423807b03f326ac7e241d587d20c6c4e689cb11e2309c4818ba31052440c1da83b70e8e1d040b4886d111242b444f88c50b2624740ef8209067a0d0c1c88f7c81030754104400384a2001417c89bd17ce0dd4001407b87d20c6c6138903174620a4881907f076e1d1c0b490ac8007291c1f28d4d07d20c6c03d81f907ca353400188ed0101000e5d185d72206175444488e307d220a439885c7063624045fb904d076a449c001828a81030f947d88ba280f701fc03d80810c2642321f2cd4d148e0f926a6c80d06363532523ca4707d229d471e8a790db639dc488890f0cce23c46138bd1105207dc6da4e3d8f122f8489543e587d20c6c3148e3d1fb607e64df89b911e235d44808bf717a20f941da83b7224e21140fc81990f0a0a2c471808300720da27edc3e9174642dc83f90b5146138f63098c47195642da5f3c9bd1502282c5248fdb06ea0fa418d8be7137e26e4478890117ee2f4419f83e5076a0edc4228c4703f2)) (q (ReplayFast.packedGroup 6 0x3e0078011002600b44f480330642253450689a300d2019c0178031004627f41ae835f233e0f6c41589bf138a315443c880f084628440de918e8047003c0088013005a27a40198321129a28344d18067005e00c41ae835f07b6008c010806509ee20a2032c069005a27a44df89c518aa21e4407842114220c0c1ce89e4804700b44f48067005e00c41af83db001e004400980330642253450689a306460c943fc806913b6275c0118065105626fc4dc89c512ce31545fb8879101e311c42288470846108450882d7032a215463a8a0516aa256c43186b508e627c2032c02d13d2019c017803106be0f6c1ae800f0022004c0198321129a28344d185bb1c5e27d42e389471e2e28441cf88550c32004c007801106422534032864b038e41960aa85b29e2f003c0088013005a27a40198321129a28344d185bb1c5e27d42ea85d700d2276c4eb8023101e26ac4d489b3184e2fdc43c8829108a311c423842308420b5c0ca82b311052836033802f00622806201835e89ef1cc43a09181133619a45004033806601a601689e900ce0dc478b4033805a27a4033802f00260044007803122aa23e447e8d7511fe31ac4a48977122226cc4078a1106ba0d7c1ce839f07b6253c4b1842308420bdc18182fd036a06f40dc8a0d13fa281442a8c7512b600cc500865500d2276c4eb80230d6a1acc27b8b5510ca115c5f5868303f61334832811d0aad00ce01980310dca47328aac0130022003c8aa891118aa4574407899ea2bb00b44f48067005e004c008800f006245741ae519d8b8e20aa8b9c84f18e945561b4802d13d2019c017803106be0f6c8ce4a05805a27a4033802f00260044007803106ba0d7c1ce83db129e108411a8303140a28347e7c85518e9391e8b9842294df14843e44a1587de29ba4f0c3ef067a190e15784208a9f173c5d1402da2aa2784321854f02160194016802f025245e42b786431c8e27d44fe80130022003c4048a1498a321e4628454f802600440078069001e00440098fcf1346190c4fe8065039245544f0831906e600bc016812901fe0da447c8d75139a211c42286090a9e28562bb899e8a9f31ac321915513c2285418c8067002600440078809074220142b5894f0ca611bc4a091e7133632843378a0112b6080c2a78bcea3cf20243c98785140a283442791e6a30b230c104511d89ea1ac2321c00f0022004c32189a31f9f0fcc8aa89e106320dcc4ed89d7005e00b47e7836901fe04a40d98423122224344788bf7067e211462391c520eb02b47af4fcf87e6276c4eb802311f235d461388ef122227345ae8cef067a476c2118847108a311c15b84cd02de0b5c0ca88828c8745544f0831906e600bc016911d0c123f3c321884720ea04a27b1c7fd046a3d8a7e7d11d0c1245544f0831906e600bc0168847139a274c6ba887906d203fc09481b30c7e3f3c211511d801e004c008831906e644744288853133e008440789a917ee2d8c1b480ff00260044007856f1016317c4ad511da2aa2784007801300220c641b9802f005a4474404880b133e256c40789b1135226cc4bb8bf716c621e46828369133603fc094856d036611bc21183db10722f943ab8a011902008288ed15513c24474007801300220c641b9856f01fe0da447e89770ad611bc8f3895b230a019c0098011001e20741d08805129e194c68c51e780ce27c42bd8a1110321aec40251e5919608ea8f1cd0f06d14786178841aa3bf0fcc18c8373139a274c8eec8f11aea21e419e8367049e476e1f984209ee30fc47b84cfb86e633ea8ecc847188e25728ebc3f301b2173c8e751d58b76386a8e9c6eb0745474640e88190dd20e8a8e7c33f11e226fc67751cd8d4a472e3ff8818a393091436b51c78f2e22328e2c3692387066c42351c18e96402c8dfc4c9104d46f60578140a3770fe487751b982060da28cfd19f13f946de33486a6921321b448451b58baa209a8d9c42d093946c62418572987708d41c18c3b101d46be1b88276983b1e0c32e8c1ca33b467421151ad884e05b42104c878f1e321a8d5c1fd20c946a617d8ec10f85460601980312301469e2c08996a34b3b0442251a385361c928cfc0130022003c2dd85cf1c5e26928cec1b301fe00bc0168117025227828cdc5550681019e0098011001e01a40098011001e019c8c2c99f1a8315ec4cb4a3b840627b66a0880e891f06c40d583d480d3391c4d2406780d227a419591851476123c4f6806700ca213c20949eda30a4632247c06913d2461451d832b1002019c0328413091e30144fe448f80d246140098011001e008472389f5062e275c01189ed13ca123c37186e912b628044f886550f12115429088451b7a27343a2896912ce24743438e99232f3f9c460820693db01a44f4918514760cac4f683db1c8e27d418b89db13ae0dec18184211222243c4868d7512062fdc1b483b7108a311c75f80b50af23d7a8cac6d30f5209128c2c06913d2004c008800f22bb0e7c4b191559c8e27d42be89f080d301a44f84a1580ca00bc016918a80d3391c4fa800f0022004c50a89a300d221448cb4a098cb2196c42f448f80ce00b4018827b04fe0b841884069900220640078011002628544d18e47100601a4018848f140242c436d86e90dca1d74396895b129e0084504865d0f06423e1818235211e1aca659cdf30f85) (ReplayFast.packedGroup 6 0x4a1e1fb92858bae20aa93fc0a51c3a02a43248609108e272c49d8c2724fd4a0e8ef8846a5030294051805f026204bc05e80faa4ff029470e80a90c9218244408a8b010e0214044861908363da42e3919d19de30dc52383db14be298c0998db2a4fb0dfc1b64e7185f639c293dc6a10d4e09bc37a52798b3a209c249872d0e4549de36d881aa4eb085c1af52738f3a2112627c0470726313a706c22f0b6620141958e0ca4e3031c7068331128949be1f18828a4db0fd421044ed89da13e43e0488181520294440870510a22a1c774cee924cd49ae25a85aea4d302a405286190c9122062f08880a4cf36c4423526586ba02f472d52638886120a930c2b30841497e39687bf107e0f6c2104e0f8bce22026b1c1b5084508be1178a871ac6383a92ec15707ad496e39b8684a0671d2c4134e8f8b96209a707ca67045e2a1c031857b0b0e29ac52b855b0aba039421f92510cda2512674c74119d1360e2e38826845f3874031822f14d6156c21f84671c3a08bc535855b087e15743ff80890cce19b42418945017a15c26b9c03108452fee313856e845f360c1178a8310aa35ca117c22f14ee194c5fd8a671d1e29cc70792529d1f08bc53b8bfb14ce194c22a868312ca2fdc70e80a9014a19243048e0f10852fee1178a771b06387439687410e5e2a2c53f8851107e19bc33b867514e60f6c53d89451c1e2fec6a2cc6119012fee3ff846f0ad615c4304810914ae0df40de8d39109508be3348a7f0cce29ec3358d830ffe02a40538087011208bc541884f0dca215454587b90fde29cc3c9872d0b9e209c24189b917ee3a3a117c66d0cd6251403180890cd212e453f8e1d015202940438085045e2a2c3988bfb14e619243048d4b1396309c41388290b8e0f8c7b48a631a27055c2db4bfb8cd229fc1178a8b0cce29ec92a8a66845f1ffc6c18d13103e21445398bfb14b608bc5334bfb86e219b43338e1d014e028c043808501120e741d0824b1fd2295c18c827920661a546a2422f8a42199c53d866914fe1e0c336866b128a02ac3298a170132276418187c91326263c4b38bf717f61acc6a5847308ea18441174d138cce29ec3348a7f0f06194c3748a6714b6344c545885114e6496618185210f92264c92bc9671ac1344e3748a5b0d22205c3338a7b0cd229fc3c188030e620c0c0338e811a26297a6c1ce1d0ffe20643828a731b06199c33486e50d1a1a3c53d8a7f150620dc533855b151629ac92ace5d0b9e26446138dd0a4a7148422a87c1229a1a0a6c1c70514e6387403192510ab6360a67fcc6119fd33ae2e78ceaa4a310fc233524f887e47d236ac7ff0da949362d78f68a49703c42ae52498ebe117c391850d088d482636e9208a48f100c922c32b07a1490e3978708a0b32d3c82c52419c322b8291fc18919a6007407b50df864227e486f83b4a47b0a743944e7b86ba0d640c38e7aa4770cac1ac923987fe10040385237865a19b41ae83590d461a940c384e11cf70b340384b738cee1c541658b731cf548d63718c00a467209c415874707da33d2918c80107a60f640c582bf00e148be0a7818c927324e44e8522d8e5e33c2915c66d0d4d48a631281530b65489e271818b00e13f6629f8fd8a44b0cac8ba5223a43e17dc7308c692443101441c521f907620dc2038c68a43b2d84205883aa437158434f835ea43325a447890d10d0d485e370921584821b3a909c74b1a4548460d7810e8c6318c4315882a8c63271443c8630a41f0cb4906c32f2195482e4228c47128e0b5c5aa4f37865e19bc400832d146e0cac79b84d7087a110436686d7048a378c904c6e10efd481e01580290d154816009832310cd480e02e89850e9d34364078b991a19480607580f302b545ee8bd85b2a3ff295c00b8019002a258a8fec31923f70dcc1b351f9954e2b2c5678f65157d39c61808882801f003c738516d801e45b28b8c00f22e144d60079134a06b003c81a4c2b801e30aa8bbc00f22ed3b460078ed0997b003c65e4c39801e30e28a9c00f22a5060e00781829cdf003c7375071801e41c2811c00f20453d060078f4099ab003c66a4f3b801e3cea7a4c00f1e910236007808c9e73003c79c408b801e022a020c00f0081023e007808e8087003c0214045801e011251bc00f146d3d360078f4c9cc7003c7314777801e1dda730c00f1cc139ee0078e7a9da7003c7694e5b801e396a634c00f18d12dee0078b7a977b003c5de4b7d801e2df2038c00f00e12dd60078b7496c3003c5b04b79801e2de28fbc18b02fe0f528fac4e108cd47ce2338560a3e3135c25c51ef89a612da8f6c17d02b147ae2f891e990a620da8d3d1a71341479e15e829ea2bb003c8ae51cd934226942ba8996a33f1dbc41c518f82fe056a5cbc37906322e5c4075181934a15dc4d0515d8f021e2451b895aa2ab0d6c1af839d0445432e4008f33801e3cca78bc80b0dad2da610081fb16d138be0fe831d0681284633787ad234528363a683f5105128164df8b5c93fb0fbc102834493eb18942b741778b7633ba06bc1b901ae05da4f8c615108d27a622586590d0d149e638852693cb1e0439249db8b5e275e2878722928f065442344f785c60c42034c72d16b9019e18183f31d0101962108033905200c6613890e805f07640e7833c805b0b5421040238cd2432a009c3250a7a2502008c0ad16d1))) (q (q (ReplayFast.packedGroup 6 0x29cc0438085011218243058f69132a16ca50dc2b3057210a250bc2b10609276643e804a932b12d490048998caa1aca051c395101d026644c8a5b06f6028c0528a7b013237dc543462f8e8a33d2052c655046a31843594099813245cc54180a31132296c08b8a73060602944898df31a621f22052c89914b60c0c05180991c3a0dec21083db107e1cb46b540a38132226452d837b0146273462a880f150e18bc0528a7a8c5f1e24541884f1329029604c811714e6226452d837b0146273462a880f150e274c43c89cf1be61e0470e8d8915060c0c92f89d8814738740438085022e29cc117808918363da40518a7b014a195c4238a7f0c12202c2d785b3096a49c440240a5814629ec04c87811c3a18bc6c48a830f0a29fc05280991b12201c70e889914b6021c042822f01123fa403d820314c6285c3928da3107d285e52d8d8915060c0c08b8a730e5a1a14635899113b3349c533462f950e226452d837b013238740438085011202947f48203147643b45cb40a5810a021c044811714e6306c7b488470c12202c70640a3810a021c044811714e6306c7b480990f02226452d837b083608bc3c48793046a2a0c53f89950eae213c3918725150e12d4407920113522d8c8fe8e5114be30fc53140999132296c1bd811714e602a40538087010a0224545862f14361d0439b8a8314fe49fc3f787f110b2387436f8811102e29ec5338655046a33fc3cd879d0132273460d88471ed218242d790610ad5026650b80a5014602644ec8d7512ce0d9c1b686b506460c9407f8473025e219c52b8103112133fe36f8cff14f5286e3178a8b1132296c043808508364a0452f8a1b14fe195c6b38a831ade21144e58c2712fa20a438583db07c60a049228a629adf045c05480a70f021e4c3f787f114f61b7c42c4d678f0a35aa50dc085010e022408b8a73151628147b4862f1132296c1bd822f14362a0c70e8d6b0f02359c39284b5240249a418189cb139e274c6138df310f2209c7138637084d35ae5f08d52943702140438089022e29cc5458a051ed2226452d928114be18bc11780a9014e49fc3f787f10e46216425a88111bf118be545889914b60dec08b8a730cf6285c04c806113b2018c396877f0efa286c543880f135626a44d98c2717ee21e441388291d7e211c62381750ba218bc1fa8f89084d286e44c8a5b0e5a4a0452f811714e649fc0428087011228147b4867b0152029c0318e1d1ad61fcc36f8a7b14ce19546758a6b1ade286a940c37b04060c641f98dbf16b935ae04280870112045c539872d140a35ac7b4527f8f021e844228a7b139a195492b4d6b8f9e35ac6b7ce1d045e017c00e84b50b5e1cac2db8f29079e2d126b5c22f1a2e2d164048804913319ec11780a9014e028c043806100c62d145418d6f0f0235ac54386eb0fe61fbc427872d0efa2a2c44c8a5f073a09f493f824b1e6e2eca502c5c1195e306a44cc899140949fe05380a304fe078c13e4d6b822e29cc5a28a831ade1e041bf880f13522fdc5b189ab18d6285c04c89d91c3a35ac53d86550f361e743c98a7f14ce49fc54592131d7e211c446863107ea0fdc67a527f810a021c044811714e6306c7b4822f0eae1c8c39284b5240249a660985b2a403021402f920100360a740ac5201810e01844a28157053d418622084829ad708bc40586e10d9e08ac6b583669adf35bc6f58a869adf35bc4224ee98eae20da6b7cb4515061bac4e688091132300452f48999aea23c470e80a701460dcc18c91fd1ade08ac5358279113215726e9c6eb180136962ba8a6a9adf35d447880a701460dcc18c91fd045609e413e81f7074235c452b4b45968a35bc6f592009adf1e244058a7a968b2d14668ca87022e36925a2c7bb022e29cc33d822f014e0294051808700c2022470e8b4514d6334452b83a102624a0465c8c0110b61b8c5338a7b0f6e1e2432a92530e5a1cbc53f8725107e0d5c201906104ed334633d8b451ade29aa5a2ce1d014e028c043806100c6156c2ae8467003e10ec2b88dc31ba6207c11386e3049609da08bc11714cd22060b784228e0b032c19f80f114bd045e08b8cd1150d045e4408a8b0e0a298c1f18e1d24fe29ac05480a50c9218242ae8847064227344e988f11aea21e45a2926906d2045c2114b45810e0214030808900c62d14774520190122a1a382d27f14d6021c042808924022a1c382837d14ae3724774c3731fd11c160528e1d015249fc5359201150e1924304888115161c140438085011215740658843139a23c47748809045e4a361958804a4d30224043808524fe29ac52b8dc91fd238742ae83191d5148064408a8b0e0a387493f8a6b01520294043808501120dfc324860910862734478858714ae157406580f11dd33fa4679c3f3136f0c6419f47058e0a26dc53f8cd1150e21546794cd19c3a02a40528ee896ef182493349b78e0a33445bb8cd10e0a21545438881151649fc5358e1d010e021440789ab184e26dc3968b5d1052297c1ed832b0aba106c934920107a526de3c089b7045e1c8c82c8e1d24fe156c53549b799a249fc53587811c3a02243aa9269136e156a668ca830f021c14440878910ae29ec40380a51c3a02a4324822f0c323344402528b8b9a172c4324cd19c3a49fc5358881045e02240318cd10666156c4a28a4f88c2293a944c7b70e49) (ReplayFast.packedGroup 6 0x2d8602f8b6096f3017c5bc518f87ae0f440d4918ea5ff14ec29e8b8ea5fb08145e482b906794bee02f8085002a006400b80450da14be63ab8726a5ef017c2f485e500e14bd607892f3830a1572978c885026a224292dc65724b54bbe1648226a1030e2484052ed8cd619b44cf52eb80be45c441c92e985960d7a45ac05f003222d2973c4e109c61582972c05f043a455c35284e11cf54b8e5e68b631a324b863fc836aa5bf08d458d510186fe440296ec64b0c9e136c2995101a202203a91cc05f24714b6e164818b08254b6616682cb06c14b5e860803124dd226e44d88baa5ab173c71452d38ce219cc4a74b9b90061ffc5cd866b129d4b4602f8b610e494b3e02f807116f612a42d750af80be006485752cd82fe3dd2965c56f259302f40874ed583623b52963c375046a1954101868712ca2d8c1b352c59002200c3698f0925870bbc12252c180be17bc2f98070a57f212c95ecd6d11314aee3c48d8518f54ae62f285b6a56f1ca439182eb053d4ad602f8017002a00644a652b18e464ac439352b391362292958c67705d20a7a90ec05f243a20da777c8071ddd4abe2828441096d4ab600f84b105414aae02f84ad00e2178c0a485b2a553201c37186cea54f0ccc19889889eeb069c7ba47e38c961f8c32452a58302071a951c73115994a8636c86cea53f195c68a87371c521e64342921302ea0ad4436886512aa2d5430886150bb14a760a783d6a5370a5439252958b0e2b02463c8c711814a461fa8301084126be67a8885111a230c4d791a8a20326cc43c89a916c626ac4818c2707c60c8461b926f220639441db83b5099a05a43988cf5005a075c88051bd8b4616740cc91bca4e308ac44c524f8c3e18847f4524d821a022a924c1ad0191427e27e909ea487272c422523d86420dba916c005157d485e6958acea40b0aec18740b9817205028f3c1b70a31475e4228cab24dd464622a8c229b5336a471451738f262b328a8d0b924dd443e3c980a49e4b195c79250c586422afa851c4d5097142361b98368a11345fc413506195ba080c5545035957e0f8c8fc502380d6181a7dfcae30e822b727bac0c302b13d365478abf1e7b0df48604f278aea2bc2702cacf15862b2c7028ac09cb7017c00a90349c3b19543414e179d6e2bf42e38b0a9c1f10442dc85af02fe137c3034e03821615ba6f2c1870829377e02f8017003200544d14dc98e5a1c8c77f4dc394ee2a326d2c2ef010b017c0424da19d6e209a6cdca771539000e12680029a9b1cbc8a84253866e094a251c675094531de37c8f268f631cec6ef47af8ffe3d3236ac05f02f601c2368c6d50da118063d780950f6117f62fe806d0c012486050892096d314e48874b4b8ff24812545c38723212a1e0148b6880f70cdc03d44a389464922541c3731c2d28ee1c78a3a949f10fc5274a7f94063efa53dc657248529de1c491d6942b0e1c50a4a738ed235324d3c80b134d29ae32b922c94cf1ea490b4a638ce63cf252fc6772479296e21690c4855b0ab48514a578cd63dd24a2c50520c11a4e349924e8e0b07948f3422f81864232054c66f2111026602f8017002a00644ad408980be005400c8017146d021e02f8c76810b005c811406384421a9a02fc05f14cd018600d82171cb5017e8b98a8700be4a44117809914ee1b9435181f700c22a2c04380850112018c4e688f101523fa408bc3f3014d02a608b8a731b4a45cc5438dc91b41029e1b98d9a80c745cc543805f2522029c054809914ee1b947014061813229dc02f8de52529017e08b80630e0a297c707883710ba20fc04c8a7714d6118408b8a73045e018402f85830aba295c0728dc910122514206899586622012382c09914ee297c031811714e62a0c043808501122a2c42d870514fe16042c18a8714ae38748598dc924e226547f4928314b5018e94a8a6314fe018c396811714e62a0c2908a6b013229dc04380891c3a1ed453d8a83013229dc5358a6314fe1a64396811714e6370c5a54a7b88ca10ec53d47058e621c1253dcf77249a29ea94cc33d068a0c7c06f4995845e021c04487b70e4a2654391524d8cba2a0c3c1811714e6021c04280890f8226444c7897d17ee1c246a584930c12182c9265297808e0e4c12e4a63813229dc396875d14c54a568b98a86a527006c07a5291813229dc396876714c529ae08b8a731c3a156c6d24a5f94be29aa531ca8b0e0b1c145318a6a9adf0fa45214ba987c6464a382c11714e62ea45438a670e0a35bc938c09914ee43b637492009f8f2f0c4234d178c1e32325d4c37f0112021c0428ba91fd20c641f98d17137e38747e34d178112021c04290ed175349c4382809914ee087468b8ba9251f03c493fc39b06b949c604c8a7708c238742ad526987d220a2922c55d017a3192900c3a11d21370e70e86090aba3a446e18c6499a307b412247058e0a33428b9c1170b0229ca382ca5b022e29cc53387051add30461158c10a1db2d747f44da194ae045c6d047059c3a021c04280891b923fa45ae83f3070e26fc478855d06321c12675c65519d542d60f282229213100c41f43fd92120ff27c4c0f10ac13da614e87249c1b03c41af48f5970623d26fcc01b01f5368e18c836a9b13196c0e7868487d70fac85a4d6f8b06295a698c36b18ce096267fc01d01e9298e5338a5f822e15d45394995822e)) (q (ReplayFast.packedGroup 6 0x50a600d9428a84f024400f801b08ce01b4a13542d9f1a442aa15caf91f822c8aa14c55d281a4ea2a13c1592751507e77f941f1659509617182f127dd503e33b9416a7bb4f8400f940f27ba19b434e9423002e05540d885b11c6612b4232542386620bb4a10c29703e9507e59d872f167d50765598b25164e506e6828d6d1c3150665988d4d165d505e17882e90e4950567e2941395762b940018ad0993b240c64e540f803e119403684d3281e50460d881a90b61503e00d81590b6d50360bd8158a7c3024c9f080950839502e0028ae6a8130c6c64e5407825a04bc0c080faa80b1974359540396362b7c56590fd153950065718acf163e3dfc55053ff9606197458052dfa5be2ac29fecb031b0a2c029fdc683104e4f5e9eb8afea7f338e43438c77159a080c55b4f2596722cac7928b40a7ef2ce45958b33168234144968c76a14b429459c53f5964e1e4c59253f39672361459953f1861e4fbe42c87f0a7c71ba49f153ed846a3612991c39d26454fae1ce8358a7d32cb459a8abd15a64b1e18c92c6a7cf19cc5d953e59662361459b4f319e622a7a71cce39164e197459253e3849207d29f0c33101264f84336869d22f60f349dc81f4a7c3007c9f084a508cd4f8631185aea7bf24b434153dd803e11a29edc85d106d4f666958b1aa7af173c58c53d58d8620129e9cb3f167644cc59653d195fe2c0c8998b04a79f0c645b353cd95a22b3c5668ac906fe34329e5c40700e14f2626c8464a2bb45743c487850152256a9e3c04500824f16405857085631f0c3e08829104e14740ba82b121593b1e26290ac8e1b0a042c489431216023c0468ec70542266c152806f057e1e1425c883f0b5e377c30487311086272c613897d0e1a20a44138175098242b29e1c14f030e0f5a9e0c14f101216cc30c8625002a42ec45a80150aee26942ae80ef0b0a47fa8c4d18912a54efe03884ad1e714ef619587250eb23b4c94ed23925394eee0d681a707b14ee6176841aa76f17a42ae53b5966a171c58753b382623bb402853b184060e1c12c53af91322fcc40753ad8cce4eae2b8856f0a16498a8cfc409233d28061958a00a75345ec71985b6a74f179c83888370eba30ac0be8187274b45ec2db8e330ac14e8e3d187a51cb54e863f887eb05be0aec373830ea73f1b9c972539d889242529cdc805065a0cbc022539990060d729b5c667047e4daa9cbc6670d9a1b5c36e8244a72b04342b953938cce1b749c8c21117754e3e197832d26e54e365a380f10aba137c7319171271708641b051e7a3ce109a9c4c6d70da2199c37b5387821215ca9c2c6670dba1b3a7b7c13b1edd39961ca8e64a29f3784397914ea70700c47c2538187d249a49bfcf8f076d4df61f48eb8a6f7157c52980f4a6f318f42ad537783e63b1a9bac4b50e454dce23f8044a6e315fc2bd8a92a6df0fcc211536d9b4a1b4a9b5c6dd0da54da623f86d69e6b111c79a84baa63f0b8c3f842f9906e4c7c17c53678c860bf412e53658f5a1eac72d53638fe61fac163830ea6c3230c442535f986a096a9aec4b5256d4d6e0da88829d030c0c740535988fe120400a804499671cc4659502f986e0edc2dd902ea64f0f8c8609327121d4d5e952864ea6ab062407b535380e24d46231855aa69f01b40c085330c914d365778af91a2a2bca9a5c6730ce201029a4d2c10ab94aae10f8e7b0d4d231e30e92aa85b31e9418587ee8553073c16c82a9118d257e4af8638a68f07b40f38278a38f1e648e3534581da0d6a9a1c5c70b454d063f387dd059d4cfe2ae855b030e4cf62708070a67716cc2d7814f095a01c299cc3f3005a108419e89e1049e231e11d88c704110046356865f002143561f98911137e27348ed842316ba33bc159920b02de435299bc421266b31cc19e5333901215aa767c4051d9d4cc6671931f265f20e441b85f922e100461f98373063221144e689cb13a623c46ba8c2710f20d9c1b48cef16ba278419f802f02e613340084d858f26361467e532d827e41a2995c1e107694ca66138c36a64f309c5f7532586064392991c20f06b14c8641d8837263f1db48b8531d9432195461943ad939a272c4be891d075a1c2a945c9a917ee449c4d58c272206211c6238615111a2d54945923285330a6400b531b8c921f94325531987ae06a40ad5317838e192298ac83f2627101c988c40500e14c3e41d8837080e30aa986c49511054c2e1ac8d9106bd488e4299222975b195c68a87371759262e4228c471315498615c92608c870ad4321530986f60c8c1168366a60f272c4818e74a60b056c03881a9080a4c0e14883d0a6031e8c3d2801496e72dcc33a8677129d2dce391872905d61e8c857405f80be2dca913c05f244d48c602f92309cf7017c73d523b80be48ea911c05f2445487e02f921ea46f017c91b400f80be003a8b6c05f22d945c602f9170a26b017c89a4c2b80be30aa8bbc05f22ed3b4602f8ed0997b017c65e4c3980be30e20c1c05f030539be02f8e6ea0e3017c8384f4180be3d0266ac05f19a93cee02f8f3a9e93017c7a44f3980be3ce200bc05f002d005602f80148033017c00c4e6380be398a3bbc05f0eed398602f8e609da7017c7694e3180be38c2671c05f19c531a602f8c6896f7017c5bd4bbd80be2ef2026c05f0099013e02f804e9757017c5d5407180be01c25bac05f16e9) (q (ReplayFast.packedGroup 6 0x159e20b841d09be529c2ac92f7299a539ca4a868f0dba532c8d0869d0d1e105c20e84df012a0b8c9fc808d077a055c0648dcf0ace2012a73c6e708cd533620b94cd292a1a3ca7086f4a9cb188c72d54e3883652360d8948ca9c3202ca6fc805066653761988f32a9b72cbc9e78ab6a9b3341439e879914fd533620e94a70bce525436c85dd10b2535c8d0d4cd2342106aa6bc09527ba4c7aa6ac22f0ad9534e1988224a9a3200c33b949ca99f303c39254cd883606b40d8856ca91f0caca4754cba82e0a54392872909661edaa43cb3915762ccca438b3ca9932dec2029070a98f1cc43c18066877b0f241de82cea98b169c391850f0f6d530e00292b4a06b40d456954c195ca2e8c5684b6787062d9aa5fc8051e2a0cbc04554bd8b062a52a5dc57515a952e62ba8b20a96f178c03854b58362202c311808700320bc436b54b395f252c62c08b22a95f188c00b54aba9562c0aa56cacf1ba22b32a55cd05160152a60c4818b06bd529e669841ca94b07d404654a395ae01ec56154a186423072a4fc50f00315276064808aa1bb2b9c59a8b4121ba2af2a4dcc3715b952666ba8c55101e2b9455d90e11665525ea0f8cb127a54c7e178931ea92b1074a49c4df08cd52462b68f750b7128fea0f8a3ea91b024c0d48e330b7150c65958b4119d22cf2a0cc41d2783137c2364dc9a2e22f8a6c0cab528322c9251fcc6b184e209c685441d9b9228fc20e948d0d1e1a74a0b8d8108c250c4231949128fe023c4cb92b10dca1b6c3db8725052a0f2403893c119415246a0b8b85267616cc047829507820f2c39282cf19421f5435e87b6a0b3435c2028407077e01c426987289b0352440d8841d147e5234347941728fe3724a3690590a1e00644cb8d8125615246a3685aea91f48e41af548d883a5204a468a3f1b9250c4a3f909120b216dc28783cd00321ca43ff8f32a91b107451f82f121224162a08cab923be2b3a82cc727079a16da20ed059286228fc347841ca5630054a45441da82e10726c0c6e51b014606a36941108c941668c08a3f28625204958801d002a143c82c52b19b9228fca1890910b6e0564036806b24a24ada82cd0592562119aa40d0910b5d460651f82f120b24602a1bcb2b286e2d02958c06f2561504603792b6a3030bc47a892b0947f372451f869d082e5204a08918108c24ea4a418157132e522c37286db0dd25222a45c08f133e160430c90baa303372451f869d082e5204a0891810dca1b6c374946d1a26522400c8623290552264cd8021129e256ca43cf25290b35b468251819b9228fc34e841729025044a4186190c46006400a9181133d520e5c294570b5d520604a82e905c638cc68985b7011a0f040a7845f28c951fe00a85071a254ce60179338a6fb2b9459c8b41167a4df4568547d9e1a03942ae4d95865e3652a3dcd0515be0c6c1f48fcd24d151e637f83b4a8ef211c4e689cb12ce309ca34947328eb2cec59a8e19157951ce41585cf16063ae45825461960e2ce4a308b40a8e30d84a0685b6a4832b7c9208aa8a8df1ed4044546d89a610f4232546b9cb632542b95469963e2c6c58e8f251561519e5728ad106360edaa32c2cf00e1518e573807b15a5518657b8b211666495459e5411812638cca08545f86360f741db545d8cba3d6c682545b959e2b2c5608ac7159a495456153b9900a16cc2d780c728ad28fe51f8dc92752055ca2b85af078220fc1e59431083647849dc809505c6023421d843f0c323c5c9ee8b4528b321643f886eca8af38cc21e808ea8ab50344475453a496157496480eb26e64f12830d061157d45ce8b98aca947f28fca189446a8a3160458c544fa81a4ea2a23d447275151365798b1d0b062a7aa16d42d108d512e2d89447a81a1572a22cb3b0f262cd2686cae115ba2b946868ae2a8470e6c1ad53dd89b214c28e4c6e3100e472251fca3f08225044a2284110b5d3c9611a8b6e947f28fc2088dc905e20bb417185b70b5e055c1e083cb011a20fc21f942327ba112479286090c323c5c9fd4f258fe250fca124c4d989a211c4e68c55101e3c92a1fc811100928fea1f81a9147d50fea1f8411288e16c2a24c6230031511e0d894458c4600642345443a3da20faa20c17d1ee950fe0488411147e16daa06c0bf28194fee71c8847139a272c4b48c271a163bfc9fd4d0b965a2cec6858b3ea87b3bfc414543b95ae2b6c2bc8a90a86f2ccc6958b3ca8532c242bb8b22947f11a4236801d147d508e26c846ca81f13643f853e180da01bc20953dd887611a26e4d3e12862005c9ee93f9281e37229fcc66d0d3a508a6e4d3dd27c250c400b93a9078220fc71985af0c120cc417182f1089237249f3942927bf38e49fc86eb286e2cb459d8b3f108e1cbc9ef543992d21a0aa1bceff108e27344e58969184e1a0c414943387e62b229fcd3e9108e50744e6896927f150a69f3801f285250cc99186f0a86b084c16754338fe213642335429902e20447834dc9a7ba4ea41e0883f27c238cc2d79431002e0b8c178801f1b921bb423384d90fe2509630c88589b934f749f09431002e19cca1193a9078220fc71985af0c120bc400f844908ce1364a1286f7041e4f4c42393cd1b92272ca13cc2716b9509630c9424a7bb4f849ee9431002e0ba417894270cda1c94a145431836206a42d95427a81e509aa17c85b1039) (ReplayFast.packedGroup 6 0x55969258f0aa8e351c4232556386f231baab0c6190b5d54ee1c18f44aa031cc43e1547189b21a7434793e12aaa4ee436e94e91bd651829dcd46d2ac24ee4a318005219254ec8ef8aa8a77351c41b8880f13522fdc42386090b625404400832d277155865728b3915762d0459e955f8f0a21147c68ba8a54b4a94325555da9d231baaa3cae300f62b3aaa1cae100f62b32aa0c0c300814a8e9518aceaa0f001456d4bf397e64902a32cae715b6173c56b45b5835e16d2a0ac29f012638cc76545b5834e16c214fd41508d61a3c2da829f0dce1a74a83541588d61a3c2da89db08c60a7c34e8bc727ba1b9c36c809104922f1c7658859282a1f5438f954102a65194045840f065a07d2a83c9db2a861c94a8695470b661574a83955b802a55469588996aa8f54dc7a0828f2919550e3c087a5260242bc45a8845072a314aa0ad3a10e492f1e30e85b328fa067c3e887d30c9916d6235829f0d1e51b48c087230e521e8c7658298853f11ac347869d053e16d436e8ef12a8e118c2998bc7282a518ca0989a917ee54ec6099550aa773d4c0028adb157e211c1f98630978f2f1c9855465a8fa052438f94648b6b0a7c235869d0d1e1bd42da846313b65484241954310022f1ca9d80c50ae154ee19a953b03e207b4a8682e5059e54f4aacc0712aaf03bc2ae5543aa8600542ae8d6501d2541c038871f05ca0b3aaa1d54b2a85555630c9550aaa703bc9a4555190ae191a4edc4b313b5553e7a99544aa9b0c845b3554b853252924ebc4b313ad552600294f92825551ea368ecb2a65510630c94408b6b51b423291810e461ca46b2806d003616d404987b6aa8b1e04637429f88d61a3c207829f1de22f1c77054bf8606437a5e3c801065a0cbca5f9542853f103c9f0846b0d3a1a3c232829f10020cb419794bf011e550a14fc40f27c254845e391ed22f60a7aaa1c08d2a7551062d994410ad9548604995212a8318942d9553f8966186c2d7429fa94a0a6415f829ea94b1c946d294a50f6d54f602783a704ed0ace3e482b30f8154ee45a8017256a377c010890b12864402a9cc8d713cd54de035814d053f023414f553595ca2aec5999161167954cea3691811aca005aa98d361040d54be1818ab294c702245318a36aa5b02f4020552b8752288aa8fc61d2a3d54762e78b1a8b6b056414c850f0b69545e57f95171611541e6b284ad2a1a1c9414795069acb1c8c175872888d754746b2846b0dd934ce6998d8aa31300546ef8099002e4622a94c23d03e9549e1bc833eaa4b00546ef8099002e254c01087411c39548e10681f4aa4302443db947c999f02443db446b9de219bc235909108ce535c39192b900da1eb40d5948c88d719bc7788ccf08d6104403787291d960a6495b551f8b6a19240cf8158aa3b524ca8a8468aa3708641ac551986e64f32a8bcb051a562c029eccb1927b22c7aa8ad4812752527c2ae5513908a5446a4c89cc87730fa41dc550f8ae202f4799550d8cee0a643924d65a9263592a85c67705261ca26b2cd6529ce134c2349503aa0a1572a3ec14902a6540c0384d659aca51f2a84cf5318dd2e665cc8beaaa0f01c414f80e9011954162d7949f0b6d359684886f30f423592a81d02b01155406a06835ea18b0c6486254ffa752223ca4fc1ab281951f6a3e949f2902424423384690b6e01b479480bf111d51f6a6b861928f953ee5958b3916821cdc423892d1e4151f6a6b84492122119c234806d09be4ae479480bf018e53ec370947d27ed53ee00d806f044653ec9f0835ea9fb2c845518579160d53ee0028ae529f32b542c08adaa9eb2cd46828b3a8547091c15182f2a9e72b7457090610cae1a1aa6bd09108ce137c2d754ad84062b4aa4fc5e7199d523600a8158a1bb2d0455e838321b95226581857716393d36a4d882b1c5239622b3cae716462b4c87e8aa4883b3d34563426f883a137c20b8567291210f421f949f291a09bc34e86e50db61ba4a5694d7083553a6a7487890f0a2cbaa74cb310f262cdaa6bc2e3077a2d12a56c5bb16f601c40a781890b72523c3048847139a272c4b38c2728ea506667794ac84df105ca44949f291a10fc21d843d0ace107426f8449283217742ac85e725ee535ca7282f105da41f442d86f129d209bc64b54e9a91e53dc9ef83c10c1216e2a6bc41d28324bdc20b8567291210fca4f948d08761774a7286eb05c6535ca1f94d30779525630d8510a913159c20b841d09be529ca4494950d1e1a7436d90b129964bdaa44c41d09be159ca538417292a1a3c36d86e9168a0ccc1989488a9cb4ccc40494e50ae1534e19594d2a94f1b942334567882e1074a7494f316f61784202907110ba159c20b949f291a53a434e841d29e62dec20294f7003210ec21e8623294d53ce2b394e908c21a7420b949f291a10f420e84df29e6178ca7a8070a9ef0ba417182cea9eb18642dc83cd07820b3c171841aa9e7181c0a781890b72523c30490c9199253c642389ad935a2732a53c5b9079a0f0416787e9294d53a62b3843f087653a4a7886eca93f10fc21e8729282e2d3c1e685b90362527aa78d4b529dd50c65958b390cae50c2a77c80b0ad553a62b3843f087a105c20e941925ee5334a7454ed87962012a75c379159153a620e94190bce1774a46885929ae106aa66c2950e51529e9a082cf263e1f549fcc5110031)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5aaddc449133e26244a9899b129e195c101838f11ea1a1aad2c6c3206a4ea40ab95a5101656ea750cd4b0f0a3a82addc673132956e6285850f0dad569622495a4ab6b0cc4ad8c673239a090c00b46c3a06a1044347869d0db21b74ada93a908c605540ab814f00e256cc40286c32b6256de14881f4ab6356cc04794830c1256c2adad0350d1e1b64a368d131dc256ce40083312b4556c640286c3239a267c010899b1ea61e1463755af86323072ad6c6db08d156ae13182f2a95b52b455e55a3811a023c045946ea89f1e1459f4e9b9a0a2bc24b1d44f160920561f98eb88e1b0a741ec4411a06a09bc19584110e1a137c2ac92f724723a6ca47470dab4640d4208870d0656157492580eb102a4f9c4cb89a10b06258a40ac411249640d438688152122119ca6b92b91012188c241822f0ae1568e208870d206a568c40ac32b0d1e1a742318805102a48eaad4d5450e4d569e231948e8e1b10449258f0b04de40d43868410ab4b266c4a9948300421824899470d8aba1c34ad1d0912ac11c3631480eb01e61514195869d08c648ec91c807106e20f446d98295052205544cf899b290618243868c6f00421e4c36c895a8823334c2088468ab43173c5814d379a6e31daacfcb41157a2cd43c9959ea913522459c559d802e473479f82e10fe155569398882a8432c04556910f1605104681a832b0d1e2d1481a841127e31a3ca7051cda842005a208c69d0d1e40d413784111a26242419595550dce119403784d92b4247342d7862327e21ee479f808ca7e321649d093f10fe2567404651cd9a26297c8e655a1a06a09bc2089560ab3f0e54637559d85c207d2aaad03512121a3c13784111a26119426c95552b3653a4a3085af0c1234caacdca5f011e56663918d650f6d2dbe75c89bf12ce31545b78d8b1665104619584d3082248e434e83d11b66523c0ab86d5052a0a44a2b559795ba2aa49638adeab2b0014aa1954715ba2aa455f8785229d564e8489502a06b40d414f909108ce137ca815189811a023c0459188ab232cd45968b3f157a563e3c480a4aaff34ac56e54f3908e550c4e6896929e63c84a90c07b159147e66cc89caa06b11a414fc29f0d1e1b9436d86e900a240d4abf85e7274e20fc231943f102e21441ed9171062e1574ac28187018201c48be90cb01ea04bc81580ff23f21e0442289cd288f35d48465035853e1a74347957f288e1564a909034ab1b01ecac5cacf15962a9c54782350f120e0468850358dca1ba436d903500f62aa45738adf15c61e24ac4d1df10895486a388801102a0d72a63cd61154d511ea23957f08c60a7c37486db0dca1a3ca909565298e01ec1f18acf2b0f2b2c7b28aa6ab0b54149d48e332b07024ca0654c795522b7c5718abf298e2b82a90c9db090620242ae95211d5e15c4402885b19b6048c40e5577a41e0d62a23d57f053e1b6c372868f2aee36dc76594469b6f35944ed8db6aaef0a7c34786e50db61ba44a295771c66141c9995577901237b478a9576ab0325142b5557f853e1a7434790b128da334c347806d08d62d12abecb25156a2864565557b96a21a0a7f1cfe3186d55e65798f25155555de4a7894d0042256c8b089a2aa3b5054580544f967e173c58f5415aa3a2cd29c1c35f06b20e7c07b446b8b6e3b2c705429f853e11ac2f38cd288d70a7c235868f289e1b6436e9415167a2b9455d8b410b76202ca3894c127062b42a0ac46b289e0a7c34786d90dba16eca0a9573901651c69078804a89f0a7c2dd846b0d3a513c3738cd30ab251c45728b3315762d04a99cc37137e35d4729551fa17230daa38c5dd28e154462378bfca8e316eca3880051b162b9c4d58c27230151c62dd920f06be0d741ed8371101e26ac613882b21b9513e14f944f16662cf43c48b4115ca16eca2accdd186d513e14f85bb08d61a743478cd30ab24bdca278d8b135626a46138bf723024022a27d20f06be0afc6c58c552ace2734a675441871e31baa0acf53101e26ac613918128c5394e11a8e52a30320ac1f18cef157d43661f183f3157d3ff641588271cb21cc461b8ae2853f11ac14f88371ffa1b64a20885c9ffb4604235829f107e0f6ca278ae516722ccc3c994151642436423193a922e204cc568831b1ff9513e8c0846b053e20dc41f9441289e118c8b8885d0dce2fca7fecffd1089513ea36885d0dce5442a20d181053e5056a0a93a929fe16bc719809328a95056a369560a30311ac14f868f282a1b6436e918115762cf4572883f07b60c0ca275181a82a11ac36e86d9053e20dc347885d107e0f6c8c0846322e25102a27d19321be24341408bf7299d51067a99547101e26cc43c94411cca2aa2a20c07b1cca2a9a8c0cef128da11948c0953300da136400d951ea82b11ac14f8837107e1a3ca0a86e713b6120ca20885ca82b20dc41f869d0d1e1bd43e88f110e4a51b415f8f41030e223a14fc46b053e5054a3886d90dce55cca27941aaacb51d46b694f4a89f513cab28bf3800a2fcc7e2557388d651c437386d9053e55cca0dcb391576506c599557598c23862ab9d46d2ac2544676486090b5d3b267648ab5108e0e0ca884ec9aae2361496f85771d9155c6570954d156d55be6828b1a82df05bc214556da9121e4cab5cb010aee2c6aa38d415053e11aca239470aad3142c2415567a9d22f72a27d44f2279) (ReplayFast.packedGroup 6 0x273c4e98df310f237d475087c90e5e2bbc2908b189beb2b3c1b984209a132c747ca8b3729d237d44214b998d1e2012158d0350d7a1bbc3618fff0b6e0f141ed82b127ce18242248b991a12342e71c94e9108627344e58969184e50f46854d098d1e2d125ccc6c3206a104435e86ef1ffe16dc0a78ef7294d0ac67ff860917320ac2377c6c30d7a40d4137883f0dde520cae3833126051bbe7ff8ecb1d263844158cfff1a26182422485891336242c4a189a300421e1439886ef23123c8cad68b8318d6265c2a289c11322342415846ef9a261b6c37486ee9d273ffc76586091732384619895d497331b7c3758d1313361bbe4ad93ed129d1b0e35e90350dde1b0c5c285af0b664cecaa78b9f02aa0f1c16484d3294e12cc81a8b990cee56c4aa54b9989a6529c259808d294a1c9434791648d871bbc35e903504de533c3618407080a20dc038881109a6344c79946c384de40d4a6786c30dde09bc81a94cf1c223a4c6898b9922cb19bc8c44e93a12238461379035299e1af4208868f0db6276c5cc946d251216b41ec8ca1052a45940c38c388d871bbc35e90350dca424423485b7078e1c9c3e8800f0d851bbe35e903504de3a4c377883f1c222e142d7933b011a023c14a8c9b294b1edc36d9090a9170f3c3944e118dde09bc81a8e930d7a38448488d130b6e4624403866f1c4b38943944e118dde09bc81a8e930d7a1a3c36d8db70b5a0f4c5b9c33321951bbe13790351d2620fc361c6bd0dca40d48488d130dd61044047808d29ae3b2cae046bd8d861af481a841104de1bbca67948b16e652947088d130b6e023404783c70f6e1c9a5b9c6bd16e6522c13790350d861bbca6794af1c2220fc6899188a95f1b0c4ed86bd291609bc81a86ef299e1044806548b84de40d436186ef299e182420894af2916539c2698d130b6e267c4c483c706f256a2a67ca5f0b5a1c32708c8030b5a3842a57c6ef0c121b0c81a841104de3a4ca4594e709a6344c4cf94f113113a4e1988e92a9171af43798b738dde1b0c35e8411206a09bc347869d13b62dcc373948b294b2e6426988f5973216b438689db0c124a241ec8295053601c40c394a511ea51faa52c99f1312256c0108379293b1e24637528986660f0c0469288a917522c806c6092b3216b41e9880106664a9c4cf802106f256925b9c69d0d1e1bbc3619035082209bc806949d16e6522e198829d1d4607d25b9c60916e616b41e983d506660a6c045948b132d2dce6898ecb0e462dcc4cf89890f025102a4ec6c3201a1a3c4ed86ef0c121af481a841104de56642d683d30e1a2004a4e500d8d1e1bbc3619035082209bc5cc84d30b5a51b4386860927e64032a35c18701914fce19983c3133e3d4caa28724a01b2e642d683d9052a40340384b998b6e0f1c394470d86621c3247ac1af01911bbe36186bd206a10441378449170a16bc2d9933b2a9e134c2598155052a4fcc37794e717320f4419892a7133e02341bc88f497330a540aa8b85173e0b24a528677231123d647a95248ddf4fcc20886c3206a4cec14a85b302aa16bc25986bd04de11243778b9907a2326ca6987d5059d2e665c28b9f05922e6433b8f491e7e005a5ccc99f1312254c4ad894f1f8a080c5cc53f38d8640d499d82950b6605542d784b30d7a09bc347869d27e61b9ca5783d1059e2004183946aa95f16bc25985b302aa4cec14a8b85173e52929f9d0350d864cec14a868f0e4a1a742d784b30d7a4fcc16787d505ca1eda9f9c6c3206a16bc25985b302aa4cec14a868f0e4a369434e8411170a2e7cadb899f1f8a26a45fb868f299d1b0eae686c327e640d413795cf1ffe16dc76595d32ba211a441f916d078e1f443f394af047b08f417955d7956a1e4c55b55d3a06a573c7ff8ecb0d860cc413795d32bab0f4414b94aeaba75734ae894e700de104481a95cf1ffe16dc0a78414aba34fcc35e86f2ab9f4fcca6b55bda83a4fa469b95bcab9b1af49f986ecab9353a4421559d96722d0469b8b2aa7e71af481a84110d1e1a7436183312b921b9cace883f080a101c7a095c728da16dc1e381f5045618240ef93f2ab3b1af4347869d0d86572437390352b9a3ffc76583312ac2188c9ee88592b3955b6ab0956d18dd573619885af2b8e38ccadb80950491572e9ee959cab9340d436186bd04de57249ed883f080a1864ae355c98d1e0cc434e86f52b8a571c7ff8ecb2b92188c8e655c9847a188c04255c78b5e16cc269814f00e1571619882912b6e0f4411583db16de570e1bf95bfaace203aaddcbf72ac753a44224b6f96722cf45b78b408d871af481a8411290618247ff8d13133e26244ad899b06f23eba35ed03504de1b0c7788a110d7a0cc414e801702aa0f62aa7d0352676101441f46bd8d861af481a866f08224244a6b8d130e4618244cf89890f02558aa4ed5bb278f0ccc40246bd8d8619bc81a826f278e0cc47a486bd19414f1e36190350db24f1c86b93db080a186499d53c78d8640d4508866f0dba1b64778841104de4f1c304954f09a616b4adf880107a60f6415f8071030e57040d7949cab831824a3f8fe91bbe4a0c85755bf99420cccaddc99f00423d4cad2d15d18dd553e68987232a9e267a9e3d035170a4f1a361c6c3206a5694a6b90911d9610443708d132b76119c03782290662188cad855bd96722c9c5668ab70406)) (q (ReplayFast.packedGroup 6 0x1894a728f4f100a35943778335021e45e46aa46ef851a0cac9f483d507b650744158d370dde26fc55b8375040648625b7cad51556394c57849db84c62dbc2f089db149537d61758df49d27446c57a4b9d880a2e725b7c9db27f647b413185a90c12137c2dd826f08921864303818903162dbca448e9327a2507ca1893d3104e26e45fb8577117e210a749c43f08761a747498f170dba55241b0884706e227344e58c55184e203c5a08b391ba22cf278bd4612b92272c6138ffd28513a4e1ea8db305ce0bac8648f1706e65574a304b6f84c6137c4ed846d0c32188c9ee93fb23da522413184df13b6181c0c585a90c1209bc37386d916de0f5416f82eb27dd3136578857b1601276e9fd91ed04c618242dd844908c2179ca4b89db04c617742f392f70ab247b423093fb087e007c00e86090b76112474994fb189a0dc49a686e12a754d36379821906c20f6c42389cb184e3d34a58934c9d271824224833529f62014626880b29d652cc1bc91731b522b324edc2630bce47b423093fb0c1216ec224949704de098c2d492f709be48c42ee85e723da11849fd86090892522414683d507b6276c42c8e92a7f747b421f82630b4e3594a4451ed84c609bc81a84df08ca137c2d4923125ee342c8b183331e65342e198829107b10ac6a6e8b9884c70ac400e843d087e098c7948d0b0b5d3ca641f88370b6e3b2ca1f83c523d9342e6858f290c120ac421e843f0d7a098c00f801d28a61864a57844908da01b423593fb00de01b411193e1270656528b2d41f22ca2cfaa57c6db0dd251deab28847139a259c92083e328ed514ea4480910c1210ec00f801d0892118430c88090ae2514c42d8e35021d514e04886f128a6507ca7954898c46189400c54738c4a5392a2dc50f0f69512630d861d00315096946945aa7bf2c248338b229a171864158843d0b6e053c7948609087e1af4131826f08925094685880928924f7c9fdc6e327f54f7e304843f101211249ef54498db61ba45cc832b108e27344e58967184e51d4a349443a8b60fcca395425887a3b2ca24516596762be45848b2d22ca2c8aa07d5a116394fb657a8b0527c715d458f53df900a0cac9eac847283e27344e58969184e4c4459693d516514c469888f2115994f5659388151591342e21f843b0892118422e807127aa1b8c18386010d860f6c68553d5851a1bc44038805078a534c16793b985ca0b8483e53119e42402c55b4f2984c60ac400e843d26221b94a81846d00da3ca42db531184c64c444278836a623098c37282b1087a16dc21f86bd0dbe182421d8449101215c411793df065650fc65c4edb878a534c1674d3395de2bfc2be8a9a84c70ac4131843d0b5d098e158843d003a098c69985b71d96510a749c43f0876188c31293dd1d260062684cd091db54c0e26688289d932ce459993ed157534ce1588263087a10fc35e85b7003a3ca4699806d2a2a11b2699c01d087a16dc794817900da3b2c8f6843f0d3a11847648d330dba55849dc4d338c12188c299930328c253a4699530390ae1942764c461087a182436c86e72ac22dbe7648ae516822c1c59085cf2a3d098e1318b6f0c324f6a8b2c6570f0a494a791cac304062ab2749c7a90fe20b8436b4e11907e11749884b6f8562098c5b7845d24462ddc6644b6f856210f42db814f04c64c4441f4263856210f421f86bd0b6e3b2c304844904c62dbc708941f1d264f4479195611a1144c691c83d09d273844224860927a6507c74983db1feb42e44144e93829e11740388e110dee1124a0f826f0c123a4c791cb3916562cf48988f209d271824311801904820a3418382f307a21e04637832b2a31384636e8e110656202c5cc4e118c12077c5688b4116722aec59e91df1a95077e30481de96df098c37682b1087a10fc35e82630c0216dc0a78ecb0c1209bc230845f0dea188c0388019060e1b0c14682f307b608ac5b7837f2ad9098ea1282629beb0b9c78b4d098aee3fd2408d1730f260fcc59a46ef95922b4c69b8acc8d870a34ad582ce84c70ac421e843f0d7a16dc0a78ecb087609bc13186e10d860cac377923907fe136440887a90fe20b8478b481180320c3c68446ef887e0f4437782df10211bbe00f86ef05411b0e13186e1056210f42db8ecb087e1af4361814f04de37d477b8263056210f476585b7029e10fc35e86c30dc209bc6fa862300321ea41e383c500e20b149ea82f29beb007c112843f087637d403884d91c221ea43f882df05c20f4440086d69c23007c00c82a1048a0f4440095b89beb10fc377830910220b3a377c0191a120aec1e8880119a256e2131c2b1087a16dc765843f0d7a1b0c304826307b611244ed426388921b0c379814f0c1209bc131807109b2188c00c830b0dde1fc2131c609061a342400c828d04c60b3a684c5010a1e1fc24edd59d06fe3132408c28d05d6503c038426384c60bcc377c7811a664fda361c14f0c121a7423086d90dce117c038862300320a3418482cf247218649ee94890fe21e04a8488432b3e2b448ef8aba8d7b3b2c4ed8d6500310ac635e90350d861bbc15885af0b66520cae38b9f1c660f1c9f382c9012a535c34793e285631bbc1ed86c30d7a40d4208826f0c123ffc68985b71d960f141e382b1106e20444278851287e2e6479993e703de1804311801705e60bd468494e91086) (ReplayFast.packedGroup 6 0x292c00c955aa7e719a48d18a4b145e18245b587250e521e042d694410362123c38693f307b151063048017002a3fa4a20894ea92b15a433491a314961b9c1319495116a0554a73832b0d4e087c10b85b30b72328446392f7095a12d49188607133e536e0d694daa9cf19a452591a3116a1a9c0aa866913922dac39494e7095a4cec4e494e7044201c4198818b07ad539e164821507ae0ccc4cf48b5802a22d2a4ac5690cd2098ca4a86a7043e539699d94dda5ee46c468454db83120322a4ad4950ad152de3c0902aa92b19a43738263145e4eee5258b6b0e4a120c2b5856d10024eec9d151a38f4a468a755d4171d5546c62ef94b69d93006472d91b0949712cc3d187228ad315a430486e704c6186476494d90ad218645254ec99d92525c9a687932a11515e10f948e8ad3515c2b48263292a53665a38f0aa9a71794a4754958dce5254a67cb3315762ce456894b186ea52be18c94a7846a38ac70c5495a8ae1b9ca4a949795e2160458d54959f8a26c44bb8f451c324d32a3bd16325ed51ce16492f6a8af15a4a29c263284b17742ad45698ad250946645431900215aaa12c5691a1150662578018a04701bc81154059562386458e53fd8ffe4f442b953fb9b660f5c17482a0a7f33d4c9f7c80f135231545fb884522e61bbc6828a791482280c86a8b348ddf29f45228a0721aa2cea2b4c569170a098cab085b3128a053c377832b27de15cc9e88804a7df1ffc353821f042e4f3e03884a923d91bbe37393410dde32641bf880f135626a44d98c2717ee21e4422917324c22d729a0cb35157a2d045698395279d1bbe3778c9996662aec59c8ad123be3412377c37f101e26ac4d489b3184e2fdc43c88452956311c8b9928726de536c5ae894729b115a69a082630dce177c2f180710ad21bbc91c832b043e20141af866b0cda54b42b9894519320112377c2630dce177c2f180710ad216ec2b5846f27de26fc4158ed9139a1bba9f8c5b902ae0a44146804508f60ac29f7c96718aa3f1481a53e585920f529e8c66b0cda01022b4c5bb0ffe200435381f7042a087c4e482c907ae0f440ab85ab03523a942b48811966a2cec5a0829f1f8915a602885688ddf204442245698ffe0e9420d93d1011a111c2378569025a3c0c3779173206a536c4088b96a06b2ccc5fe8b388ddf4f444228cdd139a3b6462a8bfd101e2cca158c01902aa16e2131c6ef04de098c26f82b1227e53ba158c2b104de11849f89034856309bc377826309be119421d94ee84df0ac413184df04de11b29eac3f315a12f764048572853f1e4c5ee426f84de0a7c21e86ef04c610ec9ea53dda8aa2b929eac5b902fe3dd42b647d595fa1484574426f8d3a1a3c15886ef04c6137c13790b108764cca273d4e90f9109be273826304de2dec2f0840510ba41c2137c6ef04c6137c13787d500e2053c0c5923107a60cc419985b928ae12d479953d3871621c23eac2630dde0ac426f806b28da1194273868f299a007421d87d50b764d04492d4e912494d065a090c9961235562bd8af8924b3374a0c44e78dca1a7415886ef04c6137ca368465003a10ec2dc817f02aa01c43ea84e7080a41c43f287d121924d023eac69d291e48ec07b81230ad9139e158826309be51b437784650b7205fc303868f00e253340aa843b003e1b9c34e85bb04de16241238d550f021f54ab28cdd10560f6c16784e719de2b2a273d3d108560a04146892509ce00629e8c97312ee309c4d88fc519de2b42492c9251576386459c49259f8a26ac613897d1db21974a02901b0d621c4424e8931124a4a242bd8478a51308d45564ed999de2b326aac5b902aa35549448ed900314a2629694949aab1fa418493f885630ac413186ef09be44c4158826325124bdc377826f0d1e118481a84111aaa055c40491ed06622e62944c2b104c61bbc26f86e5226344fc9994d0ba91e0cac15e913085630ac437682b104c6179c97b86ef04de1a3c34e8461206a1044ae28d5502ae47b2208d4cd052a16ac2598d0b22c64a241ea42b184c617742f392f70bd21bbc26f85bb08920ac489f856b0ffe104421e9491299a4fdc6c589ab1352309c5fb94f5104e4d3439b94511d354d3657985811639432614693f888231bbc13184df056244fc2b588010ffe179c97b826f089240d420894e72462055c2d591ed299a0a441e883db2b790ac613185dd0bce4bdc37784df04de1a3c34e86e708c240d486485b902ae0554158880123da0a440fa824910b20254ae551ed808a01042b650c98b562514918856a9aab16e468591630666515a158c2b106662e6251fc6db08d9276e15f87288ddf28fc31286230c32276c40486ef04c616a42d3860909be09bc23684650d1e1b6c37480192b3235545bd8b9d2191446e7428afca193211c4e68d7512ce2dbca348575155a2c0411a93fc9e2f2ae4598823527c9355637486db28ee16ecae489cd1396259c613947519de509251fc2630bce276c312861910121bbc2d3860909be16ec2248d55227e119c92894730ae200746b28a3f0dc6216c404881d021e0e7c9ea4a3f9c72182451f4d5584c64bdc31189db101216a413786db1732118464a903528e6342c199808c947f572451f89ca8ddf276c13185a90b4e137c2dd826f08921b9437586df294e44fc928846d00a2007400f85e90ab24bdc2f385dd1012))) (q (q (ReplayFast.packedGroup 6 0x2b5c71086a7202a1d7c97b8b9b24f71b542b04e2183ee086c1a092f71c4104b634d8adf0fce2b8c3c48abf06f2203c4d48bf716c647145739127136237cc4d58c2718de2984514947f0b1204b439684ed1a422572096c7e706f2203c4d588ef0dea19a434d92ab2a4a49ec35381f7042209c41a08d71129a032c5488109025951fe3f392ab2ace28be40793fd0b0215ec517855b0bba51ee1bc8ac6a7fb0de45604a2f86f22b0a3f3c7e70eaa19a4373869b255628bc35381f7043e085c95b84ad096a01c49fe8abb15ee2b944cf832f029a039c06480ff16660c8411a81091546011c1c08d30a7fb4aac51787e70eaa19a4353821f0d36085c37392b7095a01c4a3093fd155a15ec55553fd87064ff2a30c0f329e151060a685b2a7fb4adc2568071096a52644e68845108e1e0430487252a6e53742d94a2f8d361f9c3aa86e7145e2d045688ae506360fa433489e515760dd4a4c49e5920a27341da884505022792517c7e70eaa1b9c9558a2ea7f30fa418d83b4a7df161c54e4a2f9f8a26a45fb8669108a1e045178724a7b7044408348118372220a3f3c6e72aca1f9c34d86e710213d1625e80709023506c408880f1e8e0e0c5558f450af62ab47e6c5dd249520464d589b113523154613897717ee490440893db165e0c841f18fcd10514f6e70c9570a5571a641374811956a341455b47e78d361b9c40887e725562ccc59c8ad115ca00141f48d050c32272c2d989030266519a9e7cbf71a094aae7e289ab136226a462a8c2712ee2fdc9558acd26af2b2c70c8aa6a5574aaca3d8b2ea5573414ab847e78b761f9a92ed0c516662ce455d8ad106ea529a715c2351c551f9eab287e71f8a2ccc59c8ad115ca1e4c7d7c3e919bd1f9e4d589b11352309c4bb8bf71056490442283e922e51a6e0ef869b1f5e1d7c8bb87e7029e0cac91c94a9201b3b941eb47e783be3ebc3b087e70e5a40345998b3d16822b443c491b799ba2d72806c72d06fe403440789a917ee211c304933aa01b16ec8d8880f1356309c4138b3515f22cfc591878920193ebe7d787e703be1a6c34c868d0dea46dc3bd84d709c6156c92e956128c14976a8485aea36f0cac037806b25560ffc160948f0736275c1e883d701ee055420d80950a6646dc2d4855aa36f215c9ab8f0aa2bf37cc72e505f92fa1c22806c52122bd3ebe3f38c991f5e2cf45a08b3927aa3ae25fcc80f17f253d27d7c37f27dd3266add89b88fcf077c34d87550dce1da43bb87e7291e48ec07683a897374bdc2d947e7a6824fe464c441188222be22b4c4b91a25104657485cf15d9077e131856903be19a435388f50fce2ddca92841116f6435c2038071095a344cacd44118cd20b24a65841121ad2dde33486e70fa2272439247e7a99220da320c40516f5077e0ef85690c821f9c9768b7727b6179c6644b778bc22dda3f3c1df0ad21f9c6c993da8fcf19042b485e112122ddc336866b13120de45cd8609288119060ef856904c61a9c7d787e70422086c5bd883727b620fc20380710c822ddc4cf4faf8ad2098c35388f503ee077c3f3821104362dec41b93db107e0f6c20380710c8253cc5bbc61917091906a7d84a90c82417a3f3c6f503bf1f9c348866d0cd61ffc2b486e703be533ca8a8a0083bf15a491181df1b2624220efc7e70ad2488c37381df16ed2e6e4cd8faf12b52dde7a9866d0cd62ddc8068b851736266c4ad94af1311403693185eb1b9e4ff25bbc08f1b262e123f3c56904c61a9c47a86e7299e1b9c13185690d4e23d44e4900d042a078c5bd8837107e1f943e887e7080e01c427284a5236e0f045bb85b2a36f0cc41ec82f302aa005a806c6e70ad2098c35388f524460884164883f1b27179c68449d78666497247ac909043e2dea2b4c2630ad24f3c33491b71b2640344eb9599095a16b425a899f066651fc47a923907a551fea0b81b1116946de334833114be0a74a8c84ad09661c9410a80710f6e053ca0b870ca01b5494a6d899e9b274f3c334856904c6364c9e786690ad246dc4eb95990b4e12d447a9417036251fc00b955091eb275cacc84b50b5a169c256870d11ea40328dbd53b0ad24f3c33482632a4a536c8db91ed04223f12a9dc56913522fdca9d9008aa8b317c59f553b84c615a49e791b71356309c334952529b6566ca9d84ad09660a7410a8725267601c43db941723ed536e1998157292a2e142dc94cb282e12b4259807129b60052a9dc2632a4a2624047808d0f6e1c9414a81772675549625a84470e461434acc551994be0a740fa84b30e4a0bbc3db5515aa5a4eb2657ccaf108953c697b8560a79f15a413193cf0ffe19ac33694f10c1257244e78df32a2a54249d6952d0abd53c63ff944102ae56042dc54418cda19ac3ff93d1008a15ca9e7d4410ad253a41319519108a272c613897d279e2ccc59e8b41167219743988dd129ce1c229e7d4f10d4e0844a6e8b850b6616bc0a793ceaa331824ae489cf1be65454a84855b0d4e086c97b551596662bdc59e8b411672397430c8b20aa13186468454fb8b6616bc0a784a900e153ce5cb8988a9e3086c35354e78b76124c2d7549582ae2e148b183d30b724bdc8d8818b09aa181aa20c5690de94fce6138eb88ad315a433491a3149652549f9862511694f964e493e504414fcea4a85690cd21b9c13193f30d4e085c31286692346) (ReplayFast.packedGroup 6 0x54fc7ba8153291a25149809495851e1c943ff8572a35f1824935830d0f76093420789432b3a256a740cac10af62b0a4a1c20d05260b3a01ac60924d60c343dd821904ce00d4815890b8fa21f4c323426784320c342d9953f017e054c00a9301051e1c949cc8267082e0bca01ac24d007e256c4d280351286242c02191af29e125361318d410b7625348648e810b7646024a6c6092a9208644a689b917ee30bc422878120563c4498fc675096a2752788d1ed241e356e071927e929b55246a090c904320c3403586091ab625341678675096a0a3c5258f110b723ce400c87d3033e193a4a6c219061a18246ad82cf05260a3c4a6931f0b7212cc4a28015021a15b29e9cc3715bd4ebe61b8ad4a63f0cbca79494d986e25326a0c6091a821d6ca724d418c1204b46a08aef263e5144a9d806f2ae217745e38b852a7e4f4c4a9531f825a350489751a7895a297a6a0d5491a825684a4b86092a760a549d786092a76553c186829500de55c48d38157066652544eb85b9059212cc42c8531263e4924072824b2a7956967629554ab43151430495710b1218a42ee8c0b2a7e2e1499d8155054a553c9e9890b1312250c4d1838b10e2567e5ae838b19de1d2c40794af215935066a08d08a4930ccca4a9249002955c633a84b51496468c158529d86564a740385271a056548c3c092709a83313413186092a9209b46a0956ca993265c2bd89a49a83182412687bb052a0c345b58d41170a56749d7c677041a0cc481581f50f0208ac1bf93aea7a719dc8d180169a830a545b585bb2192350456193d319dd35066a083db10563a0674089be9a830b3c4eb820d1a8109b6131826d04e714bca64426daae209b4139923aaa9f0ffc186954eab3b262401a890b1286268c4d2838b29e155c691c954f2adb46c499d554f852a0864167500d865648e48065035927a553a6d4cb3316721e4c5428a0f1b52210c6b69034a6eb3d244cf867526e9559e0ab8333292a30c41ec955b8c4a0a6c00a4f498cee0cc47a4555186665252aa7cb550a4a06dc31c554b936a2d445065549825a1bcaa9dd2f7267550d61499434aa6f5184038404b80960972a8ccec51105533e1959239299d545604e809f084d3a367468686a15f0054857551389d61ac29e5d4cf1d9e4f2aa7ad171107d53ce05f835ea99f0f4c1e8814f299d53c640789a917ee49cc4d98879135646fc6139287141a22244328c4711d62d541828195084d277633a89dca9bb183c3088b5510ca174c1fb882a846708cc3ce8898a9b7133434154cf852a01c2a64c759095a177c27254af936621e44d58c2707ee220441551bf984e31ac3a591bf1c39529e01e803b0d6952662f088531dd1521e25684e4a4db0bf4936528587f64a12819c5d1206535fe2248d7f04dd42d615e90b4a8ff115c3a5868285f3178442982f89f2713cc8d94da99086272c4be8c27139a25a46d4925b18ee34545d884c9056a05d42788f932365506e1f88422a6fb0c644a053718406496a76ec97d184e38a4a738bb09d1b15541a243ad93960eb49f94cb39966273a617d3711db92dde56f879315c124c6075856083bf4df4a0d412da55604b4498875d0cd21a9c5bb81df1d1a084410d92b716f6435c41b885d095a01c40be8b7b185d506e10f8b7b21ad4df6164875d0cd2085c8b884ad256d4bb66848f958bce156a757cb37163a3e543e04e8d96ee1bd2498cb7729d2077c09692ab1d1a2ccc59e8ae5290e2ce4190865d108a2bdc4e689cb139e35d44b3890312fa37cc81a86b31d3243d4239847504724df4498872d185636f438485ed0a42124cab08b209263087459e8a85149a283c2c486a725da02ac4338931093a1c2439a92f1076e0f6c757537d95ca2a145078ad124bb0c84a2f908d032e02d45c751e98faa1f02757c83f20e2178442e4e8d96ee570a6c9c5e11b25077e09681df1856101c2f6814f16ee41c4617885c9d0331545174bf39302273a5bbc12d25561d9c0ef8b7717e619a4353821f042e2dec95b90d7095a45c25f9cbf30dce506a5f9c12d0ece077c74086e7292e55c43c9837f2a252dde0968e810ece077c37392ab17e61d9c33486a716ee20dc83882c916f52fce5f9925c9d031d9c2f091e89cbb175c2ea8cf48fcf16e40bf91768d370f8c740412d825a2ccc3f38b3d0f121a6c5728b41255621144e689cb12ce309c4818e991d5e4df410e8e5d0cd21a9c396926e9cbb2bdc5998789108a273c6f989cb12fa309c5a08b391cba19743988b210e12124c7469560a6fb2b945a08b3d150a283c9be8ad12982440c37c866924d250249fc84cd0e5a05a414087250e52222425988e30f6e0b441454eaf8fce1bd24f2c4ed09ea264c4b38bfc825b04b434d87e725561bd410e89e50cd24054353917728c23884864821d0cd21a9c6c5872d1356309c9374e2195aa15ec56b49e59c42279245bc00d116d388639686a70cda19ac3ff94e9108a273462a880f06e254549cc49e5a9d2279459a8b3b15f22cfca7a8dbd139a259c2438bfc93cb53a4ab3880f06e221144e58c271052209c1ed85bb06c20d642ad9505100234244a28eae825b1f9ca3f869b255604b48628669145e26a45fb884520f2401c4d58c2718aa0fa4934872d13c904b634d90c50fce1a6c55f8379101e26ac4778adf15c61e2463786090dea51fc33492ab025a)) (q (ReplayFast.packedGroup 6 0x10e484a947a925304b4137c5dd2ac24244a12426d894209bc1368617139a31548d7880e8f9b1c343e68155178d21f633b829d17720cc479d8725096601ac396953b179218940fb808723991ece25a8d4f029e17a42db4617806a211a136c13504da5522137c135025a17742ad826f212245ac7694153945e054a250c135006a128430b864d908e273462a93008c2f2bc432a853b8bba149e42389cd12d235fc2ad44a195e21954823843992d235fc94f426d945e4bdc0a9875904cf098c2ad4153a5ee533c94e8071079a5184806826e826b1be401a812d2a9216240248a0f149a2a145998b2b15ee2d0458386551c2604d45688f6d08aa19546358c27179651fc85b928503fa33d4442892f1fce12844a0831f10ce11cc21c413596821954583813515ca211c19089cb1282151ca8f4135945e2bdc2ba8b210c3255b2024d267006b04b401a8b2b15ee012459c813502a62c1a0e0c7b116a242da0a9cb330f262d0476e9242826b2cac22a93f6809300d45a086092a92012409a8ad104ce2b9418d815325ee2e6c93585af026612b40388149029a267c5e3872d2701054e5728ad1025a2cac599865515ee2a145268a0f0c120a943ad81531642183c308826d137e25a490985270ba60702293c9b9120226fc4788b210c22183c15286f916662a145268a0f03820c6c1f48cdf1cea4fe43ce816501060d0c47183e484db2b44572831b150a29345078609298216ec2e885b3128604cc64e89ca84cf2b445a08a85149a283c304953b0eb60c34131957104e60f6c18c837321aa23c43d9833e826b0124304812d026a4bdc93585af29ae12b4a9b4135aa9218240248135025a1d6c4a641c199ea22343ce8cdc826b28bca9d4049806a2d040968b2b16661954aa48af7049a1eec583845504da07045688049216e1d34abd4049941e2934542857515ca0c6c1f484550caa162413389bf137225a4494891d17ee24049098bcb0a7a14ec0fe886310ce21f449e8959110a149c1db81350afa185c02484750921099e572831b07d2115432a882b0b761754133868712ca25bc48d8c090a9a0d0a133ca85250a283c67a831b07d21954526860903fa3f9c48e89052081070601a8b0715ee18242ba8b21219200d457b8b0704da15d4590860904ce350413191b10381099e01a826d168218240358267204616cc2d7829f9eea25142b6426784c655240968b2b160e2ccc32a860904ce26fc4dc896717ee08640358af7166615f45518d4f1e2252dc4224267854a0cdc5728af7160e11545428a0f049a0a7c935826724de4a1c4cf874b1112073481588c50f02081c644426d806a2c1c5a08af70c1209b42ba8b210c9a43263ee87df0eb6242a326d56d2ae22b44aa4830d052a09cc3268cef184e2b449dd83730ffe0c6482d464daae216ec2e78b85173e2c844cf902b178e1f443e981550c9a068c8b1426d806a2c1c5a0954915ee04b45958b330c1228bc136872d19d655b4590426daa9200d457b8b070c1209b4a5c4a2f8eb6553a4a1c60f0c22441caaa4273852a275c4a1899e838309cc03881c12882267a14fc5bb186d00d60968035145e2c9414f8b26945f00d45178b3516760a7e14f8d8a945f432401a812d2a92446451792f70ab609bc270877c945f04b471c860900de01ac517826f23ea44fc6bf90910e5a007c5c189c1104e16eca419490945f4a7c517535d8386503294fd42529b149ee1ff821906560d6288cce390c1226ac6358c271afe49ec39688270b7644643be84d70b5d44664d5872d18d61a140fb91191dba523288cc06f13564d74a4780f11dba446293dc9ab18d635fc93d89ab1dba26ac6138ae107d64a7a9aec2a513563b7494fc9a917ee26ac6138a7d148a281c5978ae1237e49cca1293fd0c1e18448838882a4f726a45fb89ab184e162476e8a7d148a281c59791bf24e649ec97b929f159a42dca648a0714fa26ac613854526b94a7e2b080f1223149ee4d58edd061a49eca464edd984e31ac2a286090e6e3b7490387930f2e29e4520929f15e1523615289a917ee26ac6138a7d148a281c5978acd237e49cca4694c9a7fa183c3089518a91b2b345038a7d054a15142c4935d8c52567a93dc06f135625f4613860907fe0864a4782cf01e20a0488c87371c52539c3875119a2322bca864c12d225e04b401a8d8b219238e49ae927aa7fb2c6c14f8b1ca6bb26ac635935d0e6e33c414f8af0a6bb15ec579527b96020a7c5814035806a3b4c3ad87df0fba1824096927b25ee2e6c2d7817b2122158293dc6091a12242e8d88646806b00d4131860912164bdc5cd85af095a49ea896d0b719e92f1e33b8a4b178e005a6a0c01f0cea4d72485c0351a12098c3048273236201c4a208609236249ac131827300e253240e0c90b0cee292ca8681c126352f1e3d2950c806b3504304812d006a2bbca288aef02a644b201acd410c1204b401a8153178e52ca6a7c675096a111c6a78f38978f00d4131855b025a18246a0803502a60a942dd8bc7260226ac4d48c2717ee20ac413874b28f6183c30893fd17460fb45658a5d13ce2894aaa53fd93d64ff2a3dcadb17462b1a9fecabf14522984ad28adea603203c8f9d3fd235f1604a3d4bc7825a25360a9826329b1054e03785dd181649ac5e3940d23e500d668490c9129a3504aa4803500d618248d785b30b5e) (ReplayFast.packedGroup 6 0x416aaddcf61139556de05f817b01ed56c65848aad152a46bc62c910aab5b2c64558910f163956ae564872f159951863ae9118a60356a4a308835260156a68388d0722e156961ee8bc2a803500458255a195ba2b2457f8b191efe2a6aaa4c00515bd4b6616592d92a920d62a72d4e929c93a86181872f1d41567e3978d66ab3b2c64ac78ab0aaff213c8cf8b7b2641553e1819336aa93030407b553d9e4e2c02a03ce5b002a501aa9bc6e900f5457e8af896322ca34ac9eb55199012533eac085aea2bf507c8b28827299e27045948aef1632457c593550985da092aa82c789167d53fe3c48b28999f024c66754f395ce2c245918aa51efe2b4a702ce0515913c4e271877e993b19b478941ef865a3c1c40281ef193945868b08ab0a9e315f455254e78faa36f2a72cb372aea2ae2a6dc64709fa13442994061865a0182a6cc39f01da07149d951198cd21a9ca92821f042e4adc25991191bda023288cc7b72231533e695883d15ea33ac58f54c985860b141af54c1aafe2b8aa5ccaf10aea2c6aa5bcd7706d95266005948d901252342b754958aea2c8aa48c01d021d52362b58945259952063c98af2a8f71e4c5814d078ee2341a966c5af259a16e2417c3e3105e354a4bdc97b131d51de48283b6a6ff0c841f1937f24dd51963b982150d4d51865bd883128b3087c353545195c6354c55454418a1212e2a0acb311ca62ae2257cb2f1ca62ada151c01f054650620acc093003a12bc0ac85b8a81b05f40384bd38842108c169819117a54ff626494daa7ef2b2432a8acaa7770f7456753af8a1a1424223808ea74b22ec0df4d3b818634ec2dc84d50b654e0615e8b6a8fcf12d493587e71a814dd610d9014a603200c3488358a23319a488c87249e57197479552ed89662752958cb75057e104a94fc82710560f8c7df5187802a005c8c38952a4e3394c5994b919ca62e4468c4a4b8cd2292a933cb01282a4f4a914c4d50b7146be56b92891ca146ae55382351595469e7f483e92569446638286a6a1933b4c52541e187c6309c481926f076a1cb40f050bb86422502513c38f144d42562d4947686c71ad41b1891aa0cb503c59d50479e9a51949eb940f0e6e49ba820c8051c3f055c70f89d686930d24787441195f210449d7500d873604c413883609fd704240204f63986e2b6a788c193037d249ea82856088f3249c23c4ee59a72341276ecb610bda2de441d4e318aba156c6d4d0e32751364e2c2857f15f9357e14a89d69a9f055c0474d078bd620da64ec2c9058a09da644cb61107d2f1e3b28097060e4b4439485090f6d267e0a78ee52539256641f942301da2d824a6d2d925ed250e1bc8d06825b0a740fa400b801604b4376492998be2a8243eca91186e2a9241ecb051a562c223f2ce31106d1f3605980de8f671d648d3461786620f5a2a1c68717fe029a29dc2e907a5149e18d891a89430a341e842f986423d8a145c5e719c63ba441b8c691c6205f49d2426f803242ea133ced30f4a3d4209acc6b11de3fac4a04035803603da005c00b006a04d42f3826f04ce53fc2ad42739abe4f1a137c00b026a179c09685af21223e5209ac13515ee2c1c29d812d001600d409a826f15ee2cac583827315ca52e457b8b0708aa2ce4599885305f22b4418d8d05139a272c4b489031e421cb441e4273826a2bdc58394b92446002a137cb0704de2bda09ac12d006a002c09a827315de1864a2842738c1238e4a8485e70a4d099e2f3921f0fba099a09ac00b1b2604d4096800b1b2652042ad41359a12214c737403580161d5c131828b006a2bdc09a84a115ca09cc42389cd11e2150c568831b0a762c1c41f856107b6032c1b9833e8a871d5c13194f5243a1f94a43453b8c3252e2139c5e704e512863ab826308721284a4387e5106d12863ab8439262904d601a800b026a2c1c57b857529322c8221ccb7b0b4e16a4185c405052a533440183d6851700d400586090eae0a2c93585b30b5e12b425989451dd21f44a3e8bc7116a267c0a680c3292a01c2145caf70c1204d4139cb0704df1784a5c426d98d625048d58686806b00d4005415387ba0e2c21040358eae098c01a41358eae098c2f385b30b5e20fc93588370ac212b43e886d528fa1014a06406995b60c6c563404994e2257201ad49925d9002e0968589006a002c0248b2b1b522d02005c26d00d22b941378b212a922bdc01a8b41166604b45958655150a283c09a85450df216240a98847139a272c4b48967184e240c6bf921307d6441c444886d11c6002c5688561126203cca828d4f095a01c4769899f052619dc1969270801722c418d940927f2247405d81430a8601f4005828a82a72b942dd951e80d304d41368b33025a2cac32a8617139a259c4b48d7f0f6601a4ab3899f0f9a10e2034d549025a04d41368b410c2e272c6138b33165619544e6896712d235fc3d9827300d21e8c3d288b503624192034d549025a04d41368b410c2e272c6138b33165619544e6896712d235fc3d9827304de2bdc43e899f02ae2e149148d1318624ac425685310616054ca2c806915a109ce2dd92f710561d6c18683db04e510e67a49375133e1d6c76984b525ee45aa137c26d006a2ccc0968b2b0caa14ec09a426d826a04b41368aef04de5142136c135094209b430b89cd139625a4613858112522c8c58d86551afe)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c83786770cea20242348f3302ae30c429a9263290e15c42b589d7035e0a6c72d5487906a4c4c4199486a2d72024799506f90121af44024d9b9b362be42ba93d89b37202471a86bd100a3c3c33b8f330212055c2b88c3109051af619883331e6610e625a843916c220c48b544398d7a10e46e54b879012328418b94cb10b62e1c5808ac3160a2c243c483f306e63444422928917863a2c54a4b87a996216c4048ca1062e2e1c6cd8b1b158e27ec51c8a7120de53441b98d1115323a2c96f4d9b970e532c42d880919420c5cb3095252b1657ac1b98dc31b36598e3c4965d846a3442a92c80919420ccc198866900a2206479992ab096a111ca92965d22ee06140a781890b7215940945661a996216c4048e8b23a12e1ea65885b0cd22024650833306622e1c4d18b35167e12d4a82965d0c0e053c2dc8c310c125984acc88471d161cb44e78abd1be6354ab30c80923a159763348db72cba16daa65cb870cd21d7498994cb107d51aea3594ccacbf3ea43fa565d829e45da48acebf108e2d54a6e8865138a06ec1fb8914aca75114b29565b8e6e32c2b2bd657165159661928866acaf2c9458c8b2d15de4954593565595fe2c145819651ab3e2ab29decb1b2b3a2c7a3d9c32b0cee0a74b2893bd0f46005c0aa83d70f6648e2b25c1571c3e592c2dc5653966a2cb40528abcaca31e9414d93bcac9f42d411182c913ad59361ce881c933f0cac201899f1abe3b3c046808b0835267e5bd89090ec6267ab25c4ad24712e9e3bf8f13174d531625a8db72a4a3594a628e0eac9301b4035877aac8f19a419582170259566e035821f1779538e91c8071029e4fea94ec39f11e92e1e334875f095a3594acc8db7298a128c2dc81572b3523d6195923924760d6c10f80ed00e10a5e19595a90806591c14b88310bd617b45bd88f5270648ec0ab89d7102e30fc14694e30d510a5e201890918561dc43b9814f253a30fc8ac8297170e106ab23c6690eba23d4b18c6a704c61a8aa65cb7b052a5334a65946b8b560f52837c7810f123f2c3c9906f163e2c743aa8a4b0d46468c391872504de0af40aa9631277e0cccb198ed5035e51aab22c3ef0a31590e8b182a085f70bec213563f8a4258fab20d5f7243d58fe73887c8ac7b1b947dc562986320dccb1495c29a6b2ab41c392891a69190641b86411071485e5658ac9242e2b4ab1dc4b5056158e625a872aac6f408c7894bb989661e8c7878bb9011d58d61998ed522c6379406455c386320dccae15633812205542d985b909aa3be4811860707ae062492496310972007c1505631896a0a74045562f86f60d9ab16c6e922ad3d761908f5cac57087491b827f84fe09ec170824a9f7319a47dc562980220d9aaf2c6eb2bc9589e6768a9aac4b1fcc72ace550fd9586e00a80192c3556eeadd8846ac47153419f56218f06494ab0fc0150032005c4cb561da4be1a0a745c3a11d15586e00b89a4ac330f7418d8ced14322a32683c6e51a0d585e00e801f066957066768a98ab6733d4442885f1186034c19f8343070e0822ac2c745040a2f22a68c3f32b810eb639883aca467440c91950598eba41620aec01b02b9060e4288182a8cb0cccac253a78c52094a02fc33100bd0c2e3b2830aa71b11fca3253438cea534299fc39b27194c8629c93428d7b12d435e5305a44e4cfa66ad3a719a9467e429919f1cc24c824d7d207135d248690389209b934c4c6e4499f933e01c2924c1572491004601d8010a417027c905415da60a0572024ca390091465e0149196ab0b200cad954a58a1252929fdc32b27f54d3e0c4934ea5d701bc97552e3846a4b8a02fc29d00bd4566195915880070cdc00151878032461a685c06f1a1552d62ac9584a8cb19c4a5a51cd866247329c9c01f27254b1600f92c49adf0c6c6b7508d86324232133c06b04cd1af633a86bc87730c6c1dc5323865a4c8a99fc2cd267d4eb63ff93ac9e7719dc79d4f938cda519225fc4bf1f254ab604a92aca36712fc8d9523f8ab248fa539c66714e54a9e19592a6a3df10f48f75227859a489ab0ac09d013e10a2831c75d20c5584e3c58b54ac230c14212560f8ece20da525c7551495583605783b6ac172bb45608f7f152558265768ac121fa2a4ab03c6690eba1a84aec86a283bf19a43ae81df0d4558165928b012c072c6cb00cb31165e494c5784ff1908a3fc4a2f55ff89ae1de2a73c72f29cd57f65618373235d5396a728b30abf715e455052538e5e494aafcc84f1dd257de2f095f69a0f213c83887671a0e20dc3358b7b05920b1471f93c90fe957de2f585ed16f631a441c82c520e741cc3fa55f5867e149c4764d079a0e1d9c65e55f3964e2bcc62b8ab6a1b7436c61b55b1ab622bf2af8c1bd1dc957be7298abcabdb394c55855eb94ee2a8291bc217246d57a611a8ddb86f6376c6b055e78d421a8ca368f8aabcb0e8441055e386e60df454755e185861fd2aefc0e306b5577646c8998abb7085c5dd55d9a8da1c166b287050e51575633586a0aba706340d181ca9a8b2cfca828d44aba30e7c40f544786420dcca2355cf87c60c6cae055cd8c9e191c0c295cb8342071aae3cd7521a91ee63fa87f30eb61ee2ae2c32122ce394a5d8caff17622c0a9ecd3d9164520f641e8afeab6356c456b55c3923a4352a23d44721a957061c480d9200b401486a55bd86e6) (ReplayFast.packedGroup 6 0x272ca5d8321078240f44be872f176e2f241419197128120ceae489cd1aea53a429b8e3904da37244198e15a11a2b1a6e4d08d158520ce8468832886709342c486f904da0cdc78a843315b62c6c57e8a3916322c7c57688470caa4aec22a89cd1eba08dc4b486870d061d148cb4bd388aa148495f8dbd0caa273411b87451eba25a48cb8686886754f42198aff160a1f543c48dbd0e5a3804131846f0ae2277408489a4886710cc45bc57515e910ce42389cd12d240f432a8e0108de15c408480411afe2772136c26d15b62c6c4fd8a7116322c7c5768ac7108e195495d8e01139a272c70984731aea240c92e426d84da2c044f98a3115fe2c145618ad70caa4aec3c495bb046e3fc47008433017622da136cf27218a253c5718b2927762a045248a0b15ea2b3c423865506e6115470989cd1396274c1368d7510f247f4814802d16a9253e86294bb108e27344e589d311e235d44b3890310f23e5c3c483dd1fe20ed467d908d014e3a641b981bb016a190c5e94691800a10fe56a8f9b155110e621f8b0284e72a745658f7f15bd077659d8ad3166a52c455e40f981f210e413981dc8d1b16e485185b284e710e407c885b1012206440e86e906e209cc30495c9139a272c4e789d312ce309c6f9887928ea51a4a21832b193a32e44028f310cd61a449d681bd2a5a391a139c80910324aac2b5856f299e251481185b9029e055c117807127a232e4271880506622df20eed5171c72595c8af94e92c0503e621c880901f209cc0ee45379c72581211ed4e9047914462d785110bd614da0eec43901f220240ee868d0c121894087857108de2396ae489cd12ce23945808aff19022c12472d4e91c722394358960291cb2c642bc8a9a8d8738e435896048d1b15bc4a7822f021e16e42d98093214519e658c8b29164e2bbc5598f791a9513a6a428bfc887f2c741e0c57515e508f65928e6b164d077607c843903ba2c0457f8b05160651ec39794ab139e37cc8f441dd887203e40ee823c86df2cbc0528ab6852f0dcc1bd8aa6847b4ef4a0e8e3910121bc440f94e906e20e7c11e86092b9227346ba89672c02531c35882699806423211ec56f01fe07cc84691ab06d907cea748d0e83bb10e407c8e39075620242c483a129d207cc19584031e0e508c40293eb1e661ebc07681f7043210ac07f8b7b29c64b3c48484bd0c121cb4ae4868d139a272c4e789691aea25f46f98eaf0e1607745948bc9166107763e187c1060213a424e893511ca456c5e081dd06dd07ce21c80f91c720e8474894e9101238d43008269100607cc00f8445087e110c3d7856b01fe1824a448f2f2b9227344e78d751be609d46e4823c84eb2dec2d48835051a0f5a11ec83f09ca4c4a0f9c80329d2180433c81e903e60a5c30486230c4a572400b9263139a273c2b88d751be603fc361823d16f616a441a883129ee458a11ece390b6e3a940a781c9026209d411e83c1107e37263968eaf211a2b2c5638833959e2b04b108ac88d871824ae489cd1aea38e4249868d077b4234183d5ab159d0a5e2b5856f299e120c0858835012a106c1e84269a9d20e8474888091c6a38e440283311e660a5c3048625291257244e589cf12fa37cc183872d1ce620c43468eaf01f645f4249870b026216dc140827504d20f2c179430787422e1c2f68b7b0b5203ec0e48b9d060e0ef413881308d1b53a4ae489cb139e25f46f987091d5d0a5e1988f330ad615bca67844108f6042c72d85eb16f6372441885b9060e0f2c36141cb84361aa207cc0f90cda19ac14b843910123ccc0ab81cb0c12188c31280151066387c1d191d11d2238549d6868d01fe20fc1ed95c9139a274c6ba896710f251a4781842306d206f418c8a8e9c3f2024335866d1e6604249d64833901210e407c866b0cda3ccc0ab81cb0c46189400a860910060a5c3748eed10320dc41d08e151a2647c44194e1596f620d414689d69067055c41f83db080e03f406480ff2b92273470a831915962b1c56695f1151d072e2b5856f1a7614142dc40f9852e10e44048805062e072c5808ac328f60dcc68880f92511072e0e58809100a0ccc1988297087220cc30495c9139a259ca348e1f0aea55e45784e1f96622e9e5678ab929622cda5c3cf29107e12a4989483390123ccc2b5856f129e10ec220810b1f5616bc2dc85eb0bda372475281c920e2205c9d941cb852e03e63748809100a0ccc1988eed10323ccc1d080f9129e18940e5810f0ae210ec3508c2b106620c4917494f8ad615bc2208469845e16e221cc80908720cac78a8ca1100a3c3c4cf91892ace055cb258c310c4a00548f0829b13ae48e41ff84ad174e1c9a21ccb87087211a4a8b4439970e10e441193d90b9e253c33a86772312419c70f8ef91709419e0ab8c310c1218946cd801507b60a6c4eb4dad859608a26cdcdad108d253e21c8b87104620244a7899510124f1c8c4494f90464f64a62872d2c6e49ac304894e9a430b345d3495b901238d24a7d0b91a4114d6270846c88732e1c6cd959108723b74401894f02ae14d461883d72ab6387a4a7c6770cea45aa21cd0671dba202440293bd2bf610e41998331129e256c4a9915d0149419e76e88090d7a201478786771e6604240ab85350ade30c4aad89d69b372e1c6cd846920ce4f62234c4691dbb3b743204535906a4c4c2568d1288d3)) (q (ReplayFast.packedGroup 6 0x41949338b34a0cb211c4e68d751d4a15d4556837b235d3a96af68ada9cd757bc5734d0781f21a445f1c8091ba51a460ee948d0c46182407c88090d22341c4278e6b17c617ac2f68b7b2bee14c463486eb10720b143f88781000a180456f4be3907620dc72f8c6902fa16dc25c801d003e11145f146918d221b0ca058005245a4a0c55446c38dd64802348d4f30d22211c4e589d3184e21e48c085cf0d8539ae0ee948d0c4a188c07c884f2bf23ba43758b7b0b4e099ca614d9786562014797804502ae592c3128565002a03241a9826c9773173c735453b8cda2652136c53b07ad07760ee826d1b2e2ee4404846898ef1fd43f582e5061d3146221933291cb23945774bb98c12211c4e6896714ee501458d41dd84da0774404832b01f23cbc7878bb90c12188c312898915fa2a54219961b134a06f4423829b13a631444eb498998ee26226e1ca77163531de53b857d1531262653b8aec84db365c0ee880901f2229c1cf881f0dca09b4b29941d28425074472845513122c6c59792d516a231da4c4d41d11ca15d4ad648e595e252040528aaa84db0cac7978f0f1446038c79941dd81f2229c6cb826d03ba1a444728d9713122b2c55391732aea2b32675c8451ada33f24c4c579153a2a34a588a9e83bb09b46cb81dd11cb2c045818aad29622b0a0eecd9701f2229c13681dd1012239458d8ac7163a197479448e59b2e03e4453826d03ba173c4728609108e27344e58967184e3b64677935691cb365c07c88a704da07742e78051101254642b5856f204611bc4a280ff0212042c2dc814f1d4a0724038813109c6137c1b888e51c7239ac79489b915964b8c55348e58dca4f4435048a7909e190490f85ed18d109b66cb80f911ca419483393df04da27cc5348a3115fe2a545748ac31e4610cc83f90d484db2394832869127be202478190710c12546477c8f0304da229c5658ac1131233ac3969570914f0c642bc83f31b862a744538a92a0cf03e483288e510123cbc6cb805120ce41bc30486230c4a428c878837120e22ab49418ac2a1e32024797881f103a501c3ee829b23462dac9318f33021215c2851cab125062b1a838c5cf108e32c44e689cb13a625a44b38c2710f233bc9439515144a2b2c5538ac927ee2b043a580131a322f2c2398a86a0df2024a8c856b0ade408c4a2810902164e8c02085b90cea053c9df506796122cb457c845527d141964278edca0831cdc5664d9781f21bac4048c011b2d3b26415882920ca1cdc9eb4bb986563c3c78a88052c962ee4046808b1d91365e6cb80f89e630c641b990be9e530c641f9837320b6309c47789412c4620aa6cbc6eb24023ca46cb49899e5e4a9c82089889e5f0cc4878426d953609b45644f29909e5902735c82719de3b6439b8ac89c4b2a545848ac31c3f0fcc5e14d978d2229de53b8bd395d215e45494a778aea52f2234c56b0ade251423448e5901219a4b1e875528da468c71285b90b6e5224669469195fa27ec51c8a7116462a6456382a386325342136c31914ed077e3bb86a081f309b40ef93bd054603e4a468609108e27344e98d7510f2363470f8bd304e715d45b741df84da03e4a468609108e27346ba8d8d01f252343048847139a35d41368b6f0546273c6f9827313a621e44b388091c3e1e246cb837103be4aac47295b10d221cb488c956528d2490492a84ae8d2351443e0852122c22c8a0efc8091032216c0ef9241095e2ff423786909c3f2c6c55a93251539365e15180f904da52343048847139a35d44e78df304e6259c4048e91285e2396955880928c249042578bfd08de3c0c348cd971a5909ceaa3950711ca09cc3c486909b1b50545714bd395fe4a2495d494f9ca62aca300caa9014a2b72151c26d01f25234304858905461bc43008929873e3a42300d3bd108e27346ba95952a8e239437c894f2a910a8e07c826d291a182442389cd1aea2dbc4e78df312ce014479784170c4a20244948cb9073e216c74892ab193a518498094e50c0253a4a3485210f821f2439682f5107e53d4205840909ca072415181312a5a04ba494c0f904da52343048847139a35d45b795070aea2396afe8b0090672b6c57e8a99158e0f7467644118a920cfa136c26d101203e4a4686091066545c9ec88471396309c2ba84109067216c374881888670df454a43c18dd20e74b15426d878203e4a4686250c122024136843311ca11bc2b8810f19b63632219c67b1dda0dc41ce843315b62a6456395a5108d10cea00884713a621e421986c3952a2b0c87e8ad68867211c4e98879139e37cc4e694e904e615e42194537ac162b52219c8f1218a2a4454789df14aa287454f8a931af60f744f08f7121ea08dc81b95b284db0f0407c948d0c122024219826d15b62c6c57e89fb14e22c6458f8a9915da211c32a837d0642416c7098941139a4aec97f8d75237109b607c84330df20f04a46824d0c1216241368e851e4e22dc19b85790f122a444948a1d15362f4c54944338dd2581a1e0c0f9291a093430488090b120e847488eed08665724a7489cd0a6e25a44b386c308de15c407f8833066e387c1e08e4796322c7c5768a6b1639387e57f8b0529ce2c0a1e0d4e92b9227344b38e991c72529c4b489cb07822b8c5948af5166e0c8422a8bcb12823c8439d9196878353a4ae489cd12ce3a6471c94a712d2) (ReplayFast.packedGroup 6 0x84a531c1a30426201ca03847d26e528de81c93112caa1154303caf50a231e1457941a384264ebc0d142b18562144456442b18562144642289cb282211a66138e888563562455941a384260ac436d86e30452190440384692ada383c29981a30a222e146af8015244e2842288c5110f021eb47f48ddf003242bc8c380670041144651b84b51465068e32090712576022c0d18333287e193a158c2290c82084c40384692ada0ac45d5955114c6010c3b084b500321eb451942b18426201c83893c7011508a610988070452229c15886730cde50640ab8b8508fa16e48118095094a181a23ec1570a222e12158c21304521b7c6628213100e08a436f847d0662229c92482b0982f01b477b447d842608a436f8807182e1e9c70286cd0b7211f46a74c178452229c1588213100e1b7c5d581ad02aa41bc2dc83330116110460b49d78dbe201c66586a104c21f3c40d46078c0e0a840c589d6845308a404a809308360ac26e7c33127ce084a6d6c6570f0a372a6b4c29107ad34f604a86918126106a114c213045219bc8518d6902ae14469148dce8453144410993d10db61b8c3488dad0662007c1098e0f20de56d4114806f204634f26d6c21327a21b6c37186910a220cc41098e0f20de005cada8dad14214f46158869106621444109880724932eac837c2131c1e58ca348c2130562201ca768213056241bc34894610b7216cc26a84b908824f449f4469184261b6c28882b1100e49240ab83cd0d2249acb1b8b6aa493084c36d85110562201c2dc85b309aa12d4b1b8607282e06249248690a0df14441588213100e2eaca34940702aa084c707906f0b721104a32546982aa51a25d5d33b010e2eac36754698426383c40385b30b723be426a84b50c0e010c0c48333280b09b492445118426144433394048a230ac41098807132a1442a30c2f10f694fc63c2872f0cae372e3848bf31089144640393c70a2220141e585b30b7217b46e595a308824fa417893d185da41f26e5c3c91b964b4404591e08a23201c021880527e20f2c2f685b91b961104a0342b18426201c28886df114e5544a0c8cc5275e229caa882130dbe201c9e8804327e2369422082b10b721ea40a786cf0c0e0b8427184db0fdd010e02180450da54fc62d785b302aa4cec2208044a7a3554453187a11da628dc0a78c0c9b4b229c81182130dbe201c36986cd0f52369415081551c1e3be41ea5191890253ba5acc47d16b1428e1098667132d383e1958bb29ad3084c33393f08a23084c403919128c21444aa896371c1e50646b48ef121454ebe19893e69ad3084c40385112aa250648c88e0f28c258dc6b490a3a1460cc45d950a3a046568c9b9844709aa181c8fb8df5054135a6aa890a314222f7600c80170d21144610994612322201c2f59313275e12045ee8d69283214429d7c5eb100e4ebc3378dcf28314ebe2f593d11b9e4ebaa30cb85100e4ebca0cc6710ce61a429d7c807100a0cc48c445118426518404a8093100e17ac236880506620ccca3293af08fa506428854619de24f44b1b5443a08a2bcaa0acac7159e2b0c560907724a5502e18c8ac894c755448518a110032005c0228a62a80f1b4c36682ef0f694db640386e304821b4a531d36d14c5501633793f10bd6373c4cb53f184262e144cb53e98f6a47229efcb050f0a2c0a87bd0f70f0a57ea9e8c5eb26262dec2f68b61052a51aa4cbc6730ce2194c0548021134226944a989970f0a494a6e5cb611b954cee3698da50d99464610988070cce14ec402833323134dcc9994edb803e49aca414e058a12141436649258d9e143436947e9a9022bc23efc8552bc911a603785df2675084e07c8619291a20249998469124a0cac402844301f21864a46832b26662024a6789450bbe178c8d885b92472055c9c18213008911a640486190ade4ccc42a8819103a533c4a286e50dd646c42dc93f108d20494327852d0fbe1fa49318edb1009249607c8619291a1904999846f27a22024a6785bb1c0a507ca8b8925288a4642702c0f90c32523499989450b72055c40494cf23624fc432093d12a2e11bc797918918a22dac395872d0f0238148c8caf9166a464459653d1901214ec30c8641266615bca6789450b76178c8d892410b72055c8f693d108764464374892527454f5e8be8aa4a77b197438553a3966a2cfc55e8b3b2ac635b47925357965a2cfc55e959f16754c060908648a5ff25a479052e3966a2b4c55e9505052e4b5618c965ca59f09b44eb833101193d6e18c8f5aa57718748514c4b8666312a953c7891a214a0e58494f115f1499e1658226a46348c42d9525595ba2b7c5718d2b15cd4906334829522ee1ca2917ce350de22062916c8511db947c647680a6a3d3446435084d700e1474603784d716f946ae3968781195d465e18c8ceca2fb2a745508d2b1535381642289cd139625a46138b5d1c0945863988ed8a2bf0494324515d928e108a88cc6a505961a82878c31906e6473a851d07102aa5544386808aa0e30244049963a9a7f0e84776464190a2178469f864126261374323506f812658ca3bfc06d00d61dfa833d47b160141964048d718dca2062441ca07148a29f44414d0793fe28f453a88828d230114020857283bb2b4c18c8ad3154a0ddc6b840f983ba523430480f90d2255fc6838847139a272c6ba8c2716de))) (q (q (ReplayFast.packedGroup 6 0x2bf45ad8b18a05f0f8c81752a18cce4a82a37cbbd043601c21efc3df10c9012e181804aa8d719bc37189a0a8d30fd46835465963a2c645638de115611f563ea8b04a28b20ec8a288369c8f391c57e522ba45616e2a30ca5d224a2962a24c94f15b9510e55e874115714ba691392e8a82f2cb463f8b34a82b0dcc1bf8ad0a823030486553e996762cfc7958b34a4571414220868c980f085c9154bbf980e203a52dca5b177e46ca9e8d4f522e24ba29dccb3b0cae2cb29c6ce5f107d4bce338867301194bb65668acf1d722b4a969c24d26154b3693585af0b6612b40a48ed328f94aee10f9014a4f71fec1db5253a20600c4948506fa0de2b4a914c66d042a1a8a90acc2b00e220fc16486a2a3130e6c97251459ce645128b6d16d1075461e5968ad314762af287bc6710ce6022a878cf53112d42be59f8d531579428e34c8262a0df517c57350238662432a7bac66708c214ec402833300853be659c8b2b0e6e2d0277bc24127093b7696684b90d1a01b47ba400f902e098c00787749d9306ec2114ea18656523c1ff82bd07ad39fe2208f089cfb19c44024dcf870e2a326d2c3f321e134860e4818125e531663c18e7e9897007400f83351e1d2fce072855e929b492c078839f129a0e7c5a38263103d26ee1f189bb11f1275e86289bf138a23c443c89d708391a4e848872721221a4c3954bb9873a49ea5d8c36918b24dba5cfd57d15bd2e763498262947f003c7ca49d787e60cf24d1c32f176526863d69214932f2eec7d5822100de11924cac8511031229e7028441267519e61098a3f04c515a63d6872a85d7195c92942759cfa389a0d1c2130346019c33886730cde09d40aa81b1132909d61758275114e084c36f80670cde19cc338880303461824403867902ae277404a87a904da15a44cb86d1010e275a4cbc56501920d4c40f4569982e3be42b446798cce19cc33880a9134226944a989a30b9e596a175c2131f9e09d6109827500ce199c175899702ae19bc339880313ba09b41ed821300ce199c4cb86bb0dc619bc32981a30c12201c5ce84030ae203fc0849655173e19e4425944d139a50545d5cd7521192e7e87b944c8d8f2fcc3884679a07219e2175c1a30c36084c13a86e300ce200c30482eb02ae005413681a30426019c333866f0c120f6c3638b9da83e4622363c8510bc24c4c5d08d1285d7199c339867101524b4c0108ea112a509d610980670cce19bc33986711006194c0d18609100e2e7c17586c70a16011497d81570aca09b40648819103e0f6c065835310b609d41b88d130926211c4e68b9d170e41da5cec847139a10e44e5897d0e120c1c5c3c8f1136d0bae10980670cde19cc338880303460bac04a808f02ae277620d8d4e85d70bac04394610da10bae17592fb0da202344ebc2e718950baea2d82eb189602324cac09101160ccc6a7490b99ae005a35ed0b507ad08a612295b880cf068c109880700ce1b7c044822919ae189400b42298426201c0d180670dbe022411487a11fe618945d5890b25f508a6109880700ce1b7c70788a7034608a4048861d02aa373c02186bd08823b2c8118ef90542123a35ec2130346019c114809102aa06c445388070dbe383c30e80890c121b343698da50f0208ac12285b709263ffc4eb8843139a272c6ba8c2712fa1af45d88ec9177250cc5638baf16391af68fe8ad28453201c36f8089175608a402180150c82312a114c8070dbe022400e906e8113142c28786cc80cf084c403899500ce068c11486250426201c40280890d7a3b72044c2130346201c9e380892b4651bc9b9938d21462e1c5ce83d516f627749894b878426201c9e385a90b5a2e1c2238a3f89c228fa4eec4a90b6d0226403906e80cf084c9d782131c1e08a40d188071dee1b8c36d80892452348403381551b9e022c25a8ecb2c6e1c8c13186bf13b9019e00a801900cd02261098ef70db61b8c70782290346201c91480891a4328443d6829b0e5616b425a8d21259d022630e9449002a019e7f480891bbe42bc0108781230e019a914c1a304263bdc36d86e31c1e18249ab90b9287a50cc9148acf24932b34acf8aa6a4534d5c85c941f16b946267fa9356a1470b9c175907ca0df4dcc99d4ef7973e084c403885b1031373e0d781b12c69357e413882b0e8250ca6a7d64307b12e7e30c81a292171eb414d872b189612d402242e185ca0b84367464185ce0bac367447d8c7a2062114c6230347084c0d1866f100e08a423e9418845328dc10941a38452084c0d186410dbe21543d3852d0fe61fac163890a8c83373c3204b59960a298e550857d15e928de24093328c83084c0d18229146e19044038a630db61dd41318b5928ca2012531c2130346201c70285b902ae462251bc4b30f564bb48d885ae8347084c40381a30dbe2f541144511852a1d6c39241a39b9e068a158d25b2885068e11486410426201c0d1847d2b46298c37186db1c1e08943ba941f0562353c9ab8a3702aa0f3ca378b9f0b7646c441382cf138a0bd443c8511159e2ae41bd91da8a23209c4e08df3137e25a43e190392622595422a8510973f53ec2d782cf08824ee251bc80708fa568c37186db1c1e089432087750b7216cc22091b127d20a34a7b83d4856308a432082131c1e068c36d941f0dc60f6c6a78b9f0b764d5c41589bf12d228dc1584d4f9766) (ReplayFast.packedGroup 6 0xf8c4164fd79c9e1f3c8ab4f43a926157a700ce77192a024c9644cfb863233ea6f2c3f3148531068b18de507a5307e2f8916c8acf18647a141ef908e072e5d589cc821b43140e5860918ca03fc0f791810b76157406586c91c02307c08641efa06226fa0e5c1cb019615742dd8caa817b202405e855d0abe137c233801d08763d3c08780f5835e15aa05ec1ef0c124ccc63280bd26f603d421d806d08cd07be62080c11012207c1b880cb1fae07bc02789b707e62c8c55281bd06320d0421381f705ea09e4285c22b1af507be5609637151d072e86286c9108e27344788567021b43148cc841c81832024b15885103de207c9008c0106e204340e5850b0bf2179c41a80c1100619c433992510abe032ca96950f18ca120430486271daa43143648847139a23c47f08a8f1f6a2a427f0d6332c12160cb1a8ac6818320244028fe10112189c0d793c508fe119c2af80c126f53f869998c6508fe0314233937a8d9324345fb89111aea3f82285c1cb03de4804b158809103e2144086804f180258142ad855d212243a42858eeb08761204233806d00de03d492280c10c4e024418882790d922012775c5710ad606bcb05450b84c208f423392511dd508f6036806f01ea006c11341cb83de4804b15880910a204340278c012c0a072c333846308c2546c2ae823d18ca4f1428596210436084403880e91e655886230866720c61a8c7ff8c2b0ee643a4074957d0c4e3ccc9a380910621546e73188311dbd08f6a9692c9042251ec11f809120c61ed49c2410d901207bc40f837118024804b1596052a36072c2308e77021a1574b1092c8821b08bc07f8e63106a20c410d92290d46418c7998803021a08f413689dca06335d470041cb83de58ac2ad8e631062072a67dc3dd206233eaa8dc1ef2402202460081f2aa174c4c81183d29c0343141b4444384da106a19ac1af259108f686294e923c507ceb11960083df58acb0286e90dc607bc99f8851101208f4731855b0aba39dc07780e501fe01c4270845d1e6607cc797938c83e707cc19a8bc6877b27344224335a9d2110c70a8be1077908f64288809047a15c42b580ff0212042c304833529d257244e689cf1aea37cc2218bc7077a38525e3d08d159d0ef61de8d2888874234560433580d62d8419a82631f290cd60358b611e86189c283830b178d08f60378851101211bc4a2913f17e6156c4188335047a542ca6684431e6508f671c94e9047a21144e689cf12ce37cc3588b3116362bc459785210e5e1f026b4c3311ad10cd6037913f0ab620c44a2846f10122f1ca748335003e120c2858c6501fe38e442289cd1aea259c358908d15950cd64048f33066a110ca1f4bc79896542c79941ef8dc658ac40b86e910a25814404963b0ab658047ca8e63106a20c4a8d880303de31942b886091e3211bc4a287231c722f1ca74963c978f2a7454d8e01154107beb1d855b1cc61b8cb00962b102e20d4a8d88030432202402781ef1f2a294c37488512c0a336c04881af04964ccc13b846f178e38e4b208a9d09d22a7ab20d4e92c7a21144e689670d622c3c3058b1aac7b211c4e689670d622c6c2c18af0ac771b8c3749623ac4639dab1bc583158d58d61c48fb4ac672b6c2c18ad4a1d3223c2f390e89cef202473b562b9012361c40e8e350dd21b8c1ce96012c4639de73b8c64ac47582cb10c093035e586e64a9332ac174b24087855d003a17e423356058dd6580e4278d86ac0320242af937b017a0074ab4cc652ad215c2317c7430c5d57f641d87651cc1408e1999022abf7080c3a09148abf311cc23a8b56855f2f243e18d89055e093ca9855f795fe2c342de8b18abe3385c58b8b230b7a2c22af7c8512bdb20e441b84051cc157ae3328940a00b0fcc802532fa44e4cbaaddc8070dc6206a702ce0509712046210842305ee2042adcc803088d56c6635925b03fa1ec461386571c5234549fe833907f625044428fd9215956ae41b84dd0ca14bd6079839f25ea04c27d4cef3012a0b947d487ea9de73bccb2f55a590a220e441b95938bea45c25eec56f02162f72ac5c32b06b648ec07982cb00e14e6e334875d2c0e4e6c28686bf0f6e25146b2539b8cd21c8c3928441128a51b440586dd0d4e4e6c4e44cab908e32ac8c051dd87e633bc86a91dd13895626ac9855a83db07b44008803124a1b3c3d687151d96005a6b7cae51ade2b429c0c66922ee1a9c10f8217256e13540384d41a7023502abfc00b2146156c109557d8cce3b82ab8d3a90ab5064e0c98368aadb202c7ba5567963e15dc5825565a8ea2c1a34dd26f0d3626fc55b8ab3155625a4535555b86fa2a8aaa8c21f0d4555262dd9328aa4b1b748ab55198322058c83555058e7a1cfc442499b8032005400b899aa9f71c041da51b58e8e46d2a76c1bf084d539e181823120d6109a65dc94119760d9aa72c6672735538e47880a6a9a31b8c6a154cba9524e0a1b2c37306c93dee7bd80dc8d1b055434654c58ed61fba919c6670db21b32881caf11f362ad26c9cd93152a15dc54c4bdd802a2f7272ed1031cba48caa40c78d290107ae0f58244a9872bf456190fd152952f611a825aa91b2be41758b2c944719cc51151e7a35a479aa43c2bd0541521610e839b06b10c0618087350f85520611c8898a8fb1cd417f87c2a8f719cc11f8924a8eb2bdc22a8b2a96b7)) (q (ReplayFast.packedGroup 6 0x1a56201832b011a2424753835b1402204c34a880498a302344848c51185603cc500869f0ac53146628808d1d4e242442790f30ef245ae270855aa1e740c45b046d58ab6157427086d498a302344848ea70656100c037806b05821dccac58fe910263e549288804811b3a9c870832b080620c48d3918f21e6398c2fd82bd05220d640458813011a201476a8c50a1e7532c0f282bd011643cc0c4916b06b619ac4098804a1e7022c07b807106b6455426f88172ba93a9e201883b1d4e43cc8d3c5e703453a9e20188391076138c753832b003645ac768807122b202fc975516b80d606248aa50f3880620e441d84e31d4e0cac8c782c11cc601c4a65818903ca4552870c32b08060e7c912835906b6068c07680e31fd20af403890e11072138c41d50e18656100c1cf835b01da48940d180e31fd20d640f282bd011a02441508b61011619d40388093109e12ac39187b7011f3bbc80c90b4811b0cac0ad826d083636ca045c08f011a022c00a47af865620143d786750216056c9fd4fe98656100c98c92469d4f0cac201883910762f94615877302fe52a410b93fa9cb71d0474f4ddf881220e26c8caef0e5e2bca4d2cea715fd266e2ea873d104d23561c190e0916b1d7433490f286230b1c1884099813257b23dcc5a30986209a369c38b21a9159e0dc842284df0aec13c409996f257f2042c235108a34444e687f924ad01164228f8d23b500fe18d931c803317c4774401786e60c6480240158032005400b916b004322d41bf8017002a006401f8021008a396c8f693c50c12527404c403f916a005c00c8015007e26942bd961e807f005c00c8015008a396c9e28085116a006400b8015001600fc31391ec807f026400b8019002a396c01f961f0b0e1ebc8f691ff0c122d1c2ad855f1fd24b042f880cb06320de46ef889718de469c3c087930a22266a01fc03f23fe161cb0f403f813209bc00b8019002a011401f8e5b11aa15b2137d1ef24963fa400b8019002a396c3d791ed0c1215741bc80ef18de1e043c98f391335021645a801700320054022803f1cb60214b0f857b0b02161c3d791ed0da6269413791ff013215c440087b92cbe118c46a855d2496032c0778fe9242a01c42b38bbd06f20c646ef82bd0592225c1eb91a691ab18fc46a47b98ab6157c9bc863f258218ec09787b9061a3642b2fc019002e0054b0f858104de47b430c857b134a161c8ff8e5b0c121ebc8f7846723ea17bc9258fe906f231bc3c087930e46266a369c7af10161b4ab2ec06b052a4b4294dc7612535591668182fb2c8a10a2b2bd6571039596e1d08e352caf207c375885aaca739dc2af564f8abe137c2ae564b81fe18240f74ffb954a2f547fd8b22a83331a49b1c0f32229254eb12895326c501060858109121601029c3c80b0d9a4e1ca0c4e55999a0b843d48e548acb202c2b281af2675590e044933b035e4f125b6c3870606080c42383191af6273499b822d12d223c448e83ef07e23e941a0865916d959064048cb881eb0cb466d937301e958f61cf92f501e2462ab1dc8070cce3ddc961d2c30da54dde4019239291e1b541eb826d0e324dda90dc80101e6486ab1ac4df06be52a42ac85fe830b191c3278185038d276e913818b0cea276ab19d227031619d435389db89be10f44ed8070a64311842b092270d4d002600480af2642291c279849eac5715742af84630c05582e6f68c9d251a3ccc23093812125546e404855b0aba39dc70092c929af18942b554d3a1465092919c80925ea25345a3924b22d3137c3014f1da29245a24a9c53100de0c3a054c06b0c050126889839d26f60e7c1b896051f9e010c36f8807009202a44a989fb147229c458c8ab115322bb45859233008e26fc4dc89c5184e25a462e8d7517ee21e49b38847188e182430a8c6501fe416c1b687f90462484c5aa881107ee21924a9c6df00865814889839d26f60124054839f12a638a63378e0e92a73c747148a9712a62a7a714cf1d1c523d8e2c18aea9c53306c4e58c271c523d362c18af29e3b2a6c2c18aee92a71cdc50240a98656383c9f386711e3a272c613882b07b63d340548e2912a53d36b278d949e3b383c19593e70ce2211c42286090f02535c87b80eb2c9e534c4984049a2260e741cf83712c0a3f3c02186df100e3d8c2c480491e9a588c78e4f4dac0a010c36f8807104e3d343968ff30cde1e84a8d84410e45012658c8adb00922a627b1d113100e0e7c1b896051f9e582c7b18adb2c47309c850560bac162a5c54896218c16547ab05c58321b62b521efc3e107bd4bee3058b16a1ef19cc87b92f3011e4beab02c6df100e3004b02560997ee306ab02c5bb26f61b7c40389a7241e157407593e71e654dee9bd86df125229daa8dc6df100e3fcc3378f1513460112a49c0b51ebd0126190837d2466547ca2a89bf09f235d48dc8ec100914dee36f8fcf125249164c48afca4673d8c4138e290e5a2c7433787a114221b3c0f58724a3330cac427921f080620e463494a90d7b05fc35e519587ae0f440d491e0a2db2c3458b87371621455e57c845516593f5e2e38cae8087010c10b86df0cce2ef4196801f29523f5c818c0f30ab93f5e3338bba8087010c23f86670dbe201c9198fd7206143a65298070999b0b8466650318cce46549194fe1812a0c3a021c6df0cce201c4d18042905b) (q (ReplayFast.packedGroup 6 0x2e8426f88b4a59f1b6c8f44b73a59e09b40f88b72acf319a435086a30e0a27248f7d1ef0a121c92199c6691e5e32847d5833308c2022a7bacf751f551e8e3d187a50029231e4638ecaaa27214441b478b8f16544c3e056778caa196c11d4e89908a337c4e585c7184e2c4c7448b0c889b218c226886491ef0c6465388f717014bae19583d6a2cf0c848b38e509deb1c9428487289b2f1eac77a46918656365c348866f1765365e404832b053609b41e882f1045e4bac1af8d9706b559d6392872b09ae12da6cbc09506563cbc40285710446532c33a8d9700de12dc7a852eb865609b440480bf1e1e3cbc799469190120cac0d490b5053a0d7c4028675011602fc1e98691002a498c97556738afa2bf2b38cf5b108d0d4e91c83532c9d599e077818b0ab958fe1818254a43f4c4c42785f9243d564e404848101124cca6dbcdb709a6485484842af83b219542e285c9055e460cac98686855f56143a282aeab27076418c95309ff34874ac98c3e9fdf093432a8539123a0c5c4b48c8512ce529c22a8bcb0d061d143a18ff91fde59bc2ba8ac69ff3074c2de85c914e254c44428c81063e11cc43348619dde14e422a824d0f7619ec4288a13151229445528b350f12195442289cd12d2259c48e86830d0e505c0e987450e8611cc7fc85c90c5e2184a984ff9923a0c5c22a867b2cde485c7f7c96912961a1c2ab81f7019649fa743cf9700c2216cb3345fd95ea2be45778d2b15e111e60d185fd00c23fe4b1f84790b76068c2fe8e87109e2c2c29c8fef163e20241d08aed1dda3bbc58c8b5b16361e2432a83bd2cdf25a44a5891d17960cec2ab447994ee58fc40481a30bfa3a1c42785bb07423bb477784790c163f9223cc1a31fca211c45b8539139624ec2ce89cd12ce15d451689ef15de2bc432a8c81213224742788431063e11e2b1fc809034617f4743884f0b7628c453489f315fa2bec582860b22360e8457487d51dda3bbc57f8b010caa1e24709895f108606dc0dd89cf1be64044b1f41a987ae0f440d4841aacdb0e84777566b939a306a743d6671d0e256c54a566995fa182c57d5667901238d44c4566586322fdc5b1891b108a47f432987810f1208ac9548b1aacc3182c6d555238bd2084a935d3530aba424c7f4c0e901153f2e8938c47076e06647f48b54970b49ac5c2808a9cf719d4a1f4ddb8cce332c35184e11cf51e567e586db163609344b38d7525be376a30bc29d0c2d09be32f8794841b08341379522a7bb4f745a0565f802a090c14c87ad05e5589e33982431e7e1b3ab0fc67108fe5866a77861f0ac92d362338b4d011515969e2856529dd4d4e9609352abfb068432455d58d461a8410f846300e1568e07985f30ab903d640586672afa37b407a54fd8f0a2a7a6c9cd9329f908a61148014ab17143c31354cb8596088a9cac08926754b9636e92e481eb03d49ca52578cde135c9579256a93b182c57654499632182c58653fba40e27fa9e8c80106b1403e3d68014985f30bc551900f160d4e56405832d26e615c29c1c38515414b9633392e4a6ef200c196832f2b454c763c28b3ca6331384271855aa5d706c42b552578e2a1b324ddc9bb1ca148960a485b6a1931d6429787ea9e272c1c2e38b148f4f1ea43d38014986330c425986230b5e05fc3d5866f1de227548648b611e2547fe6138b5510de21944c6874b237e1e7c4138fb1898a389a756c66f1f61145e19087c10f86145c75691b916a947b65fb8b63108e30646965123a2462dc28d3c0f12229422629c90889ed7137c0c586029c5f0c845b1923d0d5a08dc7ec891a82e307f40038e2f067a05c47b54927a5ee249a8c7c0ff2789368e01c803b1b4543ce2f8883aa1c31b7c371807a9fd3218c09f83b69d4f14842e08dee9be318840874dc3abda30ac2fb840710753656334875d1a2720dc3508c5189be32f261fc83b0bee3b42498c33707ba0cf449896191e450c5618a8aae9027214477487570bea17dc73085e110720b1415f82c10f4a1e8c409801497f706846324813901218846108813034237c2500cad71522267e2be8ad49263589c57f481390a21f4c40c42c18e4e2dd43f884450a5a12da046cd75123a1954a24406188060cac030801b003a0b0404680eb22aa01bc34ac4670abd0236160808d10261aac03090e10656100c49895b704da2024402841b01263b54931939485830cac34a81e900c2006c75388511012201465082c101864eb2160c32b08060f5c9fd806b0581204e753885121c20cac404880510261a543338dc2902720241958061100a07a400d8ea710a243842018813126256dc07383d705824fec3378dc2858301bc16085ff121124c60f4806100363a9c428832b08064554037806b0bfe4f42409c08d00c220240f48ea710a20cac2018d950182106485a841b07ae02540618bfa8d2b018420180eb1b2a087c731855c83d3018400e801b0346469c5c28d131262267c7ff408d80c2006c1958403187e02fc685915480c34384195840318a201841ad95b704da36cc20d8ed5035a3192030cea700c231440d1808d1212213c1958403073a204c0f4938300da01ac9bb880483d30cac20182cb216a088c92383d7232a3fa400f81e9035201b4739841b0e56025425b40618d2a023448487730eba100c6288ea721c256dc9fd801f0cda018410b88171775) (ReplayFast.packedGroup 6 0x1d746398809132a418c6a88de7103e32841a381e72822408c44796789bcf19a43ae86a120c6581ca3680611f153546334875d0d42418c230845f087a581c030968298e7030440486e92402265488d80c110121ba44ca920113112f6e374866d272124de3749201009e0f0247bcb01277a2c0a439c1471daa0f4c427c1ad0ad90a2e06088090cce0a2c9e3884f2726022a427c28b00c2030440486e9132a11e43339201007e007c23f8f0926da0e34333967d0eba117c66c91d109c90e36a2d87b50126381a145c6670dd203041c68f7726da581c145438d871a1ba440486671bfa48043c080c108fe2eec10e8995218a213c4198bdb11d9213e06086e9240229da409cac315ae0f74a618c731c590e3606086670dd211fc5dd880904c23bb2145c03f1012516c2b5426b865e4dcc96141f389324c320c1c183007f354414581f3007e580c375826b109e2bfc5748aad2c822b0c6718d34851700fcb0186df1aa22c020f9c28b2c061b7c42781f3007e4cc4580428b83e60a2c4279330851707cc030803f2c5e580c375826b15fe2ab454a8ad7251219541c0916683e700fcb1796030dbe1bac14581f3243e2ba45568b01152a2b0c79192890caa0e34023831910e507ce01f96030dbe09ac40981f31601204e862828b007e58bcb0186eb0caa23dc5748aad152a2b0c7919289071a204a47bd6030dbe09ac0f94813808e21ca145c03f2c061b7c13581f315fd02362a28988807f151401f89892c061bac0468aab007e2a4c1c986df15e209ac57786552c5e488c17c8ad4807f580c04686df04d61bacb17884f007e466447b403fac8200fa046c809126e023414580612c5e580c36f86eb109e204c40e83710afa2a7454682f91521204e32a8812926f023442796408517018414596030dbe1bac1358b2515ba2c344a78d75139a306c8cf8b1890d315f454b48138afa2a72160c57d151d023613596030dd61b7c145968d058258bc427881314062b2c5928a41156a0c6422a951104061854acb808d173e0f7448288ed0a860edc5b18659027e21a2409c80904d6580c37586df05165a3416086092c5e213c4098ac928162acca248375046a488ca58808d15ba2074593890507ba459c1d18ee9076a194c2fb828125a21f4c3d181c31bcd204e32a96032c5e1bac14b8813154e182c11a8ac722ce488c55f4813ac061bac14b865508aa1b7cb17826b063259ac4f18a590c26182c3fe8937156223fc483922306ce565c1ee925d102657cc239849b112559ae18c8297046a59aab46cb0d155e2c3c5628319046a5a32b17c28b2c061b7c375826b109e1fec6a88f5727b65a5cb4c82352c5e590483d968d86f659ae6718366ac5f58bc29c828b1aa2472ab17d6030dbe0a2c6a896992d2e09ac9ed86eb15f63d5c3fd87f72c5e59ac47e8ce315fa25dc83d968d1ac159aeb35962ead332c3c29c8b00ad2f2bac29c8ae8a7b72c3429c8afe9eaf2abc29c8aac9dd72a5429c8a969aa33544135884f1012590440e82c10c1231942b581230aba157c2fc913e9aa3213cb0186df04d64cc40f942c58ad615c477581af2592157a160c28b2c061b7c375826b109e35445648ab3161a2c9411a94b123fa2c9c6ba8ee90eae273441c8c1b109a062c58c87811cc217d415f82c505813546427826b2c061bac36f88f71aa22b2c55a95111eae2b7a434c8092612423440e8869074622a49ed5511ac061b7c911921f163615d45804d519aa25a5c32a837306322024b0186eb211a2e0407f969910262adc74a89cd12ce54442b856998516580c3758aaf000a59c45548539243e2ab2b4bc84f04d6580c37586df11ee2a9c7298abf2446487c56385751585354632a96030dbe0a2c37588fd1aea25dc4e68d51158a531c60d917310262b1a6a8c84f04d6580c37586df11ee35d44e6828b2c061bac6718aaf183621343c98ab110262ada671c8fd12ee30d447c8c6b0caa08d468c8203276212145f548f795de2b045558af10632080c1ba823506ce23dc47c872d11de354441c403f95de2b0456a8aab007e2bc2145d6030dbe213c14582128fcb338c2f887e52229487e427921f19c5472e5758a970afa2bea83dcac50a722b0a064c0c9011538fe07c85b70b66141c25c86711c751fd683d8ac889b72c7460d8b10811b4314478808d173d09ae42786e50ece1fd48e587ff103620dc41c818b058a01c426f84db1c7e09ac63b51cb8ece1b944278d1298a3314441b47f58ece1b9442787f52d2e1b9442791caad2f336465e5695954e3e6c5604933958229ac56144bf89e60a2447189330106185425f5121a242264ab49cab70e6e2acab48c4610d4d347e2f88d1ea5874b0c3664f8d98363e348725685865a5a12b3dd21d187e489cad250b1acf642c26b6cd6d1ac15a3e23f94e4abb7007c33695da927324e42ce4fa988be01c26a1c6e91a853bce7798fa9061d37663338dd8acd735d4b35568d8f12467c5825635ac6a20fa073c0e701155a2e3b99550ad130e7c80c562f955a4a24b174c3d87260c0c1f18c3d189d5a1e404928cad0b0cac19792b7087a022a9a2c39f26893e1e33487551f0d42c6334875d17ca20dc0c58071059258cc85856838cd21ca438289c9262611e486b5681a626435ab3fcbe11f3559f633786db2c0e418c3ae806126261a8441f946d08f23e2ab3dc763106e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x25f44c982eba7d21f042908a5a85cb182413ec46f266509ee3d386d0844f031c07b966d0dc602f430c85dd20a9056608589f4818f031c1d082e4818f068c10980c702b21b8c40380c3009e09ec17a822706e22f54a799047138a21e48ed841c84f7013c13d81a3018e084c0ac86e3100e030c13e827906e207dc5ea94f313ae411a13dc1a30426031c86281590dc6201c06182ea844f068c10980c7218a056437188070186089c13d82eb84562f54a799047137e27146ba887923f61072113c159061a084c06386e3044e097c33992a90fb220820acc159018e084c40382eb0c3231b451b8d3a85d7030ca0f81a3280253cc82389bf138225a46f98e4717a614843e093df0af253f2172ceef042507265ae83f32bc636fa0acc21302b2007c5a486e3100e4dcc496936d071905661098b490dc6201c045947b047e1b3c3da809102b2030c10986e3100e51ec11f86cf0f6a0b943c080c70346013c8b2827d04f20dc40fb90c510263c64a0095a105d6503a0acc213100e043c63640c781ee084a061c1c901862dec4b280c70a6e10240ac8219073a4fac1b0832f26a910e6401826b865a09aa0acc03f0392030c06385e10871031e06185eb0bda2dec01f81c90426201c0d186db0cce1dcc3509229100a031c04494070876334a063c0c708760564a0340c79c0a022c06385b88a6f07240d190c5018617844b2803f0392068cad094010a6e2b841758ad68a6f030c2f08965007e07240d195a12802262488d82eb8f0a14dc1758a6b17fe20ca4c4cb1d153e2c0c7bf8acc92cb26240618b7b0392084c4b284091346200caef8b489347030c5bd8965081200fc0e48213100e2624783880513464ddc71f93c126e653bc2d395b89c7f1b6cb454e3780a2462a4b2c0c30bc200fc0e48213034659b44b24989818617840e481a3007e0e841cf8965800a0a2a25cc1ef159d11ae2b791790251030e01f81c90426201c0d180c308d621448598cb9228911ae06181c90426068cb36846b0db6199cabe89292c2e2eec0f3899688d70724061803f042659b421cc43927da206c25c89a508d5206e4b28bf71a5d12e672384b90f0a29ac71b4439839210e2145cae115b62b8c5548ad50f0a3de469740c38392084c06180f70516214440d81c9007e2624b2a4e37acfe2aca25ccaef15e6567c55540f7900e48d2061c81b0516214406185af0c1200fc0e48847139a25a453b8e46818707240d180f7003a084c4038e370972141c28285b3018615ca71bc4d72719206e145885101ee072410988070346199c4d18805018e16dc2d98e3f1ffe01b4967428b8392084c4038e370db656a440d828b074538de01f81c9034620dc41d82cd2bfe16dc0998e6f0c120f6cab0943b1b034c1c423446b960a1f549ef8dbc81ef072410980f708d6360400f8b490db6201c718c80503ce2eea6c0c6db1692201c0458ecb0b5e11fc9ca428b83920a2c109446b807e03dc2358e731c6e20fa5a4c6710ce6022a235c0f70392084c40381a308d62d2473e808a969303dc0e48213034611ac9f34a238ce62012453c39d169103de01f81c90426201c07b88a70952022c3398e31107e068c72f9377100903de7188837102e00fc0e482130db61b8c41f9513100e3604a7a840b095203dc9bb8a23100938c601f81c90426201c26b88a70dc61b6c3bc8e73059a20ec428881725b2360601f81c903465652453c8a71cfe43dc702492d88fe3c22453c5090f6a510404892f3114d07a60c382c906ae10320e4c1c91f2a52d444741c98bce07a40e48acd1b02156c44780cb01de530c593880901822adc1c382030632450a0e4c1e9125a072401f8e31165207a456785e70ab6223c072880901822ae4799808b290610ec304857101fe07ba799c55b08924ebc9638b309c63179c6c0855b111e03bca614d8183d224b62f38e308393179c01f855b08924ea40a794c303920304a0e872f1b02387449695628393179c2ad93a9029e530c0aa930f10a2072444781e921c6055c40393af29063ccc304867108764e5440b86e300a204bc07f81ef154e567c56454c388c630ac98a530f947e068a910c3a12b7540969878e630ee648825d3c03f174d3e5e4288dc285db0bb412448b7916e40f48128f970c5215d451689ef14ca2baca4e8b6ca94b0014a5d94a2a91b1eec953807b046a2aa2858c81921621bc2042c6ab154e41e4042545b86321aac1b992e31a220fcc944823519be171c557539b937227145fb8879108e311c4228427235a18543c8906aa7230c649c0c38723b94cc618c9336a61b0e1c5af83f32bf626fa90fc57d153d48462be8aa0a3a7243c7c251d18afa17f28cccac3226f15f45604e578e920fd472b4dcfa26e373c547513787120e4c55350cb951e01ec5484f8b9032474c40e4f1990263c6459f8b3b291a2c8a78cc9d71ff924ce567893315913c5e58f8b1b163a2b1cad78ab09dab2c4c3058f169c7b00fc4288e61226e20ea703cb05155a2c0c60e8b009aa329dc92241f198e6202401f86690eba0d1c36d81f10426354485888511c0e1d743348945116a38f43914e078ad615c40d78f190c4e141c3914d5183e2202401f8061273632842b58571065e48420f8c3470db61d74404803f194207c42ad960114a601849c041f18db619a42308e77018a432c0f8810f0e521c9404894a4868f) (ReplayFast.packedGroup 6 0x204a3f3c1ed09461d843f3471b8eba17b45918b410e3642aa3f3c669124e12d43f3847f291237d42b449278cd2202c409c805193a483238dc1ed0ec245dc97b903083db303425185ed0e362b6c0f680048e37204c8bb8b4d09461d540f690cb0b0a504a0f6c76110264bdc49384a30ebe1d743349209148607b4108823f03ea1c6ca814a438ec2128c409854b25ee45dc074c08b01d21572409c75d09461cb45a58813181a2d045728ad1160e2a8c1f4831b01b20ddc5214c0d8eba17b43aa892717e7216c85948138bda128c409950710261d542f684a32949204e5a585ed0eaa2fcc4098b2097e71d545f98813160d2fce828875510252e9e2bd8ac0969717b468449278eba1d542f684a322ee249c5a595672ad650a4396878921b233744144b4b969a3c32493c7550bda128c4938b3d15c62b3c07c82530dd21ed2493c75d0bda128c8bb8b4b169a249a5a5c5ed0ec22d2c97b951b1e152d2e3ae85ed0946249e1098b0716822b945998b2115a21e242e78fae918f46c446348a78af62bc20a6c14d0115208691b80e706b51ebe56b8b0516020c8495345ed8ec246c48bb875f0eaa1864a9f85ec8d7f0844a9445ed8b6614cc0bc86488a9712d423089268947128c2a581a28947128c30c854b199234242a5d177029e1d8497b85b7096a1c6c81183d7278630e2251d177029e128c30b818b0b65128e8bb814f181a408c3b0875d170a128c045922703125012251cb85096616e40bf815700e2128c04544b98fee209c2a58682865f4dac9cb410982120cbc5828af50d7e2024084832f00ce2cc471a8cb921622e9a084c067065e084c5898b05167e171c29c8af509722b3c1cf88090bda04244238d9b2a3e272c1ed8ae312760cac523835b268a04cc07192eb0c2e0a543d7808a8213019c57a832f160a084c5898539167e171c2f68b31101212e45678a811492282c30486130c2a15bc07f810919064a34571945510421e744484821986e515471789b88bdb2cc45408a4914162cdca74956309d2517466f8caf139611cc1fb8b4b2a0912e6033832f04262c4c5828b3f0b8e14e45988a811492282c67789bf1aea58a2197c06716622a045248a0b065e2b3c453837309722c4c5a6882104c64aac59485ed0caa35fc5b0896921aa2cfa410c06716620cbc56784b916262fcc1b98a811492282c6ad8b3f10b6353c410823507422ae26adc4b916262d344538067111e030c2f38b6101ca320c6db4d3b89a648525f9ca811492282c89e80cb002e2cfc4288a3e8973229c1978067159e0dcc18c8a811492282c4048e7720b603fc61384b912ca18243058b3f0ad62c7c64a84ff10a241325a6c0ef276d229e5a68b3f1f2a2c4c1978acf114e2ae41ba831900ce2fcc2af80ef1a76208440e86f10ffe30ac81286a703d220e269dc851163e182c69d4bf3914e0cbc56780671ab623e44778bf29ab72ae4598823523f92fce5a68b3f065e2b3c4538ab906ea0c64529855f01960cfc1a093bb03ee080c5718b29204a30ac40b86a8969b229c55c832f159e2a045248a0b0ab616ec9c848a78ab6157c06585bb114e030459f48a7865e3694567432f81e2157c702832f01e20e7c0338449114e2004196918d2496300404584df169a0d841ed883513b62cfc59b8d371dda2ca25a6c21904e24bd403848a781e20e7c9479175114e0864045845d2cce01c2197c01b003a0cbc5f98d5b2496087426f8b4c9c0b01440f0c1e12c8136fe8488dbe9b831704b304dbf949e47d43914daf863219541ba8f909afb08d49d84b7b86f62dea6a7d5c723f92ffe1bd831917fd34ee6be8b3099a7322c2028b791cc620da645c83b0bf63b42618c40b1e09308e06185e7111e03bc6444bff840627925fec3190406246c8f84bd38632080c82b4bc1900e49da5bdc3f3063237024fac1092695019e4038af513ea32e407b805103c22c1403386bf90a24f8a0f0c39f249658f43228dae80cf27d449486db167e03dc55c8b49100e32e4582885b06f62dec2e38b130c32019ca778ae30d7e0c841f1905b184e0784a1e4b7b81ee2ae41bd8b3f100e383c5719623253d296e645833c93eb296c403966d103e551c9d78b49278e4dcc4fa4b4996921aec08493c494b72b3c1b98319100e2a045248a0b07422ae452d88030cde199c3398b4916520424101856f0ae2279424086bb167e265406195950c4e02440d581b11a9d296e1d088072a8e538423f89f58ad64f1430480ff0971279686a83f31dc5275e1a380c29347564ca70898988fe15924b2ccef205a005a48fc01f08fe58ea409c8091a7e084c0ac82e5186251ac00a47b581820e32306c91f1246236c446885f00ba2f04306854121d51e2e109881f01862074a6986e510b517b617286f08bd70b9437588551042031c1d0839d227a50942ee8da88a6f0e744a680f124962004a11947306b90bae3618be32c010b9611380c701861dd429b8263018650949ec941f05d6156c2dd8827137e27044dc89671be62fdca0f94e90bfa3abc6948b311d2a0b945fe45378a6e030c1c642eb81864f64a0f8e3905d514de063841d8bba202430c9201180241521c6c85b1b0d0bae59680c30a8a16241c68b3f166a511459d9049226627344e589cf12ce25f46f9878b05d50e360618b3f166a511459d85450b1218244f2933308de3204611897312ce)) (q (ReplayFast.packedGroup 6 0x3c7c31a966d155201440f08303052e109a21fcadb0c1e1e3c6fd843f1caf263c5fb884a9bf71074b368f1e975752ec56a841d1756395c56e96891bf5395e20e8bab15b62b542dd880708aa395c7ca8ae70b8e2b6430c8a3729de11fc78694709f2b107407b8aa91f9e2b8c428921d1a9a2b8272bc41d17562b6c07b8aa91f9e2b8c403961f241e35345bf8ae09c8b483c5d94bab883a2eac56a86db15ba115436f8ae30dc62b6c2dd8e3d95522afc9868ae710a235345708c3f1cbe544c1668e3d16c12eae55f8adb083a201c4f58a611452265457385c715b231b407f8373175643524b5cb810ff2358220ece451f2a42ac554837b083a2b7c4048d7715c625ac82a8abe92d73e548558aa9083a20246bb8ae306060dec56f823515aa0444314896b04262b6456b89eb14c228a4b20885115ce1e24953939b1cae39a41928323250e46d467a847310bd3e565488ad512d615f456b4e4592d639126fdc57d152135de3728bd492d737ec5718d7715520dec7ca8adf046a2b547028a91008e355c4b588ce9f2b2b7c6bb8aa91bf62b8c55f8eb38f12415a6fdcd771bf62afc75988551c0a3c7a759d065083937ee01f8ae715be35dc554823513d629845148d4e9aef03045738d77021a2b8a6bbcdfb073a2afc0608ae721b20e845488adf0f1235da6fdceb308392806335808a8c03322c997921c883b180401f8ae71402043420e8aa8821b202401f86c31ba61bacaf18bd50219107620e8ad91012180456f8add046a37ec304860b2666319456d846f01fe215463e881d12f20dc447f836c9bf72b7c11a880915ba3e5407f857108de37ec63e4f9595be08d4423837b296d10765008add0c022b7c20e8aa9046a3e54a4c86090c46189495a8d8515c2287ca81826725ed3e56404881f06e23e5463e846f266615c430480ff1fdf52dc4234f9592f225dc47f89cf1c870db47ef8846883b202401f8ae71f2a374c37595e3083a0432300cadf29822b9c7218ae30f123c7c7f786009c8728042f88851222a156c41d8837030e0b3499e4a019c8628024cfc99f15ad390e1098ad715b214e456e88091c862b7c32a89eb14c228a48558aa92b1e2b8c01f885515ce32e4ae18abea16352ec56b4fef98e62b7c7ca8ad921562b6c01f8c1b139a2b8c56e80c115aa3fbc56b50ab95be42ac573885112b542ae41187df21553e561d089eb14c228a41099099157e3e5457390b1227a43b60658016a1632024b2b4f95969a030c61185e71f2a223ca818b6103d2098c8319090a1572b9c87694c0a13314dc109508f8a66024c28092a4a0af0e1c96a5055a18a523209ac1fd026a4262828c4f905ae2232826d20f06bd41163a282012089266e943899b19ea471c4225049a37e5552823c74507de08148a34ff58716203c6148b5e9f5f3efc4134f8f9cb62b8a7bfc31f01a60d0209ac7f70ff604d27bcc8cd04753cce83486850d0607f42264f198606340c8d691e7111a18bc7134f0d8d76498a783d1772ba916d663686190bba16d4a254f059f1e4fe2768d6430ad53a960d79364828b05140644e878aba424c0724e7f8a6613fc30f856a9cfb3cac2c688269ce70dd41a04e6f86f6539a408c393102139ae3148e869a9f0dcc6a74bb186322ec271fc823208d38be1b993309c1f0cdc8784e098caa423a67dc37319f520ce034883297b7007c5ed436586360d92493ce092045055e196892681d748b4061408b81d6022a0a5c14b011505160a2808a82a3054404540e181c2022a072c0e50115038e071808a81f7055c04540c5818a022a05fc0bf011502ae055808a803b007407d415b803a056a00dc01b02b5057e00d815e821f006c0874df5952a2a5c8ce8aa49be32abc2e38aac9b7736ec6944d77978621120e4cded039235dc37492011aa135fe6e08ac683bb408c65041c99aee1ba46f6875d0eaa3a441b881ed240220242a5875f0e5a19a46f886a503ee07746bf81c9194107765698b0903ba0c6486141c9862e07226f8c80908ca007421d93331be215c26f6cd770dd2152c8bb87552402580473b87b50be6157470092c90c424cca6dbcac500f62b626c9c109154136365579663161d35fe56290791fae2b0a6bbc75d0e5a1d542a58d5ba5c60a5c6418c9d810a2b2a641ca8307e603fc89d8ff4981b0a8c9718297181a41e43c48319148229e45018ab50bda4772606c297195e17b4a2d80848547282c5248a81167e04245678aa105462c125efd19315692d2e2f9926a94872cfc58f8ae315424c9c5894927842e07d23d7cb0915f62b5c54a932715f91c6e6f68f0f0115152e33496870a9645dc3ae87552b46216c6c3869914a518ae5988b0f156a2a7458d83031f19152e404875d03da45dc3aa872d0f5e1ba4251854b2be217b4a6c862b0b8e10cc38d47af90261ebc40f4813873a3bb23f3c60b161d1ebe1b884a30a9617b438d85c70c551c6e94487ae8c572c4c55787891ad517b69da8b008a97209c65789bf138a35d443c8d8d0f122b7c5d48ab489472cd47358d77201107b68bb85ed03da128c3f380f92a4640c2251c1ed0eba1d542f684a30ec245dc39686690e361f9c00588130a96362c39689ab184e20a441383db0c55152e2a58d088c5716ec4d48b631002486c5ef8d932a3a18ac8c48ea490272ccc59e8b210f1221144e78df31a522bda2a5c6690a96) (ReplayFast.packedGroup 6 0x1cb477f802104262fb4646906117c6345c4048cbf21ee098c40f83710bd634144228911148a29f43ce926112292fb6404945317a92f8e4e685eb8042084c77f8be30bd602f25f1c82312ce35d48308021101238e4b498bed046a3464601836c817b1bac5f186c301793b0e2e68ec2a0c300848304fcd8b763712619c3191866465a010c8231f9a1e040108ef9108a43b45bd83f323be2f0cb49966d152143b64118eff0042012477c4fcd9046008477c8eff21da2154646911b22da170460d89cb184e33bc7e6511b9dfe208c0108ef90dbe201c88d881f044e01241d1511b9046008477c8eff21da215464686df100e59b440f9693073e2dec00291df0516306c423916d0c1224b499993af01f648aa876ceff1046008463a8ef89f9b01245bd402186fe0084a578d8a804336c40104bb1860a109a010c823108e311c8768c8d06fe43dc0108e3d0c2a251c0cd916d17622dec602857b0b0e322c7e68a908043211c30482d100423012701cfcd22d900868768c8d101a380c8c880209c07161c548880b0c42380a87bc74b0e7a2c9a878c61f0c420052876c581180942c63d380870da141d63128623002941865928737165d41062f7855c9ff33efc8898efe9f7f20347fc83a11f7d3fe6b4988231df22c947fc8235073e2dec53a89ff147a353a7fcc8231df23efe4048eff2226207c375941c9e3f00141454e6f8afa322a720c3232bd527d640593c50ad6042c4fa9394808311fc240880b008132366468b189c7b359c593874d1105359e39f87371a0d323639b8b1c99172c0c39b8afe980b2bcc39b8aee97db2fb41bd8abc97db0decb494b7ba0822b22548ca9f0e6e2a6a543ca87034e006a543d541034e056a4cfcb031b062c4233fcc8d0f36447200cc8530031002e36e800a8b6b0de418c91c489db1e6c5f643398caa31ac6138941188a0ce4414443f87e6467220ec67f23350d564288ff885170a2c56b8ad51c820d54571841d087e1b8c554830306f60a2c56b8ad50db62b7422a8d4d15c213b45738851187e0f6c210891112d216d4343868320c21cb4ad245b5883a10fc3718aa906f60d54571830305162b5c56a86db15ba11546a68ae109da2b9c4288c3f07b610844868bf7188e21144888d75129616d45308a290fee1fe42ab91c506d215f483a44ed8c520d54571841d087e1b8c554830306f60a2c56b8ad50db62b7422a85b514c228a494f8ce91f7e26fc4e089b9138a1fe46588d751be62fdc43c91c509da0d9c8d6857d1cdd10fe21f8a910516267a21fc41d100e10fcae88abe887f10fc573841d100e265456d828b216110fe1aa8ae3087e2b749868aa90742301221fc5b5083a201c4f58a6114522a1a1aac5b5083a201c4f58a61145200fc573843f008635dc55f835515222a1e69f9391155110fe01f8ae7083a10fc0248abe887f107421f8a9115ba00fc57385b516f62a1a21fc41d1f9e0d5656d828b0af22b5a145cc8b083a10fc14583551a770e8c80c4c8b887e31cc1aa8abf15ce16d4645443f86aa2afc2da843f15ce322e6558fdf1c3510fe060843e980b3bbc20e443f95ba0a2c1aa841d100e41841d1843f180a3c7a21fc28b15220d5455f8ae7087e26fc4f58a61145241fc56a443f86aa2afc2da8cef15cd0a2e20e966d15520d5455f85b513d62984514828b27222b9a145c03f15c6322c56d841d2cda0d5421f828b0cde359c36d90630eba59e438286a10bce2d3469d4d67883a59b4554803f15c60c0c1aa8abf06ea43144f58a6114522b748308e2f07b60fbc6118ad91836182c4e789d31af637cc43c82311e31322e20e966d15520d5455f8fcf15c60c0c6b38ae710a242cc56e90612b3e38bc57083db1915359e2da89eb14c228a49c84355883a0d5431ad66d1c090d561aa841d1e3e3f3c5718635073a2aa42f88851243a42cc570959f15b90d5620e8f1f1f9e2b8c31a839d15520dc45738e3d0db6199c7d7872d06aa1d846b38ae086ab18d41b8839d1e3e10747e78ae71c7a199c36d8faf06aa1a9423195a300e10d561aa821f0d3e4b042b14faf8d46575410f821716953e5602386670db6201c6278d5703ee08ac35191ab1bf938f65548ae3060618a454885450b6a27ac5308a2915ba3efc94f89bf138227144b48c5d1be621e4a288e27229613bc5d5926d1c7a2484432804716aa08c46ab4e3d8a3a2b525d5c1b5084d18d678f841d15aa444c5718a910b6a201c4f58a61145203dc80c881d1e062aa44288303008e2b9c7df8caf1f5e1e3c3c889bf1382271462e8df310f24d9c7138427235a14749ad45b58c6a2eac56b85bb13d629845148e3d10a22b9c2da8f95157d2a1eb368aa88b6b10745d58ad70b76492c07a841d17562b5c31a80f71f9e16ec9258a910ab6112471e8aa906f621445738ae3100e29845148add1f7e4244acf85b515c22b642e685cb21da27344b48d750d061a2c3fc8659150e04041b450ed8cde156c7e788450f0236fa855cf15011538f620e8bab15ae18d47e785bb100e20643718e3d1c0a415e2ad95a316e2415626c8e7e9c7b10745d58ad70c6a201c40c86e321662b747e78ae30b76156c2248e3c8c6b18d4571803f15ce2eac56b841d2c0a2afc2dd89eb14c228a47cad0ed0ab937ee21e855a8c6b2eac56b841d1e3e59b4028863503c2431414b86c88c6b2b6c5d58ad7083a))) (q (q (ReplayFast.packedGroup 6 0x3a243c48b250bda1154674403180622ea2134c0eb1252202465c839f0dc60144428828b021218a4134837b15662aac4f18a5914422af455694431c7a4dfc22a915123ae26fc0cc878f0f2225a45aa895d265a1a0a134c6e305162144084880904d254bc5968f4b06662442134c26906062af471e89bf066735d41994269822218a413483e307c2294454483331aea24444e68427188e449c4a3906a866734b407f812484d31084488890f121a35d4613890317ee38f45288a89064234b43778e7481d704240888809003a0ccc1348851103a48bc4ad83711692142c075828b218a19445648aa7144a2974181905b2b3e240caa18c3f07b627e41db8911121a35d45fb83690ddf47144228c4729251946870828a81d72144af680eb0a6a0264a70847f29de3d64223861f0975142e4288809222a17c4093865120aa156a134c01d0666142c3719217063220241b9905b003a0ccc28586e3181a485c1b981091012309c13493330ade11bc4a280ff0216423447e8d7512ee273469786ef1e5e3fac33a847b002a0a6c6b2872b0e5a1e045ae941684d30dcc477831911ae309c08488090c12211c4e689d31af635d4134887900762d7ca8a8b2519de58a44b280170a9a545a134c9671aea2cb459a82691901303600e83330a161b8c90b8109051630345968a1315122be459a90091a8a27344e5847508e635d44b3890324ba31ea606c01d0666142c371921721b20a2c18d810910120dcc641905b0e82309c53a8a3d13fe2c944b294ff04263a2457f450b803a142c548c28b28c601ec548450b866600743788b4900a204244048c0d193a2074092810b10120a5c285941f19064924564450ba9c24d94a1f847f1aba41f418b86090a1532761b8801d06661bc45a48c0d021220246ad941f193a320c9244d5b86e22024a70880508fe0c5ca7793c50c1218849b2850b20f9303656994e108fe53bcb2593c4866700744048995103e48041998c0d2b2220bc9ab4c0d803a20244ca881f021248041998c0d193a0dc46958d5b15962a9c417959f1599356e6068c838632320a64ec37110122b24596940b190742fc5ae4c0da83e20bc90b92e30e822acc7598b24905f587c27fc66f29c10cce1b8810910120a2c8629463217e49bc3a09520803b04244048d3f003a265440f881906e20ccc33396192c3e120466c8c0d09fe16ec31e92c10ade03fc0858feb002a48a410a82430e5a589cada8dfd062e0a2c3c0882f193a009c1458c8314b22884a238abc9907320c145482f954e20bc56944ff9012265440f86672c3e586424083711a7e157427f80cb01de03943109353002a48a410a82430e5a589cada8dfd062e1e0464e8d6b154d32761458de5157a320e3648f84981b007440481091a7e0ccc333961f1c62265a31fc1e7100913fe404915f0add0cce404881f06e2265478283330c32533c2ee821286670ccc606872d0c7e19a4af34333866618fc6ad401d901234fc0288109003a214440b812501fe327436d808510124b8c27f8c831c3618fc2dd909303b9021656582970109327636d92e31012084c606863f19420c5c64e8cc195962a9c14b9662993b084c70d8df11d6617b231fd3a325461cc455b8eb3165d13fe145946300f60f8cac34125998215ba00ec6db101234fc0288109103a0dc40928c6d0ade15c49d686090c3e251464a8483003e13fc00e81c5024e18fc2af8c9d0d4e2df41648841181a3c14a6693a32b924a8c39889cd06322adc5978d75170132763968c2b1819007636d8109025219442dd8189003a17c49608f05193a1cb46ad4c9d8db653349d195c91396356c613916089ff14cc26e806f16f90496404881d024a327430492dd0c9e13fc9994c9d901220741b886db1a7e327440480ff103a0dc418c8dd59baa211a782c28b00f6327277fc5cd11091e363c696129cdf52442414e3d8e8249ba701cb0f1ae62c026bec1272b55336666c85329ae7171c61b4cbf88763eaa646c22b1bf9322ea6895db258530161ed81a895232b245678741152249ba5bdc57d15852a464e28879159e2ea455349159e0a2e8a2f5c80915923004a0e454398d6309c341939d104d0bae7f5846a80430084602407987ee174c6e2402190460bac77c8d8b10460bac77c857b1916161c5488581191a32fc4d48c5500422fdc03980790da6211c5bd86151c05008683089a917ee49cc0108e39136225dc27694a71356309c87b8e3d00a60fdc41585cd0ba62574423448589be4942175c823101217ac8b682eb15220df42428b7b07e60c646b98539191624542a14d7396f60c641f98a91004238e4619891d191626fc48a8cee9807272c60d448590123bfc6e984848a8742fc415448585d6121448a8a9106fa150c5f6c3f717c706e45e7cd731055245601086818b760cd62ae855b1c0239dc19a93328a87208c8309693046a0bac548837d0bd645b487b8543164e1d34052879d0f36220c30a81031fdd150e0108737283912161758e6f15210bae4048eff05d62dec6e98cb91c0a2154645857519190bae83080211f7e38e477f8543089211543408c8b022e0bac2af88f32d26032c61a8bcf090a35f22a1c3f300423efc71c8eff0a86080c36196928bd7008410989150ab64bdc1528eff0e5a2fb45f18c8d20c232fc87b85eb108e341442289bf148a29f43ce94dc922b) (ReplayFast.packedGroup 6 0x507c5c189c11116209c2dd855b12c5222e06682010f0a53a457a8d930db61dd4a29857d27bd0806a7486db019a1dd41008b1d28a64f7c13a808f153d09d62be8af284030334a7486db20722cec3718af30eea098ca0f88070c5208042dd855b281d080659b82010b0653f2100cb370aea2c0c41389bf11e22adc4a68acd0abe080c0658e230ff239ca09cc583117d0336a7486db0dc609d448b944f29d21b6c13a90390dc6245c32b941f133e29245058a811b262bd455c8b130f321e5c5c289bf1372270c4b48bf724b63c8490989f1187207ec100844b112233d443383f70b9a06e409c80cd11152e166c180971609267ea7486db04ea1b8c3c28917a072507c59b8b3b156e2c443c78791122e025c4cf4917966e2bcc4df89c1137225a46f98bf7122e389c28e8b850d061a2c1008d450b9a356e4f888829a8b19643fb8a7d140e29144f8888310de2d5449a9069093e04e42d14b8589162bca13ad4e90db6507c3718b85166e2cec5938af3156e2c4458e8e5b0a4209d25c2c7851b262bd42c18b1e8d1f25c4347855e8f671ecc6098b8494f3290453c8a0317fd026642880989a1f202499985710c42524248fc6db123d340636d8f72993b1b8c404866f28d61e846629075259a005233cc8090cde2014907826b096a11fc33c95b8992b1e843924b89971209b42d985b70a0e00525c4c15517110bde3c28a7a808b0e1c17b8799008930e64f8888d238e3402606ca01043e30e42af835b08c2483a500c35d14020d82605d60d01bd2ee63c7861318dd2a4619581a3227a1774a128c0b27ce3b6c05f4a0190064c8490748619cc6102443049718cda2802467c46329e921862fd8e631856087c430835f10065a4490748619cc6087c2fd8c2b0ab221823eed02506561f7473185e71062087cb1a835f10c31a9c7c98a008fbb4094484876710b9018e037877100c51bbeabe86d90d2b269c81144f789ee2b4494a8a8e89ef0e8c27b8a8f0d2a444c567469595821eec8cc9019012e58da27bc4f7158644dc54744f7954e0a5c1d184f7159608d440496011cee207c40e80ff0de21f7442a8263158e2b14328d4b7183513de5658235151e2b0402396011d2239dc37280ff159e128e6ab88cf16c60db2188c5791b25085610a866d009e043c0498c950db6406435183a3058e4d1c11f820c847b086c13c4097811e03ac18880970c7a17bc2f98c65266628ac89f855e812f03ac1888851011e013c404855b0aba032c87186510876119c036806f047a305c949952d18ca39dc610860926b2128c371946b0482578ca0f827909ee025c1ea828b218a211c4e689cb11e2309c9378fb515a5128e2ad86510876157404780eb08ce01b4949952d1cee0c44404855b087621441d1881f0d76128a328c08f0aba202499985710c424b22188c08f10120c4499985710c4209dc96490408c8b33fc949950e862345040478311247e44fc03684d916e1128ea708a90862320246c380eb011e580452986bb08fe4a4ca08880481d7023c40480eb1b0e207482b839d0bde1bc413b86bb08fe51c213bc809266615c43108125a592524434a40eb811e202407593330ae2188431e92c90ab903ae4288809011e03ac40f8c0106e2049413b85bb0bde0c4425185eba4721a42251c8511012300419b941f0bd638e49ab8413aac6150c4e5431190120a2c25183212652416a13bc55b1c021572092c0eb2c3e483c13b81250ab909deb0f920f0bde119c2af8125a7ce022a075c08f01d64de42af855b284a17bc9578c6501fe4b0442888171012013c965809301223c3409286f127ae120c5dc8219003e0a2c125827708261edc18880970e4d104ea74837d1a1e34b2092c47f241e50fa075c08f227e10ec2f784d9241e03ac30f8f0d287d03aead18c652b961922047c80901d632e41cf808f24962d1c07886450c7a17bc9d99130811f03ac4048cb910a20e7c084808f1a7e5a24a6c80510426194414584a3066607240928413042e087c7f5807109561bbc3c087890e4e2ad41f18281297d1bbe251884513a621e41f18cdf175237c2209c10901d6202465c8851011e34fcb4494d90426194414584a306660724209839f0cd20d64353920f28da2d3c21d8d652666187c3db441387b6104c10f9015057e51b4393878119be37c47b285ec8ca35a244048d3f1972214408482130a160ccc9d1450b865620246504333a9d209a46f885ed06060ccc2e393ff25122c0c6c287310b1a372a199cb112a0225c470c4269a9d2558c65789cd0e6235d44b38b2f2bd22ada047c0eb1252202465c885104d20ccc3718e2926ae0ccc07589290dc609a40848111011e142c71496548a17068c2858df10b8e567c7148b108a171d040d1882713722fdc3148d2f1c522adc5888a7d148a0c0c1bd939a811f068c195839f022218a453a8a3d2a5e2acc57f8b0d06f6171c9cd8827233a1cb47fc83db14220d6404781a8866709a40d180eb065624a44048cb910a20e7c08481110de2545c2fe850b06662c9458694ff0b8e3a2465783db1ff24c8ca118e7b01c50cce0d18809021234ac22a85ed19d2194c9464269851609a440480eb197221441cf89290de20c84a8b8213021204442fe850b07c60ccc7448789164a29045018a79161e380c2f6865b0cb226e46cd8bf712023f2a285c851165a218458b433387c6)) (q (ReplayFast.packedGroup 6 0x1534109945d0bd929ee6138b5d102a1eec18d8903219e33bc2668067281205a4477837311ae22244c1874f17a24fe438088c503a20824126805d12ae21266138cef120650240b48b5d099a0c6c12989410c52164c2ec4815984e33bc481940902d22d7426693f90636433c03388ef07d229ec01380af1112221467a88c511c622744558df110922d7c40a8e2d0712037c6b9854d028601f41568940902b074440a820890932c146768d92902b33bc0b4833707560934aa388151f0a0f94486807d0f222fdc0a1858f109137c66138b5d19de1334481940902d20c6c867806707d223bc9fc902d14f70cfc1a18387071200a40e88d9311122d7c53d406780ce29a404e8c2719de16ec2ae80cb19f5379e32a8ba38b26250246fc0cb068607dcb1886a90cd252d2033cc27174615142e785c714e229b446f8a850426201c6f380d914aa019c53a8d771a7e01ea033c8ef184e019c50c8a5880cf1f7c71e80669bcf027467d48df91de0fa418d88df0a9a549a46fcde706360fa42e388ef11be034ca9348df86362504613926900ea01cc02989031be222bc46f8143055a0ee26f8c31b1282015447783e9118602041bc8e2c810319f40404de7984e171c934807500e6014c48188ef07d20c6c1c7833f27f25024069854d0286250445888e1055934966928cee9bcb17346e2460580de01ac3024da9a5ee42548b1822f18c9366e1f18dc49b1f15646064bf197e21f2a6bec8611f1113d627884f50b3929ee462820890ff195c444888511c6219c2168a7b0e1e1e1c144404b910a21fc0254d5d8316061c91284b501913506072855e8a13007c33b8508911f0b240c3807084c719a4b188d41101220140f39411111e157c42d826310311e963d28725051e4efa6add0b9253d08ce119879d18c1339e3a58ce728fd3516589860b163d34861888b1e991b4314ac64c4f8cd2418c3ae89c90d4247bc3944145a49a05121a9c3530d21310e36f8eac983f11840ee4bab8aba156c0778b611c212e1636d8de696b303c460641318cde202466994e11e5e11fc9998571258606bc40b8d21045204c450880ef16c12d2606581a502512d0e2ad855d1523048c73b412590124ccc2b881af024928fe2978a3e94fb03942ae4a3f8bde2dc2284c7250e52142425b47b79e7e1eda4e1ca3f0425267e66e8814922f20244ca448581160d6a08ac55d090a157a066d4e9100e033408a8139167e265448b48779686364a303d001183504e608a813927be364c2be860684eb4dc455c4139904653a440380cd0f0204e483b881910b624b4907957d012d04e608a8d9307120fcc59b87991502282c52494e9100e1aac09c824d002e43546a780d511e200bc11d8c831196541209cc115019a53a4403881f066e04241d14115a9d21e1409c8b3b022a59b455b8877261a09d481c4877a9d2201c06695d120ed09d608a878502722cec53e8a07148a53a440387810cce5a246fe90770456353a08ac78529fa045413a93de822b1e14a7e8139167629f45038a4529d2201c066881f06e221dc08a90771db2271443c80171c36136e089936e822b21dca74878502722cec08a86530cce19c433990390116363c6744115819a53a44038785103e0e7455b830310ee0dc4a7e813916761e04367822b09b6507c41389bf138a31746ba88791aae0db408a842689b71e1406694e9100e136c58e881f073a2adc43b837129fa04e459d8faf0c0e1cb47ca8c43104d258e6338d5690ef0334a7488070f0a136c58e881f06e21514a7e813916761e3c3c88877073a2adc1818963121e24346138bf7108e18244cf8a9113860fd48774a9182c20fdc414943d0e5a199caea49c394fa281c6ad90ac933f1d1c2e5882916222a4472c4963a52210848a58bab110639642e5832b16222ecc89e888b8ce219cc04548778b760334a7488070f0a136c58e881f06e253f409c8b3b0f1e1e4483b8877138a21e444588b70b96258c2e692911105258e0da936e911750946d4913c90ef1e1409c8b3b07e653a440380cd0f022d74a1e872d0f7a3ddc3338d0108de37f43518607089209840fb8ab7189e011c43b44dba9fa1e147a64139819a53a4403899509b604e4a7e44db818622dca748807019a265445f860b0f1e1e443c28781103e59b41b8839f156e41dc26d8319207235ec3338c8c819b258c44594e90db6025c0668785122d04e609c8606819b53a44b1888b0db6033404b8b1c8ac7214440e85f1183e43cc0c185631afa4c4a066d4e90dc6258c44580cd018622dc02886290c165134b1e9077133e550a26dc387040618a41818a7d140e291426d89cf13a638bc6f9887907de3c624cfcb4929c207bc23f918e92c7033406188b729d21b6c81c86e300a21fdc3fd853927be258c55b8097289a58f483b84db06e6080c8fc46bb8d7653824b1c0cd018622dc29c93df29d2181c36d87851b26025c09c4917917e364c2c18606916f2c4c3c28b1091174f7c45b9077122e222c90f8af291174f7c3c2888a922f0334084878515e6245c4288575117d245ea748807197122dea7486e30db64f7c445878515e615f454f8337019a030c04788b7117d222e0848a628eeb04245ac42019a42039409440cda9d21b6c066903904021dd4a0f87851b262bd44458f2108aa2c14a298138911708043c294e90db60334a27877504c6) (ReplayFast.packedGroup 6 0x37cc12d8c112255231e5348a710af22952282c80d192a2a0433d81310cde093404f809b01420e544078b9f13620f6c6f98c350f9644aca30905304b61cb43c0883903ee08ac3918725107e1b3c36884d510024f4422092af0a0a0d7c42e83a9118e038a64ac03f16ff2a145a5c39512ab027c04e880f192a26ca098c37b00aa015c039807500ee014c4aa8d07049a027c04e80a116962a1436f8a8114ca01440988b7f15121d043e58cbf9332325643c8426982b29c42ba858314d248cc52a4b7f86aa29c42ba858314d258f452a4131849a2d2c542805114ca1b7c540805500ae01cc03a807700a62554683866f14ba51844688c5d11de264c5bf8a8902622f4404f80a122561f2c3c0872d0e4a544c605c2bf1cc104c61268a710aea160c5348a55026228645304bd190a230fa5bfc09f014237325a5c80f136230d44aa880b049a027c04d946104b608ac5a58b7e973f203c60a96149697483c36bc66f08fe1b5c2b58ea50ae1289e5138a690af62992513c0f114aa260e2c38a6492ab202c4aa86d90db62a144c18a5d071e2994542824d013e026c2c08a710ad615c43109365101e4e244d8822b26bd260e4aa86db150a299433780f50af616045348a71251a03c492591150ad629842dd8a890c12547a4aac46f14ca1b6436d866f150a0e0c5408a85013e026c050880f136237cc61a892b0f96414c248872d1ccd237e65f92c4918f40ac4638298909319a4aa8476b80fa0e3c6ce474f852a0f5a2f6c5ed0b9a172c44445ed9056209c1fb874b111114de35086a308c6084410d8b4b00e10ab6108821b24d505a61d080f122ea492c29b855f2cce45a205dc80726f6216ca6840818eee1dacaa9407d80fa02ec61383e9105623bc19b93a71ea6094c15685ec80fb309c1f4882b11de093403e83731d7901f6613926907d220ac26680810052019c18d88d71282309c1f4882b0102240c9fc940903a2164c03e40bb984e0c5493483e91056133404082b70052002c0338903063629349fc940903a205a4444886d19ea260c4aa80bb1282164c7f3807d049a212205dc2b70cfa1c043a7407d8102309c93482b707d220ac2668067005222244718885118621b445889030636082468a83b70176050c03e8c948bdb3af418d8067010200a461383e9105649a426688d712820adc31488ef067e153485685ed1efa28c2156c081184e49a415b83e910561334014800b00ce240c477831b144e0e3ca04833f1d7a480c5e8854d055917b60408c2724d20adc1f4882b099a00a40338b9f1dfd0ab62c990ac8103019c0058c2707d220ac93484cd11de0c6c1a18027010219ec0b985ed24060ab448188de97a3309c93489030636237e4a0870127f117b6613831b0723240c86742ad91de0c6c1f48343184e20ac9348e2d062a019c48190cf016615340b985bb099a032c013886d113e037c1c8909a810323bc18d83e90686309c4158173004e38b4040854d01660ab408f80de855b309c1f4882b24d2133403389030636227c867886c810323bc18d83e90686309c415817324d213340138e2d062a019c4a080810722033c5268b2b141244b2040c31b11de0fa41a18e2d062a0cdc04094eb1655020661383e9105605cc93484cd004e019c481831b216e21b444488b1113e238c60585c71bcd002e033890311de309c1f4831b24d220ac8dd84cd055a151400585cd010238b41a1802710da227c08f8c0a8103002c4818c2707d21eec8dd882b24d2133403385cd00522224a048593118a0c6c4a080030101002e1568545184e0fa44159269099a46ec03388ef066e002c2f6802911be09341c780051d7a18a485648df801617b461383e91056240c6fa400b87560cdc61383150f7649a4396874107d220ac2dd82ad0a8a23bc18d8b151656504c00588df21350ab66138067062a380c50787bb160e397446d88ab250a2f441f4882b24d2240c477831b000637c415683429c072f4461387bb07d220ac48185ed000637d66f88169281137c60148c2724d21d041f4882b099a46ec033890306362224462820903a20ed26f3cc27250a0fa4415926912060c6c15645ed984e0fa44159269099a46ec033890311de0c6c71683430722009c0b9886d111222c444f88e318160ab62a680d312824fe4a0485ed05592f4661383e9062a1eec4159269099a46ec033890311de0c6c2c4919d0b9a3c4c4f98a3110da221444f8003173e38b41a1839118152e7e61383e91056173493484cd00ce240c18d8b9f17a132561f293f897a3235c4a04ba395fe171c5864b57949a283c5ab4b9f8b263f640e883b891af0adc9b08080902b21543758d868bdb01f40a1454f9a025764b1843159206309c18d8b5d19de1cb49fc9409050220542f6867b0042153c53d83151602084c32a8ba315f50c564818c2716ba17b433d8021062a0c6c8179409026633bc2dd88d70b6d287e40f855d06e23aa246bc67b143d0c566138cef16ba1cb448193f9050220542f6867b004229eca0488d70cf623bc18d833707560c546f38b9e91af20541d5810c8a9f23bc61383e9063615142a78ced233a235c1098a7b8cde325246bc8ef184e0fa4411831516161f7c6fa45ed902a1eec6138cef120650240b48b5d099a1cb418d90cf00ce23bc1f4882306e6235c5e8833f111207dc4c1874f0df200848098a7b0a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f143e3c0c12cad1f163b58a7114d215d4532476b8ed6095c542880900e601d402a807700a6015c3688a7f00662964428885515122a047768d2b1a0d1dae12b8c9715091b463688a890066296412b8a850dc6201c6008a5d063259b4af186c900cd1b460198a5904ae2a14777803314b2095c54286e30742245c06088c68d2b01f482d450590c21584231846122e2413220fc9710ac1095e1bf895483eb052c03841e7a69203bc9a941318b76138c6eb8cde81431cc462c409f81e24a3c10c9348813719d4946406787e65852019c37b2a2a244462e807300ea015403b805300ae00cc53f809f013652f2019c07700ea01cc02b805300aa019c44181f5062e0dec3688a5d00662a14050803f15120fcc3b59615083e24440fb8ee2814300cc5428067019a2a043688a5d06f607d4401805500ee015c03a805300e6220c126914f0a0a29d44cc86db10f258541ee8a61275e237c81140338da2015403b805700ea014c03980671106093404f80a100662a047e289b11be6095a019c6d114ba0dec3e286d903ce04c48098a890e5a0fcc01941e78da229741bd81f5062e07dc0f38a8907e64cd4b0a41e78da209340fa81e70f8a1b644018fab0d3e314442980050d2a29823e2c6d114ba07d402a807700ae01d4029807300ce220c1268d0717d22a245cf822583ce0892368c37b00ce1b445a58a85073e444c54080cd013e027465f912a8da3019c52a86d10f8a2a245bf809f018621445368f8d14e11f1602a807700ae01d4029807300ce220c04f80a10f8a012454080cd0e622f843e346d18da21f1652a898315091b4636881f51006015403b805700ea014c03980671106027c05087bb019a249c3e281f514aa483c4cc8879264a29c4513c47f1a1d249e396872f0e6229d454486db1a2507d60fa8927150907d6033805500ae01cc03a807700a6289c68381f503ee2e2402a807700ae01d402980731106027c050905311a23174635899324b62a2401f8a81019a1cbc3e24b8980aa01dc02b807500a601cc0338883144e341c32b81f503ee027c0508b890dbe2a04066872f22421f125c4c3711dad289e4938a271509249e0fa81f70706249a12bc7850f9107d602a807700ae01d4029807300ce220c0fa8a5d17122a145cb8a8917d2095c53a4be9871e080c9b88c7920a5095e02a807700ae01d4029807300ce220c5c48a8503ea29741c78b971512095c540901300aa01dc02b807500a601cc033888317122a140fa8a5d071e2e5c5448257150229942c38a550af61604534808114e1095e04f80a10e62095a5cbcb89150a07d452e838f173e2a0402a807700ae01d4029807300ce220cabe8b96826304c45408b9f871e015403b805700ea014c03990971a0e080c4934131871e015403b805700ea014c0398067110604c45cbc07700ea01cc02b805300aa341c8928c791bc104c6333813097132e5c544803f1502019c0fa8a5d00aa01dc02b807500a601cc4418b890a092e5e03381f514ba015403b805700ea014c0398883083e1daa5c4c99312d2378453a8a278cce2eca3b5c3f3070e00ce0199614883f01dc03a807300ae014c3968d670cce439a0fac06703ea2a1420f835d06be0dc41cf83db14aa58545138913151237cc02485051501107e0fa8a85083e29545138067151201243b54a2783ea2a14033803f0ed72a042828393133221e4a8a46d1950200fc0248a888a0b1eec066912a883f019c0fa8a8500aa01dc02b807500a601cc441809f01420e7c078911314ca29a454080cd0f92264c4b48a6b14ea1b6c6ed41f583ea0dc4513835c83eb289c1af83db173d04c604f80a1124e203c0fb89b10d4637cc73c406796fe04c42828067049a29940288c148263201c0988cad1f9e2a044038c1080cf1414544809f00ee01d4039805700a6028402a8067150207d468387410f9629740fa899318ba0dd489241f583ea019c5408c9514ba04c4337809f0142201c3518a850e5a0e3c12bcbf1101d07d60fa8067150232542828a8914ba04c4337809f0142095c35187810e5a1f1ca13899084af3254098866f0d4607b492b872a83eb04c4337825703ea1b3a12bcc95026219bc77341f58cde04c4320824d03d5019e64a80671f0229d2033c06714ba093433d81f5100e2a141c78f8317d251820fac1310cde0934756864103d5019e52e813100ee01d4039805700a6015453d8d07040607d403383db083e095c1158ead100e2e5c542441f87b6027c04e8c3512260e1c20f41f580aa015c039807500ee014c0988a7b1a0e141454488011fe63ab45da84410456408c12b8a6100fa2342033c05500ae01cc03a807700a604c453d8d070f4229742828a890cde07d4115825711a2019c53083d7176a1c944058ed3029e495a12bc203013e026c12b41f582621e8464a850515122974337824d1d5a1b440fa88070e4a2ed45428f530e5a1d6476992af0882369c0a6876b0b762e245304c9583ee14145448a5d013e02741f9838708522444478811694f71d5453d4927901e2fa482945058a0a29d433781310eba1a84493968b2d0a55f2493c24d0262141453a83471b2a19bc3ae86a120c6297462789c91de21c9439487a10f5a134c001885d002a29842f0861d124e41649e5450586f614145428807192a2a04608c09f013a109c098866f013e026c488891318ba) (ReplayFast.packedGroup 6 0x2956019950494a300dc01995b2949b00cc7e84a49806600dcae14a45806e00ccb144a41806e00cc7384a3d806e00ccae74a398066497251ac037006640d24aec033006e2572519c033006e5372008c0330021262e0198037131528c601b80331edd28b6019803721a9282601b8a08945300dc01991c6944b00cc8804a21806600dc9454a1d806600dc97849af806600dc4d743fd80660ff24e1c0371fb1260e01b920a92ab00dc019907e925700dc0198b68924f00dc7f348df806e41a246cc0332159146601b8518918f00dc0198f5e90d700dc435400d806e0032431c03710c5224601b80331f45219e01b886690bf00dc42f488d806e00cc5aa4889806e00cc4484887806600dc446486f806e00cc4374885806e00cc4434083806e00cc041486d806621b243dc03311110176019805c90cb00cc442482180662192403c03319e91f8601b803319c91f160198b8e8f6700cc01b8ac115f227bc9c88aaa8ed700cc01b8ac9281627fc559938116591b465658ab50d4b29e459a4513a4b62cb458493b922ae1a1a24fcb2b1666195424f8b3289471f84179449f95ca571455d449186422b9221fcae516662cac32a8f5c86d7202c6cb900e84b32a1c2b8412b81c63fac0954257806600dc4818321108a211c69691a5238a13e47af8083016e02d447189411cea0eec1559082844f08c411c8ab481d72c4c2e38b04807b187c8c8403ba41e208201ccdb51e4100de01b8a4d0d4a00dc526803b007249f201bca2d006e28741138037143a00f452080eb145a095c63a8097087d089e2be8a30806f00f452080eb04ae28f401d8037007259045128319244228841ba82031a6103ae01e8a41100e00ec01b8039044e00fc5248259146a030c3378805062e03acb368a2106f6355c633836a81d728b40758a390b06287212cca2d044e00fc52480eb147200f4520803b006e124450e966d14420dec60d8c251aad089e12b8a51007a290401c825914920124512849f146a128c510822723aa3272251c257147a00f45208049144a1b7c403803b006e4ec494088d120c20c543d0866f051624b4a70449f81d628e401c860b03dd1246075843f8b0628e212cc7bb10b603ae12b8a3d10aa21445248a510e820964510930d144a03ac0478a2d0a2628c212cc03d148200e407b8a831449095e01e8a410db6096452889171472095c51a80390922182c0f78a2484b3095c51a825906e212445128da311f2309c4778cef087e33cc2dd909c892309641ce8a21007a29040218a4906e200ec01b80390945095e12c803d14821b6c333880704ae0e741358bb284af00f452086db0cce275c528825906e228946d188f9062a0a2c5d981a320460cc412b88de84b300f480c8a40807b096424f803b007a124432a8a3d0da21adc3c49065149112463b58491294d1dae12c8809093e2894b268a25294e25e4510849f04b2590450e88ff007600e41c0836c8da325e447f803b00720db424f8cb504b1124624889788a2715f450e449191fe096424f8c9706e2368a12cca4d04b229241bf86d084b3096450e83850f6509663b5825910f6127c01d8037007a30d44bb8c5b18fa1adc5228a3d0f021d543f887eb05ea1b9c510838304b5096601d8037007a144c516887b186a24ac4bb87c50922316c63e86b50af611245228a3d0ca628c43aa8b4725821a9c512937503ee0de412c8a2090f726c46c547c5806e00f449584910af611242ad8a30893f127c526837f093e29343d9c03b0072203c4d889a912ee2d8c97094a68ed728e42c08a2c8da300ec01e87891ece203a352c8ff1366362a24fc6a5093e28f401d803d18fa25e447f91fc8d4b127c51e803b007a28943528a4910aa28e43688793148a31f401d803912f225dc47f89cf0ed648f4514476b865620243558f2f100a19d43b58c1b14691dae10987b301f6022c2f28ea125ed1b4632a803b007a318435c46a5893e28f401d878918c231ea328cb75053a4ac224fc651093e289451088090d5600ec01e83870d4a29243728bd5000a0a2c3688c5b148a07247dc8f87139219a4394843d03b91b465108a25070e25e447f8da28d4b00ec01b803d0f121adc5d28d568ca300ec01e865114a200fc52487891cd1194624f8a21007600dc01e86511472215452487890d6e25e446c837b1aad194640486ab0ca228d4109894d143a1a94abf881721464bdc95d878a8d4b202401d8039007a3a441b8836d11fa35d44bb891118b643045228dff0515194601d80390c161a9474883710ca11a9601d803d0dca29243c4887a893f202424f88131449127e6398a510d56095c5188213146a171c6398a510072386a12bcc7314a21ba440480391d220dc46d183191c3623e41f985bb11de287a0bbc85113850546336866b1a81051e191965881b32c7c55892df1aad027614e829502a2051c255807080ef02440d44075962600fc58a4073a55e28ca033c935093d015e6af8b5f17450156352843b1775014e3a08b18806701cc03a805500ee014c02b86d104ae2a140198a59013a1dac1ce83a114ba295418c8067151231cc0608d0714d2084c06c8a6d19f641745308a71013257bc441872d1e022992033c03314b2095c542876b073a297418c83a114aa0dc41f980671222243c4788c27067e33b40658a6902ee15723b5c257150a20240198a590ed6)) (q (ReplayFast.packedGroup 6 0x894585880d00ea02641894d718ba2174c5cb4225901a089403a8b171ae2380e56283c1161a2a0c55789f7169525ae5418aaf0782443c58642259fca2bec3148a83155e0f045868225162e4c345628aeb00a258f44b54d8d90123cba6b8caeb15063f9457d8e0512d534c63c7888c86272a0c55783c1161a567c588422595062abc1bd8d7107822c34acf8b110cde0c0c3dd8fe515f6363473187651c064c942108a9707b638146db965d052a28448ca8313044a34c2701ca83155e0dec488890d1aea2fdc42287811bc259741454d8d95062abc1bd8d7107822c34acf8b110cde3f9457d88091b1a24444868d7517ee211c304855b0aba3784999843b22a60a2a6c6ca83155e0f04586959f16220c0c7f28afb264a108454b83db2aae3222659ce27229a402a541caeb150632cc57d4a8395062a5c90086eb162659b458783c1161a34ac0608b1695072bac2c183c1161a2c2c6c6885510a22c4c58b87411a562c3c07b8ac507e62a0c5e181031beb449c5bf4d8d8782202440c86eb012d32ce6598575161532ce6598a97101236344288e349b1b32cc54b87df16260e841e08b0d162e34ac7778b0e970b4af44224999888237d24b5c583152d0f0640489f713322c5c1e08aaf12d62c4c5c28043158a313e8ef8a89108a08ac3c092a0970b25ac58986e5189e0f045578999162e2c3c4948b85158925ae4b589990f76216c0478c4f952e0f04557896b1c22313c42a8b13072635c65878789155e08d46c68147828e2112627ca97189e350e57d8cb38afa2baa627ce1120321b6c33383c1155e25ac42a8b130606266458b83a3189e568c7834c4f96262c440668cb31a5d2e164fb8965846a2a221e0c8091a7e0f048e5486990d22baa1e0c8091a7e013c4cc8b1712ca0f045624965952e0df440489f7063242fc4b24999933225ac428803f101a01d46398aaf15d6313c0668b8516b207c2627d67f16152e1601f880d00ea03343c48b85161d26664068075158a31cc55789991d662c3a4ccc66718e6313c5578ac512d62144585880d00ea20245758f9b100a266443c8f850516247c8114c4f807e203403a80cd0f122c3c36d8c4e92d742cc587896b18e6380a4b5c80912d635c4589496b962e42cc5878e23152e0df44048789108a27346ba896712d62abc6a18e1f1589388e71190b3161d388e4048e8b155e27dc11a8e03162e2a24b208ac49c071aac557837b101a01d401f8e031d660a2c03080849c232c2c7b18a969c070c846c64df588f656626f8d5b92045347e5b488068edb506468f42838eda21020f9c285050607ca6f3c28710bd375607f8dd50c1257326f0c8471fbe34b26edd593047e090489a8015249a31926ebc4df1b9b44fc0924daf87c6437a5acc39f16b1368e7158f24891f123c3134d978c4e586a6cac0f11cc620d46ae4d79846a3392054c06f0151359e3348f0694470cb45114d5d87364e2a6a7c08b0ab907860f080f49a9303046894d31907e0b3c7314cd1812a2014668892492c73c0c58f8aed1ca22a64558804712c5344e1d1881e894353dc2504d07964218243058d491629295e23f8a5699fb03c41cd821d140133ee63b90731fc214c263dc46318f533d64048d76945715bc9a78a2a99e7202440943c181ee0f02672cd791835336e4048ffa847b0b1c11e4cbf80d653141618bbc996b29842114cad81e625c4a2c8070993b07a43534c95835e336a646c01f04451f0e33b872885ab0b544e78d2e85ab1e246f989770f860b5467e4c59819a316263ec66b0cda038a63dc7690d5131e65018793140d318691c826c98b713245cdc17511b1213e83a922b266506c60d88155012241d42d9922b0bca535c4279230836306c483884b50cea3b2c97b8295299a0b34247470d8246157a346c021104d06c60aa81b11736408c8b1868d0ffe0244a7091a08d1b05540d890231736458c0d6856e83631a3481181b1035e42543868eca8d1b408c049868d036242540aa957098b34c7459c4c5196823454595470d82aa0f4c8b184ad0e1a35740384c3981f616da612c4911235305692680c898231cfc39e8806980316942d089c30b862192043c015010e0ba40ab4bff9fd615ba278cdaf11f110c649d8c272be23744413882b0b3e16743a4874702ce10c4278805d00cd2fc61f88ec897d33ac45804be1991a0a2a5ddcbcd16c625aa5d2c373145a35d45224ba390be201a5cfc97312ee309c4e7928713e22e5e443880692eb2e8c3b546d18da22c922f6d2c122d601c20a3c9cd0ff225d201bc037028d00ce01985ec96af00cc5ab48d78066235a5c7c033240521fe019803710fd012e019804a971300cc7634b7f806e00cc8ec4b75806e00cc61c478d806e00cc3c6460d806e00cc30641f3806600dc0f94b6d806600dc7994b69806600dc8284b55806600dc8244b4b806600dc5ff4a89806e00cc6a749e5806600dc4f24a85806e00cc9c8499b806e00cc4cd4965806e00cc4b244bf806e00cc25f43df80660f7a157c03700660aba317c0330c5d11360198037089905c60198170950300dc01995f894f300dc01991fe8a2f00cc01b85168da700cc01b86d294eb00dcb224a71806e00cc8c14017806e00cc00b4a6d806e00cc8024811806e00cc4084a69806600dcad84a65806600dc5b64a61806e00cca8c4a5d806654c252cc0331cb9) (ReplayFast.packedGroup 6 0xb9c5798a9f06a715f458142e7939a35d4846831913a621e447889e1139e37cc4b48bf713960b9c57f8a952b3e36b45e191b9093212541f889ae85cf0c647db85391ee2250432b866515362bbc08081fb174509de5668875126508c629c8b031eae5a646d18b04844b0a2c51882250e060a1449585a30c2a184c2e48b96844b0eec14541fb8b8a114428e8495099d07ae01f808e81f308c411280f92cda2af207cc22501f207ac584915715f22cb4509880904ee0c641ba820305ce0d4c0d180750aea2c8c1c081fb167e0c0c53282011c5e185430983ef07e2416c4468c6b1f4a20820fdc80910aa1b7c756822b03f50e065968b3b2772246428941fb81f22cb4101837506320d9c47c88fd18d6250461a900b2772095439682f503f50d4e13b8225051603e4596820306ea0c6457c81eb1612455c40483dd1432315c90c88ed277224445b18f851ca22cfc1158c4285cf03e4596820303d62c243fb85390d0e2c5c4b781a318122864145427d88fa06fa13bc1eb15f20b9c1188ad3044a07ac9bd808e844b08c407c81eb1612455c57c8b2d10122cd42ba8b23044a2af4963887f15a5089657c81eb161215d45918225046307ac94142018f2208c468841eb84fa07ac66d86eb01f207ac13e84e9066a50ac2f7827708de202442a881d166a2cb432a8aa5157a0e0411a864104020c8457383531a3251144bc92bf11fe18247ee836c8c8313a459a823503d62a941c0833501f22cb432a942b06ce17bc47e827712ee11bc68c44f194121a1a274c27d0dbe07ac66d447d910a22f213ec0f903d62a9457c80970b062c8a0f5c1eb24021bac4048e3510b607ac112d2010dd6023a0f5c1eb1c0a080655e8b35046a03e45968ad323fa338c57c41eb9c0a2b4c18c8abd06ea07ac36f8b3f01f22cb4a56880926ae518c33794df04022344b1f822b0dad080636f880911de0d04065855f149e1b0436b41eb957a03e45968809103e0dc41cf8ad3295a0c640ac8b3520b623bc6cc8a190ca62b9ca6f95931311056618c84f1170103e60f5847d03d603e40218ad304fa014440486e517aa2c8c7488c7506e20c640ac822525f6306c67281ef139a08ac07f88f125421e9c3e7901303ee0d045a48c6482b3247c3728667198a010c028880917aa05642b2890b008208044cb40f984fa2af440481eb0dca2f545918b3509d224a47488ad306e20c64a588d7916762c5c3348755149603e45a681590f4a0052274c1eb08fb1b9466d427d901207ac3728bd516462be43618fc083d72be40f58b0904fa5252173cb230aea2c2213ec1eb16122be404794f0842b2fdc5b18de083d72cfc57c880903d62c8c42d881921661ba4803967f157907ae404808f03d61b6c374833525c64e8c2f9868f2c1507ae173808f03d6202440f83710486319499980ff021e11bc04981a104fa336432492c1223248a410a855901ee09ac97442439b0e202440f804f0c7a187c3108335002a1904170824302ae0e8c9a386be85cf023c0f58d871012207c02782e70c7a187c310855d212649ac00a808b2a1e120c17083a30436376c13c42e7a66611bc63280ff167e023c0f58809103e0dc413e961f249a54b406293590aba4d2432085f305ce27346ba908d15a64ba47d742e79a5e211459d878122ee1c9213ecb35200e39b48f141eb901219a43338b3b166a0cd423e827d09d104ae17381ea8137026c095432d865a49d26dbd3af1012199c36d8f7491bb23744464d438e6225fc4df8e7c9a4b034c06d8ba297a349bc9bf89bf0b3224725dfc86b1ef1098e0f68262973b0cac0d18bb3173a222c2af4b919aa634a455547e79f9235143c487e688f711ec7414651857a398a0aec5fb1a8217e473185e7262605746b445098bf2398c2f382930a110e3e1c7865082f304a40bc80c8950721ec4754869ac1223b2328c203177d067e0cf81a7025d0d561f9834521a2032c34384491a490c4e5b48426861f15ec57541318cee194203ac13105162a0c55783c1161a20344fb830f00ea2c5c1898ac504060c6c1c389e4862708945858a83061e2c4c42a813105162abc1e08b0d101232e47e78b0f0caa0c4c57d8b91066a11bc2f7827686270c3c5898225161621544048cb910d10c3e1878d43152e0c4c098828b044a2c2c5418aaf07822c341c9959f16222f441aa4d438f7604c45418e051b6d0c3e3dd8131150636dc6a1830e86ab2c5c1f1806486270f6c098828b044a2c2c5418aaf07822c34406831300ea464cacf8911162223c41aa8a1915890c4e5418aaf06f604c4145832107b6089458583c1161a2c5c0328b131f9e2c3c32a8b81172235d423789cd18264cca187cdb9152d04c61898b170262380a0fdc6df0f421fb2098c1fb07822a0c70c839f0d2238641e08a83044a2c2c0fd839f06e20c4c58b8b0d155e0f6c1ff84012472019458988551f9e3b4c2978b0f16e2029409884d50f020c3c14d872680cb1d0418180649c330f041128b0b03f62c341898b171012207442a8b131a5638a45874db9844a2c2c4b5c80910ff32e442a808e82f70cac1ad8359216a4bac03b95b702f6006c0ad80e283f70f045868b110cae0c4c8b68b17075608945858a83155e27dc4b58b0f1f9e2c4c06683031a9a354c6dc899313220fd41fb8969184e25f492d882703f64ff45cd801310fd384670c8b0e8627))) (q (q (ReplayFast.packedGroup 6 0x612098c091012a031c0058fcf1012215465c81310c124ccc737856e8263211c2a2821300ea171c29c80c71012272c49d859f251a04c414542c18e4a48143f842a38c3e28da112c82323a245f2063c00b1012031c42a8f8b0016031c42a82c1044a208c2a28fcf2bca084c368897500ea195429c85c707e620ac3d989bf08aa59ba063c2c1018e0894005808f1046151415195e305ce084c0d1866f0516431418a88f913960d9c42282ed00f50b9e2a288091e62015a160cac105ce0b02176c78104564aa2173c00b011e002c1128ac913ce031c2a2880910aa0b9c3c082ed1f9e57941098acb27ee2a9c14b807520f6552c119879b0b8e0be4673828b173e3464797846f266615c4304924f1fd632c414d8675191d0bb6130800a85cf002c42a8225101221144e689671f1621547e795e515964fdca6340c7844a002c06382e715920bb442a8fcf2bca2b2c8b980a5154d0bb62a2813904ed0b9e063800b011e002c06382250042208c2a288551f9e57941098e3911ca25d403a83191789031e112800b0a8a098417385c700ea068c063828b00f613da173c139004232ba130c80910aa3e2a112c8230a8a002c404822500ea171c6bb82a304c20b9c64c82ec85cf098400588091aee023caf1822500ea171c0e49181218a42fa130c823001620246bb854505ce0a8c7768bdb0dd2089403a86672c3e586413087810d960bbc1b5924d18410bbe2e38cdd05db374476c42e7801620246bb808f1a76002c40488230a8a08946bb808f17c207241998a62839320246bb86690392537c4cc8d0e844b002c404854504261b6c5ea822484c3199c36d8809270a3ddc1308054844b15140d190d90516023406692431046309c18a92ec83db0c64ade41eb848e092417682ef1e91060e01580270aad059e5788aab29422bca05dd3271519002e2a280bb0016059c7f282130db6068c0c1828a811b084c333808c8307202453b8d3f125200120b3c0bb1046059c0f68bf282cf002c2e781eb1396309c413860b0a7224ec2ce84c310560ae42cf8167017619ec0c181ed03d627344b3894b1396002c30585390b1202ec41185450b9e20242ab857514ee009c69f8af115ea2aac3c48431210907b605d800b0b9e151440488230dca15d453b8d3f12521eca0c1c02b085a0174491818283d7306c00541838aea116a0bdc0af02ca050205dc00b0a8a173c0bd8fe50306309c0f581a30516084c41188090642416c1bd8373155602ec56041eb8aea002a0a1c143115a22320bdcc1b0b9e272c613818302f601d20c1c5451056084c0d190d926f64a7a0bdc5450b9e272c613882b0c1640f42ba8e5b15ea0fcca8f8ac105164dec41185450b9e272c613858910560f6c2ba85fd07e615e45608a930d86026a098c9cb184e20ac4e683ab075e4f4c843949a81370e7c0bd408d834607b42a7404386ee46e46fa400b80862b1c4fd880906320dcc7948a8913ca320c008867d16362c64021800b163e2b1c4fd8809011a59b46278ab080872bb42a288091046026c098804319e61b6c3338b1f1562060c03a81a310b60a2c65b8c8b153201540fb8c3c8263026c2a2821300ea060c58f86e51252354204dc5451012208c58c81eb04262c6c03a8e170caa14e40c18b1f011a0e7cb2086c312522ac43e895ad25be0dec8b3828b02f60f6c2008131179e06cc04d41eb8a8a2d6c58c882326f602ec58f8ab10306353403a86791639002e3dd854510462b1c1f9800b16322d6c9868b5f0e822ac44df896911e21a0c42d93d90ff24884ae0400b958e1eec4fd8545104607ac0c183c10346216c1458bc10016243c7c28ab107422e5400b41eb8a8a084c03a81838a8a35440c18ac710461eec42d85c703d64f6458c930d24422ac20f5c8230f76216c4fd88091d162a14558418390461eec42d8809197202320bbc0f9007e21440f582e702ee060c11285f10ab61574180d12309b2423a112c28b10a20894560967b01862bccb4b830115e219746828353a176272a180c8512cf62bcc40494d11556567c8598aee844b07ac1128b7b151d08c65208420844b2144404881d073a0dc4428967b018601d401f80cd051607ac4068321108a34444e689cb139e274c4b48d751be621e46968119044a08c408083531f6e0c0487a84512ca22bfa228c9690a7229ac48e952f03b646b45d14231953e2a545358a9a844b20341b8828b007e2144b3d80cd108a27346ba8d2d0232273c6f989cb1276240c1908d11073a030c03a81eb046224740ed8451153e2a545468fb71ad651f487a822488a30a2c01f88512cf6033442289cd1aea0e7448b86db095e0dc4145803f10a259ec0668845139a35d46968101101a0464061807513960c847db839d046224743328863139e37cc49d89030db6145c18090f5044a381a118c0c300ea00fc40482310db626520bbc2e701f205dc145803f101254dc4ca417785ce03e401f8183012e07ac699828b03d621444048995103a05dc54a83dd066e0e8c5e186e307033a74422417790a2202440e837103d626541ee831b070224c467686e302ee2a7482d8eeb0caa3d821c0c851101220741b8831b2185060e07c81eb007e364c57a818307010b9e07c81eb10a200fc4048061013257bc9878f970ac6033439680752bc609dc1738774870315f458242e7863221144e688f12a72) (ReplayFast.packedGroup 6 0x21e4886404b80960bbc599404b849a0cdc02588ef03f1012e113872d00962c9410183870b76203c17c89ab166a31ac1998b010aee2c6c429884107b643447464333907e0f6c868834517ce1a1a17cc4cd070e203c4d588ef18d6080c50183f30e9a0cf48688345063a0c7c343817310ca219c2258af085df012c592803f0d49089e02585bb164a080c1c3824d066e089c8a489bf05f223bc4d588291f8a0bba17cc203070e434451d928105df2ccc01f8b34844f2c941ed83f3166a00fc5998a3b1c721d5c41f404b964a2cc410185bb05de012c1138911122623c46f980a7022e0be4713422796620bbc59282f300962c6c18183870b76340c11388f31be61f24713874124be2cd2113cb3105de2c9412682f300962c6c18c8303040616ec50a80a7022e0f6c0ba8b35107e1cb43e58cb3131e13241138bf7190e29fa177c319070e0cdc2dd8b31060609345018b331f8a26ac4d889b318d623bc6f98879142a0ccc5928203261a0e3c0538b3507b60bbc68e8e2685df05cc26282ef00ba201c4ab85db1efe15542784333866e2cc4599824d1f8a26cc43c85bb06a20ccc7324351866e2cc41268fc5136237cc18184e7066e2cc41268fc5136237cc1a894e91aa50d463de8dea86670f6c1f990d71669012e5018303070e0bcc58d82ef122637cc48888f10b76080c02580a7022e354c17cc3db1a3a2cd2179c0eb02ed012e3de84ef0406131418c83870606280c4b48c5d11e235d48a48685201609748278a1502ea107424689210a3246e402542ef8c6e10a40ba8a74844f0e1c10182272c7e319c8fe42ed892a17142ce42e7a0ce15ec3f442b193522d8c5fb89ab1ca208b412b42a381d60fcc005880904d20a8c304856f066a03fc8ea42a3801603ac1f98269108e272c613868119dd09a61098a952cd23f1a112c0150c4e15bc964822f0aba157c7b5826c827325dc4b389cf1a865722087c815012d03ae07580931012215440e833704c2043c2dd8b42821f202408740eb81d6025c04940eb812603ac09c81c98dd237b43348536827303ac4048d3f19ea0fcc09c81c9154104e61f98cf501d6202469f82250272267a112ca9f03932f0cab14131862a474a075c09319ea202407585bb021f3cc467740eb86e60fcc18c80d10052282caa789e281a33e7400b4093801627cc1098b01012603440759289151103ae3748cf501d61e240058337104621149008e2481a3024c0058b0104262bec1f989f310462bfca8b865501a21f7c54a8a490b163f1a068c00b15fe084c57d80930b96173458083f313e60cdc5568f23070e08ccaa58ae910da201c44f80c7139a23c44aa9298818f27c480b88868127002c58082131046024c33d951719de271443c89bf1aea002c4f98d35148a386c6d283730fbe136c775409380162bfc0498b01101235dc58287890e625154581828b011e0722049ccef00162c04404809315fe031c6bb8b04818f1e246574093937e25a40058b0113e6208c33d8ca72a2e2ab43ef8a9515d20fcc4df88f121020e244b48655138a21e434189552426112c10281fd10be159c403400b8016024c047800b018e04c406880750a8a068c338866f10120a8c63686191db9034608780c7026219bc010854501a2360a098c10f01260892087c0c70cce043a063c093018e151400588090262023c13480750426068c636861901ee0a2ca77867908fe04e490782e7077a008407f80c70a8a25a46ba82b103ee49941b88d2c85cf008434d8b2884d3024c005808f0262151413480d1937e27044e2894b1be621e46998093018e002c29c85c7044a03dc0c1862901a22a4c57a8aab0e820c0c1c98d531c4e452c3c782e708ae148c49e929110410b9e1c983030b8e14e42ab811d084d034604980d1242109a62e380c7012604c4404928d253d034622a85c70a72024c06388230e8215f46c18ce913be4f5c4df89c1137203dc4b4894b1be62fdc54685571e5a449c4f890451aa614742778887111a201c06888de844702b41b44131818e043c36d8cf3101209ac402410f8126002c047809314c6151410980750b8e031c0498cf304d2142c1458d7307c651544e2878910f22f7a049c00b101235dc404800b018e215465c8fcf0262091c111810f012618849319332848f15c42b7861f24c5088e063800b1f9e215409888030a8a084c03a88091972208c1118247012a024493192c90ad60d7c30483db21724672123c855030a14b4173422390aa202465c822f1f9e393c123881d17aa200c1098351216a088c1eb806b0586181420b8b710fa614b417982e7a4c60054687924c826304c4063800b10aa20247278fcf19720b9c297852d002a063c176896905de0be42f58e39283a33c447242f9801615147e7821300ea2154173852f026214b400a818f10120bbc6c18c27103a0dc4850828a85df0bb46ba80c700163f3c2a2821300ea171c40488551972393c41180210bd62dbc17789cb184e15f443e42ef988e211414580c7001621544048e4f1f9e0bbc3ce82d705b636bc55a42ef80421be417688090016031c42a8e4f1f9e1eec437898d0f3e35d42a2821300ea14e4145894f0caa0c8448e42ed818e002c7e78545042601d42e3880910aa32e472789bf233a1a341ed869107c60a2a173c131018e002c42a8809197206160c2862117f6193a0c2c0150c3e)) (q (ReplayFast.packedGroup 6 0x1a7e58f8b19158e2c748a78ab08d370c6c09e891d28ed1a3e013802906891a064e78df3139a25a45c894648cfb0a2c572466592e21412327c49b092a2e8a2b3c5670ab9190675581a88c630c3416745ed87e20cfa282c5610a0a118c34f94f48bb71d5433485c58e4a1c8c84f93a0844719dc7b440b7816e231a058c0b10445095e623832104ae001c46341f987c618c442381f92a3d158e4b886972b4d148e4308463083d147e07894228a2f19acb4844e98cbe1ab442f87c10a3e201a262c31f10cd0e4640586cc86d716ec346430f8eba142410b94f508c6008a0a1c50f199e189a012c02502850b6e14a8e6084a34e3c2b541938196357203ac4e91e21009603a8b15061e009208eca810d69009603a8b1515f627dc1bf839105b62c344078025135626a44d98b1704a2240c5fb8b6310f234bc588811d158a064c5b08c89121253d41ed8ad9097a108c2108e750642311c8e281631481064e08e8ac507220b6c5868025162e4d8c57d411d80ea2c541c8837f05b62c3440789a917ee34bc5888afb004a2c5c5b189ab11de31ac12887bb0ac618a44fb811d208e423456c80ff0326322462f855d0ada2c3c240934e832726a45b1908d063226cc43c89ab11de0f6c9898423067e064c25e811302d60daa16dc075162a0e441bf8afb13ee0b6c562811d0632203c56c89ab135231544778bf70da634bc58b8251162219a43ae90d707b64c4c19e846317190b6e03a8b1507221eec1bf8afb13ee1314512880f15b2318c2ed89b113522c3c1ed8c3517ee21143c088b705b645dc3b080f326910b6e333832b15d601d457d95250e4a2abc9858295060607dc960929705b513165758075162a2bec2628b16872301d458a8aeb15f62c4c1c88b1724462b6408e8ac5098b469c28b439180ea2c5457d837f1626171496083910a4626ac61394af136226a45fb89f718aa1b4c56288450f02176c2f688270e5a0fd44bb8641098a157496080f300e23cec297808b09562d3c27246418e5a2c4c4fb867b269203cc4b88071194612f45398aaf1c222e3a2f6c3f515f64b0431489f7173612f481880708bb701d458a837f0c5227dc2ed85ec8c6f408cabe45db935626cc31b8c2710f24984414439180ea2c541bf862913ee2b642ed832107c6203c4d58637184e0e42302ccfd01e917162e283e30c0a2b622e2c5c5054a01d458a837f0c5227dc4078637935652bc613930311b118162e282a500ea2c541bf8aeb15f618a44fb83db07e62e6c562832b0c0a2c3440784c513561d6c14a8c6b232a1c9432992128b8b01d458a837f15f6176c2f683db07e62b141958605098a171414a91948c0b0cac035806f0eee087c985948f12e2328a2f6c075162a0dfc6e245db80ea2c541bf8d9b15b117163ad806f052a144439388030cea12dc04a8c051b8913162628075162a2c34314880f135631ac6138a0d161a27dc58880210d1a345462d8f208acf2eac0724563898a182403a8dc7162915561f98a8906324ce22a7c07d248514b669691b902021f120fac3192349027614d8295013a005425392ad03e9148e03a880f162914768e28ec116fd145e2c38a968a271d2c41044e990da22f2273c5ef00de17b42ad84d30f85136e6168d4e898b01d41bf8b1488d3449c4438a588717195433f8b5485b7492c54b40259a5601d458a87411b1626c46f982db071640fc1bf8b53098a00921c5c075162a362c4d48b63135631ac1bf84c885b71e3c16d402593ee01d458a8a2515b2362c4d58c270e822d74562832b10520fd41ed837f16a605d44d88df313522d8c1c591a918d620844648025179211a411d836688d301d458a8d8b136237cc3a08d531c4e13bc16d438b80ea2c546c589ab184e31ac1bf874113ee0c5c3fc831916a620a434293fd158a05d41ed83f503ee0e2c52e92d31b410b6e03a8b151b1626a45b18bf7136237cc4d5897d184e31ac4fb8a2506fe1d0416d83f707ea11a48938847104e132426d87f90d0a4ff4519838a89b70dfc1b391c514f2133e8f2888889933624191836688d31d046e8925b1e42195c3c384c9100e236c49791b30e1e0744144402594ba07dc126930b0049116e6c4823a871701d458a880f135631ac15a874113ee1fe40e9832516a61a0c53893fd17350b6e23489aa8287116c585411d80ea2c544d6884507ba0e2c4238c4702860474211414387ba0c6c488890f11e2240c19f83b528be0b6c0cc80af02ca050a08ec075162a26b4623884507ba0e2c4a3845b023a243c21082d716fd04761ee831b11de240c19f83b528be047416d8a6088fb239c182445b80ea3eea22ac66110cd0cc6198812c88a3483c38d43998b960e62218c8091a2510b62258682883b424c2ae855b01ca03bc231866d24290f06337928c875f118c6be43a1960e14e44ce439992a226fc3dc438f97ae270a1bbc23906cd064e4d9887913522d8c0c98422866721940e7918482df0e5411a880f16ca49f2012c3951d6e203c18189b1135226cc6f98c3517ee21e4012835102de10849488427104a20846a98e27117624f42778523128e0cca0b7c3f702dd0d463a38fb0804b0094014825c86670e5440789b1186a26ac6138303037e0d4416e833286d720849d243518f7a13bc414888707ea201a199c39920390be663e939885df2c6c5ac953c844f0dfc86681f993a6) (q (ReplayFast.packedGroup 6 0x1d603981a300ea36340a18061007e20240bd80fd107e11e442389cd035e537c1148a11032d08a60d1803f00c235d41d5880d010a06b601281ad023106be6ba80250ca619bc0428319123a06b629c8d352d3103f60bd807300ea36340a18061007e20241ed8407035a06bca6f866f045203f442342299fd608a207ec9cb127627340d1802501fa04cc5238269158508a640493aa81fb35d481180fd019203fc70a81ef1cd637220d7d313101219d42558d9f100906b61ed817b00e601d4030803f108e068c1d5880d13a621e435a8025052e10841818aa71eae04620bdcd8d0286018401f8073034600944048d450c162b1c0bd883f08f22ac47598b1b0cde2844a6f8197848a1b5a0bdc073034600943058061158e0dcc18c89fb0c2a184c01f8d452cd20f6c98984bd02f621144e689d311e221e47b8823082f7101c01f8073034620240bd40758286018401f80730346009440485bb107e0f6c2039313097a01d4423884502f71e043f3866f100a0f0c9684075939a274c4788d7510f205ec57e8ac713f638548cb85c906320dcc4f08075084505ee4e98879139a35d447885c30b7a27cc5618dc906320dcc4f08bc3067e409c41088a51715046618c8373108e07bcb388d7b139a272c08c81db11e224ec2cf859d016a065c21b8867115e05ec2f68140828736345bc8b61035a1d740398259204606bc0a1853508f506be12c9023062e01cc0d1802516c205843ae8b790e5a018401f87810e2a1c5c130848f05d208a4999861508de210c4e689cb139e274c4b3893b1be621e435a81af222e2bfa174c47f0a6a56e2130c50f0a1a4cca12ccd8d16f22d845a281ad90061a920a1cb6102c21d743968d8d00e620240d6829b002a063ca6f8061007e068c4048805062e08a423f814284530094114860b0fce59a4a248b1b0a72195489c4229908e27344e589cf13a625a46ba893b1be621e435a81af13e62bf45618aff16020dcc1bb9585062214643e041af8d6a23c44b480250a7224749fb94b9004a19846528655163257dc0f783731af6167c4f080b509d1050e4048142835b01cc0d18b792cea123c39584412665050e8e486cc824b15742af845d0c0502a628785030c9101ce03981ad10123cbc054812502960962092ca5300d601b44048461087604942b8856b169a03bc9a4810b2b1502a605488091e5e01cc0d681af00e2593c114814304b3408c38e94de8287202479780a9035e01c4b27822900e61e04787867508ba12ac195855b1be211ec5be8d65257233fc2dd8e63258211bc23f801502163194304814310861b0c4e689670ed631fc3684229817e3c3c33a84ab291506be05488091e5e06b414a81af0ab615741858803204610f4a6641af901206b405481af080a0a54037822922c6200c81194cd16d6276c22086030ae215ac687870d0c7a2072114c809035a02a40d7840507fe0a540378f2f078a3c3c65082e909fe09820d7c29507a20f544019023299a2dac22082588153202403981ad0e264c6438b8715260a201494694df07aa06bc0388b611da645dc07c82290b7602a46f8855f08fe032c6d292168153202421d80970ad616a405442299012156c2ae843b21c6025c2b88123285d06be03591f70da901ce0d688091e9201cc14a829b079200941e588030656408c1e7872d263201c45298461087615c42b58125035e03bc2ae85bb1cc643c4224880901f236fc36186eb04521b444df876b0caa50e21e7c723169e12ac87443cb901206b47a48f0f100a19bc1e58a7d06690f2e0d683cb07a601cc14a818b00e2137c2af8073101206b47a4829507960f4c0c5807109be20143378f0f21560394b0043cb80e620240d68f491e1e0a540a580bf2c9e01c21e4c29b052a06c4a9d92f7002a141c8bd8c39079e3c3a039c1ad1e92202403982e9100658e481142e99e1e03ec1ec4073835a3d2440482e900e60c2e78780bf07b101ce0398803204637ec395407385d206b440491f7077e01c418582cd16c23b4c8bb83d107aa200c54380730ae10c2e7a48c9b0e4a48e498988030cea02fc62042e986160ba41dfc4e309aa1c9a174c1ad061647dc174430b9012158460f869285d3202403882e929be4b442888a4f0abd0ba60d680711a163d2440186750cde19a476782e904c3098430142e98d2615820d6c809035a0f2c6c688051e1e328405f8114835b202479781ac844b37049ec41ad8e36169c40481ad1e1e19d41e4841923c21cac21e84410962156c529855f266615c432286270c7a048c8c641ada0462024a6f81ad0e420f5c1128cd3262620d4269855a835b1dd440494df204634f4112830b1cc60ba400a81ad26863fa45b08c89077e1c9a174c2e904da2de439342259a7a2024a6f866f03ba408c38d85a704c2110c20c82248887408c0728a7d019202a40d684150885098607c80eb242e098453e90d31a811dd620c91e08e3720241958f0f1e5e4a346ff90ab019206b438d91e10eea0a541df91548eeb4bac39392e724711c6e39092eb2472135426985608b4f202479781b1083647842d385b7096a537c53e866f0669169e40492f7263e537c5b9866f244e3d442d39580882b062c20a47199156201a198c67706611c3e6138e9e8dd73a7c41483f3158d1b2e7e7809686233f243c4831116091ad66908b048d4b19d438c814b07ad) (ReplayFast.packedGroup 6 0xfc06680610346009429c800f1c7209dc7ad9562803b00740d18025001e015c40480bd00c605dc0058d7716062c049ff8aad160a419c09c8d6080c7018c00e8d50817b018c00e800f18e624dc07c800b1586024c1f9826880c703ac0318809017a03e40ae845f204614ec039880481d720246bb808e80c7018c03680eb02bb4a744048d3f003a0574007803f0212015c06681a3004a0eac406817b16022c6c56591030b7a264c6ba860b035905ee0bd853902322bf20bdcf1702f65a547cd8319183a2bca0bdc23506060dec4c98c5d12ce096c35b84892af1057602b929d101234fc0d18025001e2adc55a8f57154e2ac432e814386322504601406380c603aa08ccb0127fe2ab492c8ae881d703e405ec8091a7e002c00e800f16024a24007800b1602015c58181a32cd23612031c8091a7e007429d80630cd601ce7f593ac80c730ac03081a316fa018c20285ff107d00764048073003e19ac230909314a6157c06580eb16b234fc7d586e500a2007405e90251856201440b86a7062e04640cf841927c904660078057021233047aa80ff0396558a05ec8091a7e2d642dd80bd01f103ae03984610abe294c3358809251a33fa05ec00f1b4a0212039c8090a7601ca03ac00f00ae202464191731afd01ce039800f00ae01d4a96924d0abe157405e806b0bd2062c2f98d97012a0a8420d83d4817b01d4a96964f00e2515c03a952d2c9e01c405e855f1fd6408c40480eb173210c2075c55d0b76003c02b880901821ba407c962b01d62f548b992a3195d02f603a8feb2a5a013c2ae855f2c9e01cc811800f00ae2024955878b1b52213c4028ea12a120b8c34b8279074501d600788092ad101ce0078073017e5504b294073901214ea007c11900e6015c007802101f2050c396883f0bf217ec41c817700ea4ebc05e855f02ba205c71b8dd682bb157c404811508ce10ec96140bd80e64ebc0a1800f0e5a20fc2fc8057018602f4404855902f6408c0ae81851a9105ee338847f1e6a15aa0a1c00f00e6015c4048143004203e498985f902f6156cb2793af08ba061635d950e82f7015c0078143004203e403993130bf200fc06680c3004a05dc03a80bd0d3e182c42189cd11e20c1c1ed83191012287a0a1c00f0e5a02f403986670db634043518463111e0b2498984150ab9003e0078119817a01d46db8072801f003c08c802510121b7c40f8075001e1b7c4d38075017a0e8c03981b11012015c36f93af0286005401f902301f62dcc6a08bb3182e49420a1c09519a2200c33880fb13b9046605e800f007e03e40bd882713722fdc08c80750ed6306c0a1417b8b12003c01f80f9023202f403a8e4d0b82050e4fd8ac716962ac2007c057019a046405e807502860094061869f10b6003c64b8c6b074626445c88108801f050c012811900ae030c05e80f9019a01d4039885b02f6325c6c389910746003c61381090ab616ec6af417b8d3e2e447578acf04ea2ca20a1c057019a046405e80750d3e182c42189cd13a61a044b48d7510f22cdc5058d93159e2ca455c8af526221ec45e3930906fa2fc4225845310ca040443341199f9e02f403a817b203200741d140bd80e6015c03080f9017a046439680210cce1b6c7d74119817a01847e78057019a03e40a18dab0b7604640c28073017a01d470290930cce1b6c1218d4e830b02f40bdc6cb00e5050e304811980e602f47e780751c0a2024513933329ca025a05ec06101f201d402b8049019a216c08c80bd004a2e746c34119963a2c7c55887311ad502f603080f90092015c305884717e6272c010870e80eb01d403986e32cda015c02780bd1f9e025c51386671bb614dc98c823d0ef502f603986e31b0e216c05e866713450266b278dcd0abd01d6060807380e6002c07c803f02ee01d402b80cd00c2068c01285390756203442289cd139e37cc35a80990b7a182c08c9694813301cc00580f9007e01840bb86b512d201d402b9465123e18da03ac073001603e463986e300e6002c07c8057007e03340bb8845139a25a472381a3001603e403080250a720eac40685bd0c1615e408c9201151d01ce0d1802500ae27cc581807301f205dc01f806115fa03345828ac306320dccb348c1b19ca27344e589cf13a623c44be8df310f227845f8807518e62bfc4d286571b5a2edcb38849503ae0e3c4324075960a03345568f9b15d101ce41180571606068c012807315fa57c4b348c1b1d6a272c5828c2726f633bc56140739f9e015c58180cd160a2114398899f139e2b0c6f980f71aa62ab202bc07500ae01cc36d882e80e7015c285807300ea05dc00580931585015e03a81770016026403988090286015ca8b809310aa393c561405780ea05dc0058073028627cc0d188090cde1b8c07b8ac3151208ac95487811d5a211458289cb184e015a0a1c07502ee002c0398aff155a068c0bd8b0102862c14986807502ee002c039880907822b0a0a1c66f10121e8442a86df21921b340a186ce82f701d40bb800b00e62ab457f809910121aac41e885501262b0c0528cb90f021a442f584010eb214bc5b887f1030a0b7c1df414382564abc39540fd889a223204dd2b3020d01d603a80f9001601cc0d195f12cd2211c4e58c2719de2b0c41583db101203f42858dd300e6068c04d869081fb03e40058cef15862bf442d96411d09)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c0268ab10516258c11580fd163a567c0f08b1881fb202433786d71c89036602180750086011c0428111074600fc024c04901f1011e07e901900ae010c558808515da011c1c980751f9221144e68c5d01b103f602b808500862ac41c989fb163203f458d823300ea2c7c7e48303108a27344e789d312ce37cc43c8c811aa61f2421391ad0c5e13ac0da888681fb015c58c800f051602140218ab10726202407e8069158e0f7410193370606444458f40fd80ae2c64007828b00862ac404281111012444c58f89632b3e08ac58e80eb01321b5c85540ebace62bb2021c057010a04440219245017b015c40487c680870214088839d001e015c05e80f9018220cc476890116c62fdc01f8b1f05162b1c1ee8069108e010cb3285991ce902f602b800f05160e74563807d101207b2042c085017a00fc02b8a99001e0a2cb3680c118e62c6c1098afd1632009432a85391f920d4c422408580ae018c02b8085017a00fc6c98ab106062a64007828b073e03ac028901916320c841bd82012b3e2c7433c802501ee35d41b480ff025e3d540d28c6481ef24444e691ad084e311c4f8827c81d7015c54c80bd01d62c6c558803f1b261e2442289cd0f2a24a2075c057017a00fc6c9959d1635021602b8a991c0a021205ec057153203e40058afd017a381403140bd80ae2a64404965a812f3e845554093956a0dec007828b00ea2cc418180571636023c7c290e515962a7417786f11251023e007828b06421b2203ac03f01f2002c02b800f051601d457e8aad04262c0475b953280eb015c03a408580ae018e0078f1e80af05dc005805700c6021456180f702ee002c4118809102a204ca8b408580c605dc005805713e60bcc042966d152902160bb800f05160c5448788f907c60e2421183891a5a044c00b406382ee002c02b800f05162ab40318ac3062a243c7c28b051f9e0bca031c05702ee002c556800f05160f8c4f9833715d225ac54a8393008e018c58280650606494c61e8aff08422444487891318ba309c6f98d57186e3ae41a881cf1606082c04688c5004a173443d406380ae05dc0058aad12d62a541c9800f05160f8c4f98809009235dc1098b0115fe00948d780a5046a552c6ba879b137624444e6874b13e2204202bc80900c6215440e837100ad018e007828b02ee20240318085012e1ba469f90c52bc61b247a582f5009e023c3338a270a6e376c11e827925820ab2047c063010a05dc007828b012e43144048d3f2bc6416c18a90d9184e208c0e492ec810b2024409809680c70214007828b02ee2024aa38063154e0c540f64063801e0a2c0bb8131011e373c0bb800f0516557c0318acc810b025c5ac800f051601447818321010a2ae403180cd1a2207847fb4085812e003c145832116b23c0c0bb83e310120214031905b27e62ada042c00f05160c8404b8b591e0605dc1f186c92325018e02b800f0516202404b808f0cd2018cad1935300de39fc78392bb0db639dc19083351baa205c6c74063801e0a2c0bb807b101243645538ac121962b3c0238303084224444868c5d17ee355c422822b0f0237f483c405790aa325c4048fcf001e0a2c0bb832120b6015c61385bb00c501d6007828b00ea02147814075801e0a2c03a80859c0a001203ac00f05160c84404905b184e0cd42dd803f01f2018e0078c370515018664b8d8712b60e7402b86e91bae580202bc55d0ab62a4419a401d83ca521a007c00f00ae0074031941d00c6015c030800f010a575c049837b165e1e5c3cc803f003a1b4463c80f900ea008471c88090a8623e448789cb20b64c249368847064a1824632933301fe0db405e8b831382209c2dd855d0ab6492c70040bd8d0a1a0c1278427235a251c07e409380c6015c030800f010a575c03a801d007e03e40108e39046a150c1bd88f91396390a042c08500c200fc07c807500ae0074010800f00c638e4052836f195e21146e589e30b7627344e584c10ab603444b48c2712fa11244148a0d0e161a240ba81d114b90216030803f01f201d402b801d0042003c03186d1195e16ec925833480eb015c00e8061007e03e4005800f00c6508457f40618126021400e8057019a018c03a80f900c21a7c0618025001e3b541b78c1b0e5e1a02049c01d00ae018c007941c80eb015c00e802100ea018c0078e3908265072042c07500c6003c02b801d1c7205dca0e8021082501d6031801d001e015c03a8177283a002ca1040758346009402b80cd00c6007400780850a72002c07c806100e902165828b01155a2bfc4d28e0880eb3c5c0d180250a72003c031801d00c2015c71c81430109018e00e805700c60304087807505ca009402b80cd01f20084007822480eb024c007801d00c6043c02b80c101f2008471c88090d86374caf18acd22e601d46578dcb004a16ec2498fd28127018c06080f9001e024c36182a28127018c06080f9001e007408780570042033417282250049018e00e800f1012018c05e81770126208c5618dd32a2d02f6031801d0346009457e80eb00ae2c144d280cd15fa068c0128ae9017a2b0c753806101f103ae00e8057007e03e40108a04817b0c6457f800f1602015c58189f30346009471c83ab019a2c143ea89a50f82264c4c8896912ce24744be8fb72b0a226474c854111ee21ac471915a80c7007400580f900ae) (ReplayFast.packedGroup 6 0x50da0d2c00b28cd068e00590dc833f002c6864197801654d20c5c00b26150616005941282f7002c9e6417780163c2a0b4c00b19c1059e00583a882bb002c42b414380162aea0a0c00b164104c60058a0e825f002c42e412580162ce208cc00b074d045600583a48227002c59e410f80162162086c00b168104260058af681fb002c58340f980162b42070c00b1545033600586f48187002c59940c180161bb205ec00b165502ee00586f68173002c379409d841e54a204cc00b1991025e2ce85a3033202e2049c08b1e86353a047c00b093d023638c8140810b49bc74f8ada80eb124c2d040678086492a032c00b06fe556a031c00b16822ce459593d51a6d0186392809d0e45015e07080c8809321bc4c640478016283c5728b39027e04ec3274043968e137c28f928f267e48e496d40318016215c180400f864245ba006c8611075002e0068057001e0a2c002800b0092011c35582130dd231cc90080308017003c1458049008e1aac1098025001a4314005804301fa182c08488470f1227344e589691aea259c481826f02861acc48e86b12d2e4f6c83d8475190a28e2023c049008654f40238049008659b453b40498016015c02486ab008e030442d8060809320240318065012634fc024406580ca018c33d800d00ae202485986db0cce564c2b2847f00ce009403a80f901823524654841d00a2156473185fb106248a41754075801e0a2c1b983dd001a4314005804300fa17049938bcf11f2243c6d28a5b122a364c0db919325220744154820906ca23044518b8a80cf002c02b89d710b50196031800b001a015c5678ac1159642cc36d8065154e216c0058043068e0334b3f40658016015c3da40638016003402b80631596019437187b480cb00345648ac100162b3c007804310120a5c27b8aa70606019407c808f2326340c8d683db1846009403a866f100a312c03380ef16c23224284941080eb003c145800d00162b3c4f38043019a2b3418387f5010a3e6a032c00f001a43640324067801a003c40481152c9e157c71d846680c7003400790c505160f741b98063012601d419f80cb00cd01d6007828b042a23b2033c8092c9e157c233847f1e9e592c999406386e6003c145800d218a2024060869501f101260068acb00ae003c1459403121e01f407c80c1012500fe51881388017003c145800d00ae001401f80f90016003c145800d10120124561807d03d90126007803f021a03e2023c05700c600360238049001a1b0c03a400d809224a4023808d00ce084c00680490212003c14580972d2e059a04bc047011a019c00680cd0092042402185750231023637480490212010c0468521001a019c06681131b790236023806704265a5c0068e39004a015c007828b293a3d72033c049073e015c404963d103e03c44a6805104e204bc0b48361241e599c092404980920e74033408592f60132033c0bd01f901260238075009203e4006804300ae003c14580cd10b6019c64b83710642344436482351e7a2a32033c04701250126007828b06423c0c00680c3008e00fc066804300ae34443158235012d00c607c8085001610ca006c031001a03f2018c00d008e2024018803f018207c478a86f10132207c1a4808a80630124007800d008e015c64b8d87073a01d4378826300620092024c04700ae216c02480bd00e90126023839d00e900360218057001e0a2c0068b59011a009430580bb001a19a4023854b2c5a2d64021803f021201245808789026101260078043008e00345ac86690a9658b404680250c16211c4e68d7504e50036007828b00ae1be4023804300924264012860b108e27344e589cf12ce24ec6f9810f007e042409781431eba14fc2a085392d2e4f6cb4c89f30faa1e24a408e991c260acc8088891001a019c09c414397d215d4793865515dd04be4048e351b2a492a087c809073e015cb2b40bb81f257c4a8f4049808e24a403a86f0808f010c024803f008e1e04066866f01761b8c09786db073e18d408780250c16211c4e5890302864b4403580ed1861050e007828b06422024140812b216a0ed49b483db2aed04be0248047007e03340f8812f01f902ee3c0803f019a19bc404892d28e1011e02480bb0db624a402380fc826304c45824139980216fc2d040bb809200fc02180bb10ed04be4048a2301320b1423f808a821f19e406140bb8086003c14580bb021e59b442289cd1396273c4a5893b1be62e440898679004a04c42de812e82632ba4b3f8aac825f182c29c8575148e3d740c190eb15de04fc504862e822726942ba8d90821f02ec07eca7700850366a778c95278902ee0248809018218d405d80fd0cde2ecc16286c504d502ee02480c10c6a010c02b80c3004a182c72b8b91289a1cbc7de8d90809b1c2c0f987088093013436d86e30092003c07c805710b6590478180bb01b24a7c2dd810f0cf238fa087c6db001e5622075c88b10090366007828b137e26e46ba8bf71bc102ee0078043004a17043058d5a809b0124026403181f2010c2e08f0300ae003c1458a43017600c461b408581f2002c02b800f0f5d013602b838c808f202436d866710c22014282920f069e11846654043808e010c04281110746003c145832100ae010c55880d9163e02141c9810f009a03aa087cb1b25be4a9a026c057001e036458f80850222)) (q (ReplayFast.packedGroup 6 0x1c1d4883f07b600fc33e83b30ac2424412d43b387e20ecc2ad43f1882a527c01243b39ffe38ccac1841284b70ea4012825b0266360201fc3a9107e0f6c0928909262600fc09c80e086eb19cc33880e4833b03e413089b682730ea432b867b028204c42ae855b0212424422e841504b603941bc83a5002a0b4409b80c31d2a274c709826110f206dc21141378ce6538201fc0f9028204441d48efb121a2fdc423860904b6104c2699042800f19ec0e581250e761ce40a0872d007e04e4003813700fe0b4400a860b109603f44e98879139a23c433e81250cae0384000890908060cac7068e63057a01da09bc1410c16212c4e98879139a23c433e865700fe038407e8d3d00022424201832b1c1a194492340018c1604c407c82612ce200045f8808d9386219203fc11102ed001e09c867b039600fc33e81410c16049439d87390cae04c439681370932210c4e689cb11e225f4388807f0b76170c41f890910da21ec1ed80f9113e238c1448007063a074419e89bd068501fe092860b1086272c49d849900fe04c42ce85a1033a15040dd808c833b182c4af8515021104de09c80fd007e19f40a0860b0cf6072c092873b0e721cbc396813701863a544e98879033a182c74a8131036e257c4e6896706ea04220dbc1bb036e2e5a1bac48718fd067609885bb0b8620fc484887b10420f6c07c88eb111a06dc813842506ea0c1209bc67b039600fc33e8141024a1cec39c872f0cae1cb41d98471028206ec305884b139a27444e9896912c221e431c8137010621bc475893f0a4a122c0bb868703ee12a407c83f10406584209bc1410c16063c09b819d01fe202c2b784310ae111c639683b30c1604c443d882111d622340db884b139a27444e9896912c221e451a86390b06122c070868703ee11c4254c40306563832238c0f90762080c5d843b38c1604c42dd85c3107e242441083db111a06dc42583b11a7104e633d81cb007e19f40a0860b024a1cec39c81310e5a1e5c3cc86fd02720ecc2d085bb0b86211c41f89091042274c1ed83b1111a21e481343b38282182c49d8f6c8273049437e87990f2e19ec0e5803f0cfa1cec39c872f0266050430580fd0e5a211c4e689cb13a2274c478893b12c221e409c89091cc60c4407881768273182c09880f907622fc409c88211df60f6c41f85830b7628d21d8c37301f104e6305800117e22084432888d1386409c87d859c807f05046018141024a1cec39c8131007e24ec481860b0f2e1e6437f86fd096a170c410888d027a16943fd83ba807f25f449d89030282182c092873b0e72195c098884b139a12a4388803f050e170c09c83b3076211c408444a99276240c0a0860b024a1cec32b81310e0612dc87584a90b2a0eec19483270c9d12a60a0860b120612dc49d83ab0b3e12a44e344b78ff6166c1dd403f8e221674143853f007d12d63cb87990dfa168409e813b172d12ce49d890321d604ec93d44718e721cec43288210cae0ed41db8703050a0a1c09e8a31138622342258471112910c62408430895b300c18d890312760ed4a2f87e1050e14fc51844a98cfa0c9c02344a59276129424d859c894b24ec4a08a47064e28c224fc12502261cbc05e4491824a1cc4089448f804249ba244c21b0c6111ee49d8e41133a0c94327809688f3171c29c8c27127649e2226cac71f3e03e2221c53922fe46721bdc37f06f6050a169c31b2be905c61698170879f19d41e74001863a000204bc7fb012d01861118060887f202c36b4439900210e2197cef7065d0c1e4058306886f01ac92044338b12180a218c5890c4d006e2c4801a82bf16240af415b8b12056a20dc589097510662c484b6804b16dc01244158b5e0092209c5b3004903ee07d8024829b053401243d58bca00921e5c5e900490f262d58024877f16b40124149829200920a7c14f004905560aa80248753179c01243a7895200921d2c62500490e8e30e80248743186c012439f8c3200921cec5e300490e462f08024871b177c01243898bba00921bec4b300490de6311802485ab129401242ab896a0092145c4ad0049028639887830a421f044c8897d05aa263c5fb88430c22345c14593bd01420aac6b88dee854f19c4405801f08fe4b0a0b8c2a70c190006000817086c72f341b141f586f207d2180d23f06010dbe9038b6c8013171c0044365812a39521b0c5c12c410d4e1bd8d7886a301b451f434f90a61f921a4d187021900460088a88868f202cb4743358dce51ba18ac8610a090bb629c82ec83f71ccc0fd4027804e3492109c403042500ae0158a70805300a452e431180de3a82185c67508f5021e3368086860f19c49b442f38052235a177c66d0d7d0bae33789a085d319bc2b442e58ec221220abc66d02ad0b8e405892c85bf199ca9242b3a69a0492156ce210cf90a8e8948124854353e433e42979dfa02f2145c581026109de21d93c884eb16c401242738b720092138c113028229bc08440579fd6015a135c66f072109a611b89268017002c852426380160e82130c00b2829096e0058d0684b3002c628424580163092121c00b2a5508c600584908453002c5ab4225801610fa10ac00b21fd084e00587dc8417002c9ee41f3801630ba0f8c00b1add0786005956483af002ca3a41cb80163be20e4c00b24e106c60059340835f002c9ea41ad8016) (ReplayFast.packedGroup 6 0x24e2169c5c70e7e14e4098872d05a6337c42280c307ee27344e58dd91822252c6ba893b1c82112445585570162193c8de44258042058c07e8539024a04c4396842500161bec16f8a4901f11096010816301fa171c396842505be06bc66f442582c603f42e38539039a0eac09280c305a71cfc0988cdf108a0fdc4e58c11115611ea116c44120750736118867d02c603f40928131039a03e413083dd045a127c089867b0e6a1ccc62c8d2f1a22273447890371f5a0aa60178a50845b073413080f90cfa049411681cb021a19ec03e890f139604340988a2d1a0a23c42aa422d800e1cb4429822d072220da122c39f066508b633e81cd01f20f74130823102c603f409281310e5a14e4212822d0186197413182450d360b4c48e800f22ce25cc47680cb01b6241407f8239046e029c0d283b503ee0adc09986ff05521ce401388070d6211dc44342a9817a1b9c08a86a3100619ac064422d884a09340b180fd0a7219f40e680f907ba0984118812502621aac23a8f610a4e24748b389cb11da241405383b5056e0aa439c822c88eb19f40e680f907ba08c409282150e02425c1da81f729c62412212c16301fa14e433e81cd01f20f74118812502860f7c21280c3212e07dc05388ed120253ec29344258cba57121efc14301fa14e433e83dd017a08545fe41cd800e07340e5919f093d08b61db83b5027a04ec37f8285100e21343098886839b19f4118816301fa001c39681cd045a404c8cf810d07c60494061865d0016341466f8443139616ec481839f076e0cce0998412845b19f4118816301fa001c31481250e5a1244089810d0e6a1ccc69789cd1396274c6ba9037120621e411682df0186098c1c8839f107e412c209422d8cfa08c4098814306f60c0c9848332839b19f4118816301fa001c3148125026208740a1837b039a044c39a8733060631646978d11139a274c1168d75206e21e4199c36913f246b421383df100e22ec42f81011e21073610e81430cfa049419981cd083f483cabe4333818607246ba89cd1a09073e1cf856e839b1b641534163800e1cb42568163039e073433386d9202601fcacd821701164d220e6c1cf02c612b4003872d039a0c5c1188333043e085c96090931a9d0cce281818b24720ffc20085ef08c6107c7a041cd824a030c0e7872d000e12b40b191eb021a1cf439f810902620ccc33e83e3098e1b9c6518cfd043a01fc08a8971009e01940e680ab084a08ac13c830d2691109632e8e5111f223f44818977076e0ed437f82850d7211d42398424898f030c0a1837b039208d447c8b93120651e2199c0c30a06050c1bd8235018604940058b92839b073411b828701160ed4500890506e235d472841cf824a1cb400384ad02c647ac08680f9035e098418c873f0cf604c43968a89002e279451681f7039e35d480980c31dca2e040b58209118629520b1c4ad000e1cb4248810d0be2156c23194f5095a1cb4248810d000e17c409281131a5e27344788d750ab6118c4e988791396240c39987350cf603e413091fd222a032c41f80f902620f6c9898423084206941a2830302c60cca25bce3304e912b6003872d039647ac24f4489968e11849078b472496137c21994a902fe085c02b434386b60d7c10e816685871b9c08a4211828608d41bd8d10800f001c04c41158cda392203fc66b08c21a8201fc6670dba3b7a003c007024a13ac108807f022a030c0058d0513a621e44e889cb12fa24ec48189cd1aea00fc0704213907e4d44989403f821a02f40a081310e5a084c33e8e53028633f407c82611fe247f48468bf107ba0ddc9309029016a08dc21083b50e0600fc41b812f0f7612dc1828109098e239c54088870c1e13ea01fc65d026216ec1d4860b0b3a042401f88911502131c27d42138cba043405e814102621cb4109902501f209840978bf124c22e043dd84b7028612f480d9313050220fc2448e62822b01fc0708211021a001c05e81250e5a199c08a9025025e1b64ab686a0822b0b0c07c8667028204c4396867d07ba0d0c2dd8e630bf20ea42fd82a50c1612b439981130db20cd435080510ab204548c5434385861cb441b883f025e397c84b888f0ab90b0e07883148423001c2758141024a04c439684910e7e1cf410885bb0ba6219444e807f0a8a049405e813101c2138c07c82c30186197468289cd123a1f3400b42c381c2208c0878a730db2404c83982c32ab10846092873d0e7e124400380bd0a8a13ac098872d00fe038427180f9035e33bc4df89b911e22fdc28381430dce3414061866714e6404c19a86a103ee08440b08461068602ac7cc88648a0f04c454244e39046043c0928cfd09c6050c061800b06f6392a281c6e70a05138e16f901314e61b64271450587b60fcc41f810c89d713ac0bb4503843a328c2b186a889d710c407e8007017a1cb4118831901f233f40788213021a12440878b4709d3118ca47869d09c7087c67d44bb8e6a1ccc40344b780ba26143a944b58a2e022a254c4930829122e4228799090d0076975826d0039121e75f8c47111911c6048801d00ed0ec607c8131108a311c2388799036e201c1d8941a88e33afc22eca2910890de61d283790029001e0038431828215d4084442590ce287201fce951396271c25989031f6e15044038de70769001e33d81cb01fa049439d87390e5a))) (q (q (ReplayFast.packedGroup 6 0xc3e0a083150752306c4e68969001a001c09280bd02ee0c3c5a34315875e0034292924b0282049418a8c1b1a0a104c061822f203d0ebe304884702820034292831593a621e44e68969000e049405e924b01c206f421183db107e31a40798561061f1124790400d90c2003486b830f09b645c2006c125062a044c69789d310f20034430911501e6156c61588ce801b14940a0812f001a0f6c8b88d1b075e038218ac76710c253d418a8665107e01b403783571e8114be3d192f88a5731a4097435190a60d42238c47102b5149e26d80708a4b019499f837a881310246ae452187b64c4c2108423097a06e60dc8a408a3f182c63745198162037a1efc779054b01c4731855d030e20fa142c51902c7058c0618e610ede17d442982850cce1b6465e4285854a058c06183910be239843b78853050a377c07c428581fa14e411886f9042a246c476891d12fe02f433e800702620cdc14282611f5a0f7c3c087a7031e01321efc76f10a61fb418683de854b39843b788532bd90a163708bd30285058e3c9865d072217c407e85391cc20a942dd86f9000e04c428f891d120a25fc38493bd0936488c33e8163050e1854142451f9cc21dbc42995ed0461146605e86f9000e197485e84490ab60782285cc1b0a15145685484148a170ea40978c130a1320dc41d82cd082a104c5d0940c8a0f0df420a42858cfa0494003870b050a1c24098804d0932011c1f090f9045108f607982df0dba378c231846100e2022c11f823c8a03202c76844fb8ca605a43924485900619dc33a848489d70a2c39441ab804a10540d58e0a87770a1c1dd44e58b8e4222271c14f09ba3cec07d44dd855619d439144c78f3a08e45c244bba0662d44909447b8ce637a21ebc48108f50dce401867501f60f5a174c37305164adc012841503560ba225bc6671bb912b674c86b30d6208e45404473827a04ec09f882110ca1e3474c88670cbe11cc35844a59422111a24fc66f05d61b3c11f8497a1e2587c4058bfe8747359400a83a308290bce1be843705e5120e3c88d3088f714049c343738cde1eac1b944778e4614441458070888f43c45ee4333866639d2220c6830d16196c15a802885d3005414c82e8887b01044fa4425879615721ecc14908250f3626e8532874336ec4224089901612044928089045644142b9437386fa1c8a1acc66719890d060388309829e104a179c02705db0df41d0841485770a2c20a42a9829e009213dd0f1090614cc00a95fd0ad909a61c88414849f03ec20941cd84ee37620e5c90f0841058e29c884d139624ec17684a4810f1b64af09012806b19c423f8446804f0e341ce8070803b05541d18412800f0734003801d0396488c24f401d803a03e418c8261004e04940e6816301fa001c098872d0cf600d40868391244614140898c591a5e1cd43998d11139a23c481b8f71055100d607c831902621cfc39e81af145a2a2400b88f1206e00bc06d8a50803b009c09281cd02c603f400381310e5a0cac08281cb021a124400e85bb071a0e7491c8071043e404c1af83590186002c065837119be0aec1fb87fb182209a4688401d8e5a001c0e68027020a072c086832b024a058c07e8131003a55f4061800b1a0a27344e58967184e4a1c6088e99124d00763968007039a009c082810d0922072c1958087006a032c1af832d043e0bcc00e4087824a1cb400381cd004e0414086873f0922072c19583ab02c603f409883db247214bc127827b1bb2301c27280870186002c1d3945d19be03ec19185d707b2104c6088c4911b60b44144427b824a134c22f802501f6085c0ab90130456030c0058cea849f48e42978281078e021c2698024810f04946ec84e50186002c249865d0d8e341201ac72d000e07340138105021a12440e5812502c603f4098824f0bae2954043828104f63764061800b0cba51746828037139610ac4be80350e22124c012427b824a021c195827b006a09b46d98d3d189212da01ac32b079a053c07d81550cda085c19680351d460a448e68359024e01c429583a10c9109ee098842b0cd610f421d803719460094a2e812b02aa030c36c827a810f0cac09883d100ee0f5c69e808701f610ac01b945d01861b646ec843b2161093e3968007039a009c082810d0922072c19582bb049e0f4403b83d71a7a021c179c14f01f601c41d3852f08be1392127c2bb0e5a001c0e68027020a043424881cb06560a0412790131bb2079400e814f05a73ea407d424f804e0434092816301fa04c412742bb8e5a001c0e68027020a043424881cb065604940b180fd02620aec10f82cf20260a04127c0c300161974a2e8d0519be0c8c19289cd13960fdc4a5897d1822155c388892f10be125c8d9410587222422013c1cd02c603f40038629024a04c4396853905a60434184849f0226370c69789cd1296009c07c89090656100c2dd8e610bea18f410f948f0942032c0d485570522112435387ff0cd654b42b740279a5e274c43c8539139639044e68d7511e21ccc39a831906e647f484689411f6e3dc401384bb10420d0442f88bb05e6093c082810129d90c260e682d3021a488c00342bb85760c240d442d3884a058c07e85c7024a12440108539039a0eac098872d06f60b4c00586fd1bb211242208c1108eb4a1c1fb89bf179e252c0b5855688831e645148b750c2a) (ReplayFast.packedGroup 6 0x182428440ad827a517a016c02d177d026e3a18d2280ef0ea4669812f0eae20fc060931280030004006807701de0984006802f02821514305867d01f20f7442381190c0e27344e589d303de35d42598879015a1464814809a81df0034017800100ee47cc6e391f30c1627ec0348b1915b62b1c1ee880f135626a44d9890317ee21e41db8153084604fc2cc898311be3d8203bc001075215742ad909107e10006006807701de056405e8139022200bc0a080f919a604bc3ab826118360c644e58001097a4c4c152829509f63e446cc814303ee18c2000c26101f2306c4e9887917e20c644e688f113c204c42a28001100e194c0b48a090a22088c1e780aa82b300bc03b800d23e604e46e386090c16184c30a813713f62c645638b1b101e0c6432a84c7135626a46cc891b111207f44e14019958e3854080831903ea47f400c898a81df01dc006802f0a8a03bc08480bd000e049410a81410272044407c826118360c644e689cf13a623c443c89e10002114c24a851b0b7e22ca077c0ef005e00343264137901653bc2b7847f026e3faa09cc02f02ed03be006802f23e601dc304860b101e26a45b181c71c2a202c5ec4077805e0ea428a83a506f205ec3048159017a001c0928215108e27344b48177001a03e41d4855d0ab603bc22480770d120f6c9898205097a04e20bdc3a919a60a6c097852f0eae0a2c98a4159801a00bc8f983a90a2a182486381770aba03bc065807707b6211c5c389cc823321a40ce40e58cea12ac39140c18516009403dc4e302aa1e8a023c5612122009201cd0771bd500be1a78039001a09842f8811901f200bc023867d0aba156c0778c8916c2103472f82bf02e2424c33487251dea1ca43c08419048a3fc2023c5f1175615742ad807b01de03940608466805f0c640898131024a001c62c8d2f1a2227344e589d311e225f443c89e102b203ac33e8fb707ba3fc4001802f005a011c09f8f2b177d056608981251a5e27344b480070ab601ec2248f210179046601c85f1001a15742ad80ef02b232245b081191cbe103415f8171212619a43948ef5083214cc1cf864926ba104a0b8d09124a21ca20acc0390be20564006855b08921574065826102e2118c62988472ac6182401e880b0a664c042b74171a18a09840bd819f07ba225a0acc5f10072156c2ae800d04c2203c4d48bf7108e1824ab1837529de10eca7041198be23224989856701830a74273407b8ab610742318699262900e61a785f1001a01ec88a803921c6156c060909308c604640ac90d70cd21d7416382a482b303e40708bc304f5046600680f907b60f740dc867c8183156c065800d01f2044c070813102320984060883f07b6061c5e1819d19fe27c462388ef08ce243c2908e5e818302f407c804f04c247d400f843b24ce0b1440580c30182056413f814280f717c40b882b1222a156c03d90d70cd21d748498463030e01c4163c2bf0e523bd420c407b8ab6032c027800d0232362c4d48bf700f60f6c0c38cff2526119c9778e5f09fe030413f84f70632383a03dc00d0ab611240278119191220fc8fa801f0876499c16288011016030413f84f7108e01ec30495970ada21cc96442b1801a44546d8827baac6211c01e880b0c1228aa0dcc5f10ab6118c849950b204634f4abe826d04f505c600680398be244541cf90e30825003601c91710bf2492c00640a98842108c0da81b8803309bc3e2400d82ee00e4006801922e21d8c2fc81710816100c0549114801b00340bb41b39016288a075c3b30ab9003601c917106a200e48b885f907b6003429280eb0ab613646e395630c12274c32488790366108a075c039222a202c1a680ea849700947ff841283d3306c0add56f163901de41d852b107d006e1488d6900ee006a01cc0391cc6092c3b2860110c217e42fd83a90be204bc0f480f1081201440ad8b4724a24244233870505623834085880108d5056e1958ecf052a0c4403b8d3d02b6106429742b18cea1e8c79c92d109620a3c00a424b807221842fc85fb1cc60ea42f8800d0a4a07a408880f108122d1c233824b1faa2ac456d825b8562028a125c32b291e11c418841e9807217c40bb41c7a0da37aa01cc039107e1d5c64480f30c0244540974095917e211201cc039001a492c0e3855b222a03cc3b6804f0a4a20fc98c91f507be007c21d82cb058e0b14400880b0316030413c824b2aba02540488609079a4c5a0e3d11501e630ac41f41bb935631ac6da868282e345c4201877108c6148c03acc9d0ac100e69258176801b05c42f8924b007205c42f88075001a44540798c8916c2100c8b880a9869a07a42ad84db212219dc78a872310161edc66781c7015105c603a8039025e180203ac0390c02003400c8757028205c4078924b0b760ea473188351b2a306c3058143139a272c6ba893b00ea19f40e4866f0f421c8c8488b4680eb0cac14a8311232a04cc03a92f882e300e400c817680730494006830f022634bc4e6896902e217c40038125007202f20b8c30f18b2003405e8113024a34bc4e5897d176e274c43c893b139a35d44b4959f02864fc42498007042a04c42928545028204bc0dd883b0752398c0b880e101e235720b8c49b093212540de8583084e3c84264817108b106ee0a0813107b6100c21190270cfa06ec026825a861f0c3cad18c6923d5)) (q (ReplayFast.packedGroup 6 0x3f408981090262000c396876516c22a2c730812f03e600f40e283cd04c219245e2860921e2196c32c8d7b05a204645df88ed01a60672097c003001a03e433e87651cc22d841ee8075073e104c28382ab082e09840998149029a517cb2f890305ea072a072c03f000600040f9812f027245c4072861f0f56129c2948ecc81cb202c0724139901619bc41c883f0c7a20144058250825f04bc3b28b611cc2102c07681c5031a04e402880bb054e04a40d3815f2a8104e6a11900d2c3e483a072c0e50f5a111a072c80b0cde0394a38412f872201d41cf80490366104c155814d16c100fe001800d017a000407e81d7021203bc07c826103e615f401f880b007a129201fc319007e044c314872d16c2071409781430606402c100896901ed04be3b28e61101619bc01e83cd0c9243c4120843f29bd04665fb8b63188e449c4f884cf23f903be40583c081d71e0426e40a98cd251b422f87231aca566452f8feb21e214342b64049872201d414594f4807f0e7c024400d801a000c000803f1bd619a43ae87810f121c8c392946d00460af40f28e6121ae02a445380e9aafa12dc1a5822081532c04abe84b706960f0ca51409b829a104a01fc03f1bd501261c8866f01365974024409b8f5a1eac00a815504ea0a2c38a9314807f003400080030136447c6c589a917ee02a44d48bf7007e27c403a82ab05160e445b18847033603a42bd8d2d15a903a6032837b04c245c4907895881531e3c3c8888911961e243c0862901520dfc407857b135626a456a8af116c60c844058b7f0a7203a2054c37f0f1e1e4444488cb0f121e0440789ab135226cc6358b6310f215ec4f78af10cde202cb2e8e61011214e407487f9006e113cb0e409b95d20dfc6c589ab135226cc5fb8b6310f2026c56b8321238a161c12b409b8f122c044058c6b0cde2bfc57489f30f221e3c3c0965d007e398444488871196022407580e90fee15044e1809b118e132405487bf0c5e05b421340eb93e61fe401b844b2c3903a61b38941197659dc12680ba81130e7c024406991be120a024c39104d20a2c155931300e2093c0a78616803319a43ae82f3072200641d1828b262500fe4f8839f072201d4209828b029e4c4c644402f80921e7a001c00100060a8a00cc391107d000e001803f005e1e140008019108a27344e589cf11e235d46f980071aa6050c33e800704620224061806903ee087407c826119ed02264be82631e56124c03a40698cce202c36e808900aa501a01fc001005e0064003803f01f900be0008e930225000e000802f000e04940898c5900d2000c074812518b2044c084800701f203f429c813104c234bc18c89cd1396273c4e98bf704c634444788d751c8237cc43c81fb1ee227848d48d5323ca2192074c32b0806000469789cf1be6354c0a1948503e500fe0eb803f017901d61cf826880d300bc0928113017a001c00080fd03ae00fe40d8f20805f000401782a2803720fc73085f70035000e1cf8391000620fc20a84132626101c1e283c728da055416a83a72afa0054127866d05de03348f4402f801a00663c28dea801b00047494003861230aa000c003005e050400680f9000200643ae8cd50cd204bc01f867d06360f740348c1b1396240c1da82810e521c9477a87d100fe1a84231841880d3003400180f9007e19f41ee831b005e000400c8cd5025e19a43ae83a901de435c72f807508c201a40a180c303920844055c8f90f0201de481932a80d319a43ae86e7066a418c08a814d0e0a104c84f82d906f100fe01780010032335409786690eba000c0a0800d01f204e4061807706320d4c0a186e720c61a8410d84631cc65a0200cc003001a03e40038125003219f418d803f0186002c422865d1fe2372c4e6891d0266124c2cd83a9004900fe00180190cfa0034000802f007e09840a0860b0cce03e40848069015629cc84b86d903ee331429883dd06360cf499b88ed05ea2fdc66387ee8157001c0898c591b76212a034c1410c160f7418d87730ece398c62c9003109500fe1d480ea8033000c092802f001a0004812812f027200fc1308018807f000c061800d01f252c40a14019800600bc0009025025e04e40058007024a030c32e81410ece006474b89cb12fa1c2400680f90dce01fc08a80ab1d2e274c43c89cd1aea23c409891fd17e20c6411b89e10c9d006607480008007006408c8003007e054c006802f23e6330c006802f000258248f9806915b60f74129880f0dce26ac4d488ef17ee0cf40f481f720c5054e006802f23e6203c01f8019075200040018767107e26a45fb8c13082610540be829e8033003401791f302a63f5400c4159863a131200cc1530232000c3dd803f001a00bc8f989fb1636203c4d589a9136631544778bf716c621e480b89f124e6020c475815b0df2006418c8b6701ee278418241538002000c3b380e98752084a01fc00d005e000433380030ece29cc36c807f02720a84002803f022a0cd473180e88273000436c876700fe18da08cc00d005e1132077c767212e29cc1d4883f05920a92001c00d005e47cc000867b0a8a04bc66a902501de046418d83dd0006025428589cd1396274c478890310f233e419f89e10b0a517c1da8bf103a2082405788c51142037a04acc5301290466006802f218d03be56d8ae115c61e1428f8c6f0752) (q (ReplayFast.packedGroup 6 0xfe41029148830f42dc8da8820830b22342418c71207d0366000817b017a043408b81130e8203f407c8c6b184e01f425c8d830cfa0c644a08215073e04dc06c417b82f62bfc08b8b0500022c247fa8ac282f705ec564826100022cb44ff817d901e3154369417b822e2e9c0aa8ff51d25045e08b80991a12045e130811682b7000408690a70d11045e0ad80bd022e030c32a80fd01f20c6400080f9021a06bc0bd833f239e23b42a3891a82f7154c2a4917f19dd05a62ea8ce681b70fec2eb80db239d05861fc82051e39056e08b816915fe2fa45808ac304c2000458489f30c52203c4d589b11352309c03e8a6912ee2fdc5b190b715ae2c0c33f815b0203058476183fb1da60e7c6e2807b020105a60b4911e82db053c769807a82d3045c5d38155114e362c4d589b1135225dc5fb8b63184e4a1485b8c6b11a6058e32a867f02b716d45aa41558002355208bc001022e03f407c810d03e6202c18c815b0dc227d40af8041000e08540aa415b817a050c09ac001021a04c45a54117800207cc314813513e62b0c57f8b0904c2203c4d588ef14d22c0c0af8f23022d04d600081f302b62e9c130857b02be2be457789ef1556080c7c189ab18d6309c4778135216e4a148e08f7f100e00ac278415f90161e84370849e82b700040f98ba70af6202c57c8aef0546008432b8a3b15561b844fa80410632055627281ce82a71054155824e806b0aac01a413980022cb40108b5c825f02f40898fc30211046644489c312b9041e1bc80ee820b222c77041018b76104a077c5070826055400a40e995ba2b5c6788ad481cb1054209894529a90366405866f09fe0226402807788fe036203acd4b05ee1824254404d84de11544a0403f8c1e184404181b711d60032001c30b00290006001803f0002026201fc0030002342200dc31b07ba075467c400f91de10444a040038006214c01f801b0eae003c41b80890721003e8cf80f90632098437c800101fa02f407780c30caa488c33e83dd00ee14e448e87fd22ce003c619869b120a302411c81a5076a38b409f810707ca2384454401b807e000c429812502c6583c01f8125000203f4001804d0186006c11880e90a720a12026c03f042a0494003800101fa04c4001801b0cfa08c403a85391282246c3fe891d11f223b4483897f233e03e413083dd1f5a517c0569197009a04fc3cb88c68113467c3ab8853244619a45f2883701ca397c0448e60807f000c074803f233e098437c87bb0002488c862810104c2330a080cbf716c602a44228c4713e249cc1b48367111208dc35786ad071e0d8a077c7570f4219bc39280e590a63ba46058c3e81532fdc5b189f1014f46944c5403f8006041401f8767015203a400d800101de203c4d589a9014e03944778bf70ca61b9c42286a316ee3ecc8b940e5935626a40728bf716c61fe44f88845188e0da41b391a516ee31e412b81db111212bc080866310cd0416054800301d2006c00080ef04c238e4072880e81df467c00140e990a60e441cf850881cb26ac4d48bf72956211429c90bb16ed02a600d800310a6000405487670db2199c6ec8359101607ccb0c844704ee3332054c0750002467c130880f0f760dfc35589ab13522fdc5b18845108e311c4f880a90ff246944c58657225d02a6054853912820c8415640a992062c0c56b8799064222244a0838f0b320eea03ac853233e0e441cf8075015208b4a7740a99cbe0a0a053c9ab13522fdca5588450a724df48b9408985923bd43949633083101de42983911dd1012637082c0807f467c13040239606195c57f401ba446000a00cc39f0ad500362138a170845000e0008003001a044c00d875d0cd200640618789007e19f442289cd139623c4481802301f20c6c1ee83b505021ca4a36807680470064006811301861e2401f88451396240c4e6894b003600040019607019a1d7407e8049043a14e4011844928da022486b85bb1cc2155c0c981f281131d743348729050219f41ed8231076900fe00680010006006c00c811301861e24334875d007e03e405380890779029e6e186690eba398441a863d052a10dc320894528610226478875d21ae14149898077015207ca03bc02303ee029a01fc32b0806242416d86408033000c00d8001001a044c00c96070dba050c18181852c0e1b740a186690eba00fca3681390e520a0433e83db21bd00fe3ae8023180e4aec0748e6121ad006600080ef007e51b400c403f8cd21d7439484371cc255f41e190d680330064334875d00461a8425b88b513923bd439286c1007e17d421f8418807f1d7401184b701f2050c1c3830303ee141499b83172af9006e00680bd000203f40eb8113021204c4001803f01861e2400d80f901ca0e441cf841302663fc433e80770111039632a87890a7221144e689cf12d2252c4b3891d1be62f2c44c831f0676080c157855681130e4403a8089073e104c28382ab080a0a540aa801501f6408c1e882f12a19006e00680bd007e030c32a81130f12000407e81d70006006c42289cd12d2387439680490a7208c448e401b8656100c03b81051212006c730829525d619043ff86752a82091a03bc7890e5a21d470e403f801a0004001803f0cfa039407c811903e600f41ee831b101619bc22381ed0f5a01da08cc00d007e19f407280f907ba0c6c35580bd0002) (ReplayFast.packedGroup 6 0x318c594404b800200e45969433009618a40d38b25159227fc04b93f51c722c9c0108139138226e44e2898117ee21e438492731d2a4574279888912ba126c2cb81591235025e6ce800100722cb4564807d15ba309c6778b5d099a16ec47786f901a6012ca1987bb13fe04045c782b71f3a0d1203ac80f18de369c4d5858d20bd012e0008039165a50cc58c8001165a089c6e240398002012c0d3803927b2485c40789ab1352309c4be8bf716c6025c59a8b31011a01f485b8ec516a6396c64392550b7601d4597810705a216d453f40978002069c01c804b101e26ac63588d313522fdc4d88977242e4f6432a867f1d7e551461390b71d8a2d5201cc04b034e525c02581a7101e26ac63588d30002203c4d48bf7136225dc4d58c2718d6195401c8ad3158e016c75f8079071500e600080391646203c4d48bf71d7e161440789a917ee26c44bb86550cfe2d8c4d5937d0ff6211405b89428037341400d40398f76025c40789ab11de0fec6e281c7040600e204bc80f1356309c32a8c6b00b626a45b18bf7136225dc0b1408d8e9617446d3405987aa1d64060404b800218a40d380d30a8a012c1268059012e485c40789ab18d6234c0e581c70caa203c4d58c27216e31ac3a08b530672311441493fd03fa05d40468b9a812f016402581a7012e203c4d58c6b11a61eec12681c7901e26a45fb89b112ee49cc4d591bf0caa31ac613805b136621e40e38947295e2a0c00641c787160fdc4408dc4812f01640d38acb00f7280c0be405b8e9a20a415a868480b300040d38ad301a6000459a805900b6318c59f405b80022be40cf80010f761be459a8655101e26a45fb89b112ee19fc9398b63135623bc635805b17921a1c4f484cb0b6a0004509886f111226140ac807a80b700043dd86f9127631ac59a8655142607f42da88851112071c45889c300b6114c9fe89411ec2025c2618682838f000410281fd18d62cd432a8a1310de22244c289c30ea22504216815880f74bf43a8405980022fe2025c0d3034e016403d81c7101e26ac635804b039634ac55c820317d611244d48b6317ee26c44bb81d50712156a0eacc6b184e42dc4698ec302c5072e7fa8b308097069c40789ab184e42dc63588d3136621e44d48bf7136225dc03e80d30096072c554810107e645741c541cb984e23bc635820306a9012e55a804b19dd071e02c81a701a6279c5658aa7101e26ac4d48c6b237e2fdc4da9273033e071640789a917ee031c403811b87ee379203dc059034e18a4069854500f6008471c880f147626ac4f18a69156d01ee0d391731bed016600081a7166a195455e80d3101e0d244d589b1135226cc63588ef186a25dc5fb8879038e01648038c3a80b3000437c8b35157a52b45f584cb0caa19fc939872d15a618a42a287bb038a2b9c02c89f107120e7c03d841280b321bc4c2875107de0bf450d89fd00b2046c12e41c58002284c0e28fed1499071e0008b350caa51146b041c587ce3f6a0dcc00115f1006e000801b15cd06de3a385cb1b4d069e40789a916c62fdc019880b108e30644a141a5901610f40e7419f873e061a0cdc3cb020d064e0008fa6830f0e2428a412182424c6a0c2ce51188e132426740ef800252ca06fc7eb213e1c8a02fc6e12c3e202c3d08ff305d611ec9ac90f1249a15ba02cc05903fe0bf450a834508520c7c0df889b01bd00f64f8845c807305cc0ba83448067000456989e7159200f412680330f761d045a9880f0b7626ac4d48c2717ee20a40bd88470072436442286090cde1e0420a841301de0a2c155814f01f6018402f807082f72d4c3a0880f1356309c414817513522fdc89389b11be62ee42e5817b104227c40c2417b901e26a45fb912716c61d0415a89ed0ff2471444488cb2cee0d9a019c03d049a00cc0008acf1592279c569880f135626a4a578c6b184e2fdc5b18a0d108e211462386090f0205ec6d384c924de16ec55f8413029e064c9fe80290d0900ce01e824d159200044f38ad30d56203c4d589a9184e2fdc5b18a0d108e2114019880b0c1223342b780ff24fa0da416e81d9047500f60008ac913ce2b4c0698545154e203c4d589b11352309c6f98bf7007a1d045a9818d105205d45068e27108e18b45c4403d80022b2440789a917ee26ac6138c6b13ce2b4c0698545159e00f45068847108a311ca5786090f0205ec6d388290b764364209814f03264ff408b8821090e061c16881068327194c3fa8ed300c105ee3c080d316c62fdc355872d00421cdc3a5866f100e261c3cf82d1234a431423b83cb01dd029e8e280a6807b0004564880f13522fdc4d58c2718d6279c56986ab09ee28340bd89f1101600f462394af088e2b04168898b110e195c9098806831b2d4c3a0880f1356309c414817513522fdc5dc8e5b0b960634403912713e2221a0c6c80f136230d46f989ab18d60ad417f868b0f9609742468920830f0004569880f1356309c506903313ce369c2e9882113522fdc2458acc82f7203c4d48bf718362b1a08bc1750d0a4ff415a88d881a7000408b817b035a05ec07e843104c2034a06cd12722ba0612069c00101b2272c4c888f902f602f4086811702261d0407e80f90262061c4df89691296063418c91c5224e036c0c2882106de175422b853d01a6155a0c3c001021a04c49428187063247148938184831b))))) (q (q (q (ReplayFast.packedGroup 6 0x21e4069926e8023003c00881d50272020c18d880f135626a44818bf703fe02b480b9273108e166409f804d1111004602290d9001e157406590c5067e473c4768c0917ee2404423858f0b1650243fe8adf13d60042059c58702c9003e002800f005a199c36c80b3073e202c0f981cf071208bc20940b39016586402081ce801f003c08680c301660014016839f01be0494003800b0cba490c01fcc2712fa209c38485bb0951003e007803f1d01003e01f8c4d007e021c00280e5007e04542bd8af307e6197474d89cb0632003a08ac62920ce4ffc1f98ae9101e31bc4d889a9136625dc5fb887909da49cc8ae895c81cb001401680b301bf1d540b68669073e104c13985bb071a0e7401382ab08ee0a5481187810c820f6c66f8335036102ce00280b301f219f4086862900fa272c47c831b0a3a153a06dc10d00fa272c48783e9063604c406d8a3d108a45742118c470f3a09f2059c03f01663a02069d2611a0a2e3a051c0a3155102ce01f8045010f05540b14045901e26ac03e82ac807f001401683890aba0e7c040803f082a01140f38945245204842b6408187120e7c072404b81020b0c74340458eee06043f1403f87120e7c74380e4800b00fc0a08005021a170407c8131005a012c355867b0089001601f814101f204c4086804b0d5600b433d800501fa173c022ccef137e271447888790aa90016016803f0096037c00286ef0cf900fe6848115010e040456383f313f6012c016803f156202cc4078b1d1b8a26ac4d480450b9a309c5fb8b7518221baa043cd09032600b40258a73022a043c36c8667101633141b2853101a6254c3c08dc10e5a021c63b40d38b82182c0878cab0db229cc3338cc501a6106c52b8636822b00b40258115000a1bbc15041159a12012c06fc02d14e6199c19a83cb0db2202c6628a6706f20f6400a40d998223a3c40340b394f627247c0404b80960264684804b805a02cc086813101f2030c02589650285012e0a0804b0cfa043c08680d3000e002c8db40d38dce1d547dc807f08c60362025c10d00fa272c02540b3807e02cc563810113f62ac40518c55145902ce016880f021e26a45fb80b313522fdc15985811d3502ce60785da80af0f2c038403fa18e03bc016810f007e0a84059805713f605f202bc46308c2036402b872d0eee2814069405788c6118481186e7022a41cc18680710296015c0bb40d9a0461b9c334875501be0cd408a87a302963fa460a40d3829e0f2c12540738dce1ddc19a811500e502ce373806302ed02c61e583d500e1018e0a88a5303bd00fe03e8d9c805b00e407c80bd021a06bc01681130e822d7c0b089bf138226e44e2896911e235d46f98bf710f203640ce80b126de05ac1b7402d807204340d7803f0c5203e405e813101a615143dd80630cfa02cc355813506322a2400b8a2d13ca25a46ba81fd0162080c0038125042a1a0c5348a49121e10bc01642038262043400b80cb0cde1e84288934883831f5c32441858cea1062059c0390186043405e80f9035e1eec01f80d3021a04c409a8319098e2a2400b8ba513ca08dc0598205030a14fc4e1885f11d20c148ed890f184e20a4761874b100d06161c480d080c70c6c03e890f1396211c8ed884513ca45745b482d70406081423e4049a38a061201fc039017a00fc08681af01f2044c086874116be26fc4dc8bf7224e05044e28879204e27046f98969261a34ac09881091a521e3c44488cb08b62a2201fc10f007204340d7814101f200fc02489cb00c5012605e810d184e01f410d867d00920492031c0390282043c01f80f9017a0434025867d0092001c092821516ba07044e28879021212ec1d840499016043409880490e5a4a040a186e11d5a08ac54440498f4219bc508872301be427c024404b9d7e0434098831b00fa211442388f9121e13e487e8a6d0162231a01fc039021a06bc07c80bd01a61514061804b075600fc00381250016018c5ae8f1d03822ebc5d689b903fa2fdc93984bf1d2900fe08681af01f204c42a2803f139a272c4e988f11aea309c43c90b720663b14436889f033a3bec28c403f8f76043468b8ebf007e4a045ae8f1d138a081443c9273110e239c18291da807f1eec08681310e9a1d2c42386090c1605b420985bb19de271443c9273026a00fa025c0f9021a19f402587930a9d00060008488845b0004219422780024952031c00100c500c60008030844300043bf421b80020962109c00127ad082e000820a842300042fe420980024ee20ffc00120dd07ee00090ae83eb0004b2441f18002545a0f7c00127b107b600092b0836300040d841e9800251120d6c00103590796000941e834700040d141db80024f820ecc00128c5075e0008f3683ab0004509415d800205720e5c0011675043e000810e821b000408641a780022b4a0b2c0011549058e0008b0882b3000459f413980022cd2080c00116450356000840e819f00043be40c180022cb205bc0011579020e0008ae68097000432a80f9021a04c433e831b00fa0fa44b989cb0cfe49cc75f88890106223444e88e3009602dc41481f11e3a26fc4dc83e5123a24041dc81650f9902de1f4831b2042025a025c001021a03e433e83e90262012c04b882903e23c744df80cf040a25a41b740978e9a144a025c3e90636174c06a91ce807300e40d38b250096) (ReplayFast.packedGroup 6 0x145788587153a33f412d8ab4805b013400680a3005a0244407402d800a19ec64f880f005a26c44f18c351921028e0518b771bd5028e00289eb009a003464f80a315522b544d48b6702de2eec5fb87f90ff60c8c19283630f3a27c45404091935626a44d994af184e2fdc43c926f186e405c68289f124e649842668882809b01340488a0315be28945984091809a0206006867b18c62b8c505802c809b01340408c4c809b0244026800d0cd21d54629809b873e18a44228847188e1e043ce84dd0e4a1c8c4ae828b06fa063c00a8299051e009c04d80708123003433d880f13522fdc6828ae1140e00b2040c005009a0e249258080809b0134087800d0cf6203c4d48bf7108a1e042ed8b7718f200b2026cadf03f22c6a022c4630cd21d7c00295d50d4e0874066402d98c6203c6cd89ab135226cca578c2717ee21e49378d0524c213345c7400d809a02440068b2515ba27fc022400d81220134016800d14060342006c091005a203c4d589b1135231ac613897717ee2d8c46983eb01960034069402d95be27ac016880f2a9605bc4d589b1135252bc4bb8bf723860e2a048c04d0272020c060809102c619543148321101e26ac4d489410a72034e1908bf716c6211c8d28c47238a2572022caff18c6203c6cd89ab135226cca5785d50089034658083e3101e366c4d589a9136652bc2ea8c2717ee21e41f58847108a457468f842080f307bc2bb81f0809b01e402681390106553405b404d80f2203c4d58c6b11a626a45b18bf71206309c026884701a6034406593d307c6163c73a40d3908e18240c340d1935631ac46989a917ee2b7c5548add237e49cc4da81c480f3013403c81390182195404181d50c52203c4d589b1135225dc5fb8b6324e619fc19088471ca247144a08237023102360028219041e4b042934079901e26ac63588d313522d8c5fb8c27011a01e451080cb164a0c841f18d150151032e4f89017108a0c84728825704de14b2046c24d005901e60cf804d8122013403c880f135631ac46989a916c62fdc4d88977011a2c9446a8ab2811b309c1f580cb1636211c04691071d7e0c848d2860f172d032e61383eb001a23545584079901e26ac63588d313522fdc56f8aa915b62b744da8ebf1a2e01e45aa40918106040440789ab13522fdc5b188451d7e161412b404d849a00b41f1880f1b3626ac4d489b3295e31ac6138bf710f2234c9378421084649842668821130500ce1ea8379057500b61138adf13d62b743dd81c6802f0cdc002c261000a00cc08980f90262043402686ab005a0c6400b8a2d0cf623c46ba8555121e24346138bf716ba33bc8dd9127188e47143a38173172d00e62e781408067098401c8005159e00cc5538303101e26a45fb9127136621e44d58c27034e279ca579291188e211c2138947012100ce0268039000a00cc36e8acf101e26a45fb9127136621e44d58c27034e279c4058845295e4a4462388470f023bdc197847b26b2063c048c09100fa257201cc04d1016032c130800502b200e440789a916c62fdc8fe88451a5e08ac3c081cb060e4e140ee81d88197098401c867b009a1aac40789ab136623bc43c8c930aa90316893807c809b001402680ca80f7536c20a404d81a2098402680c500f6098463140d184c201340628005141605f2065c10d026203e40d7811301861e245d2801719be032c2a685bb0aba03f2026c005009903160028acb18c62b3a059c39f004e0aec1a040ad9442203a048cc87111a4424410407d977206dc5cb4073852a009a031c01d05da0052026c1390097318c0ac400f95ba3e3c56d400584c20012006cc27220e3afc1c54005805a0034002800f009607cc31080910db2202c33381c30216125c2b6939300aa01440f18129254237e40c481c10c95012e01686d906b2202c33387a7002a4cec48582e314ce0b8401686d90cce012c3b484651f55012e01680118db207343f7400f8db2202c333961f001e18842b781a1249a18fc36c8667202601343f1400faafa1b64405835912161e9cb0f8667282203149a4855d0ade18ec65f400d801e0014016800d01f2004433480c30262043402580fd0a722e92025c131021a259406881430bde17cc19a401181860434092800716ba4f3c4dc400d80220034740401180220014016804b1596203c4d48bf71a0a211456687810cd21d54111851100c5012e03e8005005a012c039801a801b003403ec1b1101e26ac4778c5507e61a3c5164063a6924d4c1e78fe8801b00140068af127de00b40258c4c801b003c002802d00c606e440789ab135226cc4778bf710f249cc4f880c71172239c059824d0c521eec088804b02c6003418c8f71037d018e03181f300c601ce039858713de05f2039c3f313be3f340684063805a012c03185390af627bc5d240639d7601f2025c6e70096018c2f785f308c201ca03ec9f30da5006e0b285870371004600780050c5200b4008810d026203e4061867d063601f41f4890f1396035406d884713e2211407e8a6d13ca4dbc21086430016032c0fb816b05ea2da4403875526920b3c2e58281122900460078011034e04e440789ab135223bc4818bf724e6405c00d89f111b9004600885bb21b23712026c5f317790046007802d0cf61eec00889e7034e2b2c55f880f1b3626ac4d489b3295e172c022cc2717ee)) (q (ReplayFast.packedGroup 6 0xc9408e4083800a03c45a381e708c6515a03bc025003e00140008d08804b0014006832b003e00b403b86670db2566c04190131bb2025410b80d9004e51b4012824b05520b4a041c0050eaa1ddc200814f01da0cb48ac4077801a007c1bf880f13522fdc03b80d9108a1e0417386690a2202ca03bc01f021e3424002800d065600b40788b47249613a41e58776805b00141cd821d05f200b2035c1bf032a0644523403d802e171c29c800d075626ac4d48c551292309c49d8bf70079018600b880f13522fdc4d5893b184e252462a8111001a0eac29c85c7007b060c6c1919d057227c4943899b171e0e6426584c30aae46f40578f7a8047009c012401f8046021c0028023018200f4041880f13522fdc4d58c6b001a03c400f88450aba1e045a393490bde1124a47925103ee1444104868680470014077837f101e26cc43c89a917ee26c44bb89ab184e007c314800d004601ac6e28da70d1a0f6c39682b900ee19bc3d080611b6634f440584a480ef44bc63588d3189a27c403b406b8222171c2e685cb13e62bfc50689f110da201c42388bd108a06fc1894023800a0dfc40789ab184e0034011806b1b89008e1bf880f1356309c6358629001a16ec01280211052008c89782a30aa23c82077c00506fe203c4d58c27003e003407880a3000a0cac2dd92c10d1a0ffc97494c9052a50d40d486410126111413340d9800a0e249254073aa9608cc0e2406b8d1a0f6c0b6806b004b0014195816d004901ae03992ea803f342400f803d00d502e600285bb249501ae00280f1001a15745a384df045a523c233806b1919007e6848005007a043c0788005001a0cac2ae855f07960f549288467291e01c4402801f2996532440580b920e501de1fb838a807b0014006832b007a045c077803d80ee0404002800d0656027c12687bb06fe203c4d589a918d6309c5fb912f141a04640af80210d1a0a8c90385cd007a036208cd12f101e26ac6358c4d11a6071a03bc005001a0cac03b80ef022f027c043407782020014006832b013e01dc08c4023a7f62bfc011811682431b840d24119800a003403180210656027c71c839f06fe3134151880f0f2600fc4d54063800a0cac517816d004e009601280630516318208ac39f0829040668480f9800a0034195806681b727cc5568aff01b60632075c0eb1415039e25a800481b70e0c5564035873e00d41c682ba806b11b401a80da81bf0e1410940cf800a202c37082e308f6483c07180cf03b6508a067c6e101be1fcc3f5830d01ce033a06fc3d70a610346405810b00823fac3d38f08801b0dfc0064085872e2a6a041c395016d019e0338004810309cc20a817f1e71003e36c80cb14e601c41e580f8801b003c041880f1352003440591ec801f0214080880f1356003c06885c70102252429c818301bd003e006800f010a03a46844101801e0034069c6d9000a199c1a38500812b043c779408581a6040404a880f1b4e26ac2dd8c270109029e00282df1bc633f40fa84e108c2013c038920f047a0b341a14095822a040406980a70e6202042dd85c10062025208ac6f9014e040440789ab184e369c2dd80d3010b00c404240f58c0a001203ec9f100f9029e0028101001e003440789a916c62fdc62a80d301ea044405388451836449c3df80f682030014069800f001a1b640658a7300e203cc07a93490001034e43880d30202003c0068ffd0b7603e6002924b01e9034e002800f01a603e48bb40d3800a003400780d300be118420f4101800a003400786d9019629cc03880f981e61092074c00510160d1c00c40e59d261cc415140df94420ab206bc0f50009017e00292bb195a015c2b0400f801e017c6ce802118d6309c4148e5907c62b7432b80e880ef1b8468481a503e5017e00780211b4e00142dd800d0366492c2ae809300ee0412007c05f01ae203c4d58c27001e4a7c2dd85c7006203464f980d080630014925855d0062156a02fc0d7101e26ac613805f055a49bc4d9887913522fdc3dd86f9001a1aac61b89f1104a2114423842109f20b5c017405f800a00343d080d700be0394ad18ed301bd03963dd86f9101e26a45fb8c1b01c9017e002880b0f4219bc370805f198a3ab423d82e3021e5894907808b04ca097c1ae40eb97ea4fea053c00d0d56029c57140e7800a1d6c769880b0f4219bc3708a67198a11ec17181d7002a039c0a240e5901e26a45fb8b63001a1aac0538ada81bf0014405866f03661c94228812b060d035e00680d7101e26ac613929f01be08842dd8005101619bc0d9880508a20aac0d540df901e26a45fb800d000a202c33781b308a203ac42240db800a19bcab940bf800a1374907872305161c9406d807103da0a4c05f835e81b713740a4950d0299035e06a800c814f0c8405340d5800a202c3d0866f1e2a114418382e305561b840958bb481a3034456b40d38cde01bc1ea82e881a3288458240cb800a199cacd40ad827617241f080d6815320844ec40a3a4960012048c80f185250f2040cd9b15c5003e94f800f0b822c7c71e8b1880a7014c58f404d864239441b481030f8900b69cf8004801b00b409c804b000a00b400681a3193e07a46f5402d805a01340408a0315be02b45984081810200b63dd804d001a00b456f83e30642024458085c7233a110ca2a89b9120202a43838f1a8123) (ReplayFast.packedGroup 6 0x371439683db03663aac0d490b50275015e077805902da04a41368165020e0a5402b4053802205da025c1a300e20a540b84015802a007e00881f2802b004400a801f01be56fa00fc0150022037c00f8b2918c62c9200fc01f0022005406f8da70b76203c4d58c27105205d463588d30a8a093402985cb0095014e613882907b616ec006824d01de041c029826d0536194c8ca872b013a0efc0a94015803e004400a8e3900b601ac032806280d738e40088b2727ea021403a40639b4e203c2dd81ba80b738e400f8545049a00446c58065135626a46d38c6b17ee234c0298b251a0a2c9a029cc27105205d4635868500b64ff4014886d2116074c4a04015803e0934008800d002a362c03289ab1352369c6358c2717ee172c2e6882900a62c9480b89f124e651a2029cda70b9a172c2dd804b9b6a005a00fc01f0e822c943dd801101be318a00fc01f16622ca45058011049a4e0c0e3401f803e009e0088064803f203c4d58c6b11a626a45fb8021001a052c00f872d004e306c4228b1b0f024b0411183cf0341009e0068021101e052c12689b310f226a45fb80210df2071c60d94af24c22c645c7816f1e89007e010824d0022007c5988b2901be282c0e3401f801a00440778063029601640b6812900e20f4c07983cb2ba50056077814b00b205b4094807104da066a000c0830001004600a801f001a03bc008957d0271004600a837f0022012a00fc01506fe00440ac880f136226a44d98c551be62fdc43c801f016e009c0fd8e2709de0054008815906060dfc0888053224e306c07b4053a24e211c21389470c662572013c015003e02dc008837f101e26cc43c80c102b21d0c3a280150022056418181d5001a0eac73291ad0255007e006801501de019c043401d81de019a00ac00d003e014c00a80e9003a020c008837f1b4e203c2e389ab13522c146138bf710520fd40134015801a004400f8053003a020c1bf8da7101e16ec4d589a9184e2fdc41483db002a171c1c08b04802b03bc1cf8015022a104c0ae864b09ae053c0c38071024e02bc08b401d803a014c006806181de55f2013c9f302d500760068011003e014c0418e9306fe203c4d48bf7003a15ec1c0401d801a004400f80530e5a00540888083003a0dfc0138dc5101e26c461a807b0a7226ac4a48183136621e449d82b90c5201843a383f710da22f403582fb101e26a45fb807c815327c4062406180a619ec030407b857227cc5828aad16020fdc3a380a91ab1009e1bf80110b8e20945828aad1b160c0c4d98879084100760068011003e014c396808301de00b403b8187034a0524353845f28da038c52f80e4802b03bc1cf815d002a0e340138129030e02bc25081450352048c0c682910ada1a9c21d80e2802b0e7c0778115082600743258647029e134427e8129030e01c400a8127015e0a340b082ce80a700440a8807b020a05ec02985c701b62c120bdc10500a601ec0a880111d2609342e389f315fe0dfc0bd410582a204120b5c9f107ee0312082c0111d261d04897407b801a004400f810500a6004400f815d073e16ec03d410581de1cb40f280b3052a03b4082864082a3007c008800d01de03c404f855d0abe4d242dd85ef02aa051485a805302e2079207cc02d0329014e1bf8da6803f342400f800100a50376078880b0aba06741b5405381e2003402980a301630f541e58145015e01c2029c01101f2014c05d80dc808f0544058804681bb03c42ae855f054e0f54233407981de2012004c00901b9014e6848053002200340c980f1000215742af837f019a0f2c2dd81a71b4e1cb40b54053803e004403c401f8022003407780f100ce15742af801f06fe137c39681e500a6203c0948145135242d45fb86411836041633b8372800b04140024017802e11020dcc503000906ce2428004836306cc00241af86860012000c0010009027604e80048127024c0024043808600120d5cc9f0009069e2b18004834b0be400241a389b600120d0cd4f000906761e08004832b4b94002419399fa00120c8d2bb0009063663e8004831735740024189848600120c3c8f5000900ee01d8004813f027c002418185ca00120bfcc0d000905f621c800482f3359c002408b811600120abc1570009038e071800482e7483c002416fab4600120b5d5d500090596975800482c70b7c0024029802e00a20b0d4c900090556974800482a30c44002414dac8e00120a5ca2f0009052693f8004828b523c002413b8316001209acb47000904ae00b83fc825348e4002411da4760012079c0f3000903c607880048233005c103411786be0012080c35b000903be195800481bb005c06e40ed87fe0012068c401000902e61ab8004815f087c0024077843a0012028c20f000900b61cd8004803f0014078855d06fe16ec6d340118022003400f80770106021a012c005021e0cac334816d2346171432083790e3e09ca008c005001a0cac00f802d00a2009436c80af0172576c00286d90cce0cac0168cc510160a9c24b80d10aca038c3d482e102f21ddc00840b9800a199c36c959b01e24d22057c005003e009433386d92b360034195802d012a1cb43b488f506e2342405c8da6804b0014012800d0656007c016867b0f7601dc041837f101e26a45b18bf7136225dc03089f3155a2ba458089f124e608d49848b810ff2))) (q (q (ReplayFast.packedGroup 6 0x19a43aa81ab02860dec11881c9046a02ac6884013800a004400d80c3017a195400980e1005601440a1954b04660e4c01480fd0a72171c0b4803d046a01344108807111a031c08194b6807b405c3cd89cd1396259c49d84f50d6100a600280bd018601440a18029002600f4077816f014a1e040058f3b0096062404586750a2101460028011003600ac0148013007a030c05e865503e601440928007001634146578dcb00a727344e585cd0b2224746138e41064a283432740518296012a026cbed0021012e960816f0ab63b4c03884d314be012a015c005005600a60bb8013800a006c008803d018602f432a804d0026050caa58233005203f40b480510a72171c1bd8235014a1e04005879b03c2014c30a888d08ea2082029c011108e27344e58d7508f20db43ff80ff048d0146002804d005700f406180bd0caa00fa014c005028603bc05e80c301b203c405193490bde03b40aa8145014a42d43c0800b193619043938d3d0309004e002804d007a03bc06180bd0caa093404f803f002618543098005002203f405e8655021207842638889111a230c014957b1b0500a600d80110e9a025c94383f7137e110c4b4832302322f2a009c011000a03f42e38539049a19544238cb1139a272c3a6874b12d22474613801306464a1c014802b0d0d00fe002801101860e7c0108125000e002c682803f13950136002803d01de013404c80f1014604d403384df025208b435e8144809b001401e80bd009a026400281430186015c00580a4809b001401e80ef00ce026201ec005002201340a1805101c20e4c05e80c3046600f4314867d07c6072404788f91aea309c4818911139a30dc73a8d630b262dfa028c005009a00f4314867d017a044400880050186050c11983e306f6072405288f91aea1e6c4818911196a39d2026c00500220144032867d018602f4126804d01c2016401e862907c60e7c02984c700be16ec1058bcf0f3606d44ae405f800a00441cf867d008a0f8c061811508262514099822f26fe39d42b9872d12061ffc4e5809a80b3004400d800501fa19f41f186550886171c29c919d06520c9c105951f137e27143cd879d0c2a252c43c80ad1112223411488c3012e113c0ad85570232047c3214051800a004402680fd007a18a433e804507c6030c05e86550462110c1cf84c700a601442dd820b186e1e6c4dc895d1202066473a4051800a00441cf867d05da04542098945055604cc00c856d1fd64dfc3ff810b00a21cb43d180be80a70014008867d07c6211ca8f89cb0b76240c199404d800a006c00880590cfa011401e805301c20f8c06180bd0caa08c40328109098e01345e886150c26223404b85cd17c50136002801b018602f433e8655108e089470989cd0a8214fc6ba804c80b3067c01e405381e2027c051934902e6157c4ed818a807b001400d80110cfa01141f180c3017a19540a08099007a050caa5823300a60384885942d037a0e4c488890f179e25a461393fd1465014e002867d000a00440a180a3039216ec7f14045800a0044003800b23ad00f60028141017a00f400280110036038433e823100ca3cf496b90db12222434266874d0ba635d45fb882106ee121a01ec005002219f40a08361000a004433e80a3026a16ec02190910416547c40187810c120202013cd6d1085006e002813080230014086400d8252034402240058036009c002801101ae00f400695be806719a407780b301da0a548ca929a801b00f440789b310f226a45fb8033108e1854309800d00a63a4a006c033007a203c4d48bf7108e184c30a860b136621e4002800d00a706dc08d912718c64a4453f400d8cd2003458f884500d61e0494d4033807a203c4d48bf700661514749854518be3132019c033160a318c5804033800a19a4008800d01de00cc14d8053025206bc75580f322ed014e334875f09d500ce00681070b76369c3968005002200cc058923f00bd00f6029880f000a00f440789a917ee15fc0088a9d1a0a2a7a01ec7bb0cf60034012857f007900963aa8669234605b40108025020e0de413984d50251014e02c880f13522fdc0028011001a52ac02d816700c6014c035c16f26a5018e03780af0239016e03b86e7037231ec3bb80f30289013e0b7804f02fd01660088005035600340b381eb029a07cc3aa817f02ee03cc027c0e7015e4d4a011c0ed052a27541e481648043008c07680ef02da1d3c0114005800a006e008801a800b004400281f2802b19bc0778051047e04b2002c0050022362c4d58c6b01d626a45fb805b00b200840328da70b8217342dd809107ea02a40188b1e800b00440f98059004200440278f47101e26ac613882907b6005400680ef02ce0014080404f802a004400680ef00a6013c370880b2c3e05bc049808d047e19cc23d8cd7041a09e487892c10fb21f6c323405b802a0034023c80b01de01e400281b10ce203ec0234059801a005400fc0ef11f5005600f805b00b238e4010801500223d1c0318b2727ea01d202dc01f00b238e4010801500223d1c0cf801100c60a5a02cc0590022084c2c3821080b3007c006801501de016c0b78ed303d601642dd855d0ab6012c33b8331053a468c05c81a880b7003402b801500223d1c40789ab18d6234c02c85c10b962c6c58c80731561016600a801102ce3d1c00680ef1b4e) (ReplayFast.packedGroup 5 0x4400280010186002c0928109014205043c18491195e16ec018400b802200040028003000e030c005800d0286065c1bd8303046a04240668179030201b40798145269207dc0a082552bba349a006c00300020044002800b000e064c0068077018605743c488451396309c018806b0b7617bc0c88301105a051433e400d800a04240a080050006030c3c483a0801700140088001000e1cb40058197001e020c00680cd02ce05e403f803a801f000c000800502860c0c1bd80c30f122eec4c7827080171cb4003866900ee064c353800b00220004002801b0006001c231872d0a2e05cc08487470e92030c3c48845139a272c4b3890300620e242ac81af028a0f6c33e84731ce9002e003819302ed001e00080050359000e00080050225000600080d30022001400181f301fa003c2e380bd03c2001c6588827195e184c30a89bf12d235d40058f210249002e0028003001600040f080bd0d561eec37c815f005e0dec76087f90d05001e0028011000600040f9800b001e02f400387370cde1e840af837b002618243098615026e0014008800301fa003c2e380010d561eec33e8231041630dc01789bf1aea3b02009c005002203f442384791395003e00181f3000a004400d800b017a000c07e8001101604840f0837b028600640e7846f090211fc08580411fd6111c362800f024a001c10a8f2102d225b44b78b8318d621e44e0905b24da4a1c34687fb10ca16ec01b81150926224a007c0010f4e0084a868299082e128a005c0050132000e00180010db2032c03580050022050400180010db2032c333800b1836272c387872d02c60252005c001001e000e0008003101606c404986710111000e0088005000602f4000880b026a03740ce8449137e049400392fe8007001400180010cfa08c41bd80111016028caa4905a800700043708003013e587c0b94003803a00140088141000219f41f180031396309c2478bef01a9000e0878001181e033a000c0050022009400080fd0b8e000c003800b195d000e002801b004e00040148013018619a43aa81ab2346050c124837b029a08d408480030e461e043d18d11108a063c3fc8325139a259c2564003928a51b40f990f10ada042c0018fea804f001404c80018022001400980250002001c0058dc1028200a402d80ef00d603b4057813a8003001406180290026016c0a18755004a00040f58167029a013c0a0802b0c160d4c3c087f9004d00ae08785da804b00440028013018600a40128125000e002c32e802b01fa32bc01f8038805700140098029004a002c09280c300b655d40a14029800a19f40228011000a19f41f180130186)) (q (ReplayFast.packedGroup 4 0x23ea004c0070012002c07780f901ad002e0088005000e002403b86dd001619bc33e800d23ae1e0402a826a801b001c07a8009800e007c002867d001202f400582310022000c00d91d726fe454409e813f00d22f42004c005002202f4005824d0212002400680fd03c2004c657800f1089004e00380050aea050400a866f0f020e7c059802302a50036003804700130024006400f8baa175c4e689cb12d2309c00b8828801b001c002810901fa15d401a8140801300440018009000a08c433e80bd0016093471e91d722a24dfc4df89b90f22182409989691aea2fdc209827300920aac03281730085002e0018011000e0014396874102c602f2004c6ab000f004c006800f00020014001801b0022001c39684910cd201dc35384490e8e1d2439880c30212002c07e8789108a27344e5894b12ce309c49d8e99250e201c432892f124e227400c85c70afa00242ab401980020014008800b000e1cb4248866900ee1a9ca3687232b32143c0f9800b28da001c03b802d082a000c00280c30f1216ec26f811d0415004e00080030022001406181250f061974248800b01fa32bc6e585bb0b9e171c24981150281003e00280030186050c11a837b0f12051c953400d800600440028007001603f40618789195e475c2e785c70cfa00cc0a0400b8006) (q (ReplayFast.packedGroup 3 0x4008801b001a002c0018c59017a0854007867d01de211465793f113961304613897d141a50f45db83db07ee0a0443d81a911c60b4414481d11a8d003e00480110036002c0018005001a000410a80bd18b234bc4e583ad195e4fc4613897d086a1304a1e83eb176e0fb402e8807050e24d44ab8927093a1764279812e801b00240028124801700240088001000a1242004c007003e000c008801b000a19f40058009028608c41bd83e306062ea410090df1222243c48682811aea309c4818bf7261234b41b38e75188e471407f822b026602d42348157045203f4215817301160322005c001001202ec003800902fa) (ReplayFast.packedGroup 2 0x900020014005801118b2003c0018fd701f9000e004800700020014005800318b200340538d6b028500360008009000a002c0018011003600340078c59017a08544228caf00a64fc2007c001001200440058005000e003c62c91d700c219f2007c0050012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h32 h44 h52 h58 h59 h61 h63 h64 h91 h96 h100 h105 h107 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2938 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3926,Z858,Z858⟩,Z1513,Z2378⟩,⟨⟨(R u7 Z297 7),Z3372,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4007,Z1004,Z1004⟩,(R u107 Z1789 107),Z2560⟩,⟨⟨(R u27 Z477 27),Z3589,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u32 Z1178 32),Z4117,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1993 71),Z2707⟩,⟨⟨(R u70 Z670 70),Z3806,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1383 27),(R u44 Z2240 44),Z2806⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3104 u108 108) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3945,Z892,Z892⟩,(R (R u32 (R Z1609 u31 31) 32) u64 64),(R u107 Z2415 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3418,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4028,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1876 u5 5),(R Z2588 u122 122)⟩,⟨⟨Z554,Z3633,Z554,Z554⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4144,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z2028,Z2745⟩,⟨⟨(R u71 Z717 71),Z3839,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R Z2300 u61 61),Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3967,Z931,Z931⟩,(R u65 Z1679 65),Z2469⟩,⟨⟨(R u65 Z402 65),Z3488,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),(R Z4051 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨(R Z601 u5 5),Z3697,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4165,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u57 Z2083 57),Z2764⟩,⟨⟨Z769,Z3877,Z769,Z769⟩,Z1457,Z2332,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3318,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3987,Z979,Z979⟩,Z1727,(R u57 Z2503 57)⟩,⟨⟨Z448,Z3522,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4085,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1950 70),Z2680⟩,⟨⟨Z633,Z3762,Z633,Z633⟩,(R Z1321 u122 122),(R (R Z2168 u105 105) u122 122),Z2786⟩,⟨⟨Z814,Z3904,Z814,Z814⟩,(R u32 Z1484 32),Z2358,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u107 Z3028 107) 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3930,Z868,Z868⟩,Z1525,Z2382⟩,⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4011,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u44 Z1808 44),(R Z2566 u58 58)⟩,⟨⟨(R u107 Z504 107),Z3602,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1193,Z4121,Z1193,Z1193⟩,(R u71 Z2000 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3823,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1387 32),Z2276,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3951,Z897,Z897⟩,(R (R u32 Z1613 32) u64 64),Z2435⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4034,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨(R Z575 u108 108),Z3654,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1235 57),Z4149,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2039,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3858,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1426 u91 91) u96 96),Z2306,Z2839⟩⟩,⟨⟨⟨Z162,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z162,Z162⟩,⟨(R Z949 u91 91),Z3971,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1693,(R Z2483 u108 108)⟩,⟨⟨(R Z417 u105 105),Z3500,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1923 6),Z2636⟩,⟨⟨Z610,Z3708,Z610,Z610⟩,Z1298,(R u44 Z2121 44),Z2768⟩,⟨⟨(R Z789 u96 96),Z3881,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1465,Z2336,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3323,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,Z3993,Z987,Z987⟩,(R Z1743 u100 100),(R u121 Z2519 121)⟩,⟨⟨Z454,Z3547,Z454,Z454⟩,⟨(R u71 Z1150 71),(R Z4102 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1962 7),Z2688⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1345 27) u31 31) u59 59),(R u107 Z2216 107),Z2791⟩,⟨⟨(R u65 Z828 65),Z3908,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,Z2362,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3083,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3934,Z875,Z875⟩,(R Z1530 u96 96),(R u63 Z2392 63)⟩,⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4018,Z1035,Z1035⟩,(R Z1822 u52 52),Z2571⟩,⟨⟨Z527,Z3616,Z527,Z527⟩,⟨(R Z1213 u96 96),Z4135,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z2005,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3827,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,Z2281,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3198,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z3957,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1653 1),(R u44 Z2442 44)⟩,⟨⟨(R u1 Z376 1),Z3446,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4040,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1890,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z579 u108 108),Z3665,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1260 121),Z4154,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z2059 u100 100),Z2755⟩,⟨⟨(R u71 Z732 71),Z3862,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1436,(R Z2324 u105 105),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3302,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z953,Z3975,Z953,Z953⟩,Z1704,(R Z2487 u108 108)⟩,⟨⟨Z428,Z3509,Z428,Z428⟩,⟨Z1110,Z4060,Z1110,Z1110⟩,(R u70 Z1935 70),Z2643⟩,⟨⟨Z618,Z3737,Z618,Z618⟩,Z1306,(R u44 Z2128 44),Z2777⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),Z2343,Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3331,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z3999,Z993,Z993⟩,Z1747,(R u121 Z2528 121)⟩,⟨⟨Z463,Z3566,Z463,Z463⟩,⟨(R u71 Z1156 71),(R Z4107 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1971 7),(R Z2696 u100 100)⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2796⟩,⟨⟨(R u65 Z835 65),(R Z3916 u100 100),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1493 32),Z2367,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3099 u108 108) u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3941,Z882,Z882⟩,(R (R (R Z1583 u91 91) u96 96) u127 127),(R u107 Z2409 107)⟩,⟨⟨Z315,Z3412,Z315,Z315⟩,⟨Z1043,Z4024,Z1043,Z1043⟩,Z1866,Z2579⟩,⟨⟨(R u44 Z537 44),Z3623,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4140,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z2019,Z2733⟩,⟨⟨(R u7 Z701 7),Z3832,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,Z2289,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z3963,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1661,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z385 1),Z3469,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z4044,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z587,Z3675,Z587,Z587⟩,⟨Z1274,Z4159,Z1274,Z1274⟩,(R u57 Z2070 57),Z2759⟩,⟨⟨(R u32 Z751 32),Z3873,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1453 u61 61),(R (R Z2328 u105 105) u125 125),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3313 u96 96) u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u52 52),Z3981,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1715,(R u57 Z2496 57)⟩,⟨⟨Z437,Z3515,Z437,Z437⟩,⟨(R u7 Z1122 7),Z4081,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨(R Z627 u69 69),Z3752,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),Z2161,Z2782⟩,⟨⟨(R u1 Z806 1),Z3900,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),Z2351,Z2894⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3339,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,Z4003,Z1000,Z1000⟩,(R Z1768 u43 43),Z2537⟩,⟨⟨Z471,Z3574,Z471,Z471⟩,⟨Z1170,(R Z4111 u100 100),Z1170,Z1170⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨(R u70 Z661 70),Z3792,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1379 27),(R u44 Z2236 44),Z2802⟩,⟨⟨Z847,Z3922,Z847,Z847⟩,Z1499,Z2372,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2943 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3927,Z860,Z860⟩,Z1514,Z2379⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3373,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z4008,Z1013,Z1013⟩,(R Z1795 u100 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u27 Z480 27),Z3591,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u32 Z1181 32),Z4118,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z1994 71),Z2710⟩,⟨⟨(R u70 Z673 70),Z3816,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1384 27),(R u44 Z2241 44),Z2807⟩⟩,⟨⟨⟨Z35,Z3158,Z35,Z35⟩,⟨Z894,Z3946,Z894,Z894⟩,(R (R u32 (R Z1610 u31 31) 32) u64 64),(R u107 Z2419 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3422,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4029,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1879,(R Z2589 u122 122)⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4145,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z2033,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3840,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1422 u91 91) u96 96),(R Z2301 u61 61),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3968,Z937,Z937⟩,(R u65 Z1682 65),Z2471⟩,⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4052,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1915 6),Z2629⟩,⟨⟨(R Z602 u5 5),Z3701,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),(R Z2086 u43 43),Z2765⟩,⟨⟨Z772,Z3878,Z772,Z772⟩,Z1459,Z2333,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3319,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3988,Z981,Z981⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨Z450,Z3524,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4086,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1951 70),Z2682⟩,⟨⟨(R u6 Z635 6),Z3763,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1336 27),(R (R Z2169 u108 108) u122 122),Z2787⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1485 32),Z2359,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u107 Z3039 107) 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z870,Z3931,Z870,Z870⟩,Z1526,(R u63 Z2385 63)⟩,⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4012,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u44 Z1810 44),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u107 Z507 107),Z3613,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1196,Z4132,Z1196,Z1196⟩,(R u71 Z2002 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3824,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1388 32),Z2277,Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3952,Z898,Z898⟩,Z1640,(R u44 Z2436 44)⟩,⟨⟨Z368,Z3441,Z368,Z368⟩,⟨(R u6 Z1065 6),(R Z4036 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1884,Z2594⟩,⟨⟨(R Z576 u108 108),Z3656,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1249 121),Z4150,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2040,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3859,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2311,Z2844⟩⟩,⟨⟨⟨Z163,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z163,Z163⟩,⟨(R Z950 u91 91),Z3972,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1696,(R Z2484 u108 108)⟩,⟨⟨Z421,Z3501,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4057,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨Z612,Z3710,Z612,Z612⟩,Z1300,Z2122,Z2770⟩,⟨⟨(R Z790 u96 96),Z3882,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1466,Z2337,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3325,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,Z3994,Z988,Z988⟩,Z1744,(R u121 Z2522 121)⟩,⟨⟨Z457,Z3550,Z457,Z457⟩,⟨(R u71 Z1152 71),(R Z4104 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1965 7),Z2691⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1346 27) u59 59),(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2792⟩,⟨⟨(R u65 Z830 65),Z3911,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2363,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3085,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3935,Z876,Z876⟩,(R Z1531 u96 96),(R u63 Z2396 63)⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,(R Z4020 u100 100),Z1037,Z1037⟩,Z1852,Z2573⟩,⟨⟨Z528,Z3617,Z528,Z528⟩,⟨(R Z1214 u96 96),Z4136,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2011,Z2727⟩,⟨⟨(R u7 Z691 7),Z3828,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1392 32),Z2283,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3199,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3958,Z905,Z905⟩,(R u1 Z1655 1),Z2444⟩,⟨⟨(R u1 Z377 1),Z3456,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4041,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1892,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z580,Z3668,Z580,Z580⟩,⟨(R u121 Z1261 121),Z4155,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z2060 u100 100),Z2756⟩,⟨⟨Z739,Z3864,Z739,Z739⟩,Z1445,(R (R Z2325 u105 105) u125 125),Z2855⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3304,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3976,Z954,Z954⟩,Z1705,Z2488⟩,⟨⟨Z431,Z3510,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4061,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1938 70),Z2644⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,Z1307,(R u44 Z2130 44),Z2779⟩,⟨⟨(R u1 Z800 1),Z3886,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1477 u125 125),Z2345,Z2891⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3333,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z4000,Z995,Z995⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨Z466,Z3568,Z466,Z466⟩,⟨Z1158,(R Z4108 u100 100),Z1158,Z1158⟩,(R u7 Z1973 7),(R Z2697 u100 100)⟩,⟨⟨(R u6 Z651 6),Z3786,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 (R u27 Z1376 27) 32),(R u107 (R Z2222 u105 105) 107),Z2797⟩,⟨⟨(R u65 Z837 65),Z3917,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1494 32),Z2368,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3100 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3942,Z884,Z884⟩,(R (R (R Z1585 u91 91) u96 96) u127 127),Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3413,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4025,Z1045,Z1045⟩,Z1869,Z2580⟩,⟨⟨Z538,Z3625,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4141,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2022,Z2736⟩,⟨⟨(R u7 Z704 7),Z3833,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2294,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3964,Z921,Z921⟩,(R u65 Z1670 65),Z2463⟩,⟨⟨(R u1 Z386 1),Z3470,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4045,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1902 u69 69),Z2623⟩,⟨⟨Z590,Z3686,Z590,Z590⟩,⟨Z1277,Z4160,Z1277,Z1277⟩,(R u57 Z2072 57),Z2760⟩,⟨⟨(R u32 Z755 32),Z3874,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R Z1454 u31 31) u61 61),Z2329,Z2859⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3314 u96 96) u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z976 u52 52),Z3982,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1716,(R u57 Z2497 57)⟩,⟨⟨Z440,Z3517,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4082,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1318 u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2783⟩,⟨⟨(R u1 Z808 1),Z3901,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,Z2355,Z2895⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3341,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,Z4004,Z1001,Z1001⟩,(R u107 Z1783 107),Z2541⟩,⟨⟨Z472,Z3575,Z472,Z472⟩,⟨(R u32 Z1172 32),Z4114,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1979,Z2701⟩,⟨⟨(R u70 Z664 70),Z3801,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 (R u27 Z1380 27) 32),(R u44 Z2237 44),Z2803⟩,⟨⟨Z849,Z3923,Z849,Z849⟩,Z1500,Z2374,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z863,Z3928,Z863,Z863⟩,Z1516,Z2380⟩,⟨⟨(R u71 Z301 71),Z3375,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4009,Z1019,Z1019⟩,Z1803,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u27 Z486 27),Z3593,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1186,Z4119,Z1186,Z1186⟩,(R u71 Z1997 71),Z2712⟩,⟨⟨(R u70 Z674 70),Z3817,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1385 27),(R u44 Z2242 44),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3178,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3947,Z895,Z895⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R u107 Z2421 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1880,(R Z2591 u122 122)⟩,⟨⟨Z559,Z3645,Z559,Z559⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4147,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z2034,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3841,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1423 u91 91) u96 96),(R Z2302 u61 61),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),Z3969,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1685 65),Z2477⟩,⟨⟨(R u65 Z408 65),Z3495,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z4054,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z607,Z3703,Z607,Z607⟩,(R Z1295 u58 58),Z2117,Z2766⟩,⟨⟨Z778,Z3879,Z778,Z778⟩,Z1460,Z2334,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3320,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z982,(R Z3991 u100 100),Z982,Z982⟩,(R Z1741 u100 100),(R u57 Z2506 57)⟩,⟨⟨Z451,Z3525,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4087,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1952,Z2684⟩,⟨⟨(R u6 Z638 6),Z3775,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1343 27) u31 31),(R u107 Z2214 107),Z2788⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2360,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3932,Z872,Z872⟩,(R Z1528 u96 96),Z2386⟩,⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4015,Z1032,Z1032⟩,Z1812,Z2568⟩,⟨⟨(R u107 Z513 107),Z3614,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1202,Z4133,Z1202,Z1202⟩,(R u71 Z2003 71),(R Z2724 u61 61)⟩,⟨⟨Z682,Z3825,Z682,Z682⟩,Z1389,Z2278,Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),(R Z3955 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1647 1),Z2437⟩,⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4037,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1886,Z2607⟩,⟨⟨(R Z577 u108 108),Z3658,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1251 121),Z4151,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2045,Z2753⟩,⟨⟨(R u71 Z729 71),Z3860,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1433,Z2317,Z2845⟩⟩,⟨⟨⟨Z188,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z188,Z188⟩,⟨Z951,Z3973,Z951,Z951⟩,Z1699,Z2485⟩,⟨⟨Z422,Z3505,Z422,Z422⟩,⟨(R u70 Z1103 70),Z4058,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1925 6),Z2641⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,Z1301,Z2124,Z2771⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,Z1468,Z2339,Z2886⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3327,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z3997,Z990,Z990⟩,(R Z1745 u100 100),(R u121 Z2523 121)⟩,⟨⟨Z459,Z3563,Z459,Z459⟩,⟨(R u71 Z1153 71),(R Z4105 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1967 7),(R Z2694 u100 100)⟩,⟨⟨(R u6 Z647 6),Z3782,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1347 27) u31 31) u59 59),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2793⟩,⟨⟨(R u65 Z832 65),Z3912,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,Z2365,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3087,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3936,Z878,Z878⟩,(R Z1533 u96 96),(R u63 Z2398 63)⟩,⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4021,Z1039,Z1039⟩,Z1860,Z2574⟩,⟨⟨Z532,Z3619,Z532,Z532⟩,⟨(R Z1215 u96 96),Z4137,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z2016,Z2729⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1393 32),Z2285,Z2819⟩⟩,⟨⟨⟨Z88,Z3200,Z88,Z88⟩,⟨(R u27 Z907 27),Z3961,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1658 1),(R u44 Z2448 44)⟩,⟨⟨(R u1 Z379 1),Z3458,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4042,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1895,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z583,Z3670,Z583,Z583⟩,⟨(R Z1263 u91 91),Z4156,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z2062 u100 100),Z2757⟩,⟨⟨(R u32 Z745 32),Z3866,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1450 u31 31) u61 61),(R Z2326 u125 125),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3307,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u52 52),Z3979,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1707,(R u57 Z2490 57)⟩,⟨⟨Z433,Z3512,Z433,Z433⟩,⟨(R u7 Z1116 7),(R Z4078 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1940 70),Z2645⟩,⟨⟨Z622,Z3746,Z622,Z622⟩,Z1309,Z2135,Z2780⟩,⟨⟨(R u1 Z802 1),Z3896,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),Z2346,Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3335,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,Z4001,Z996,Z996⟩,Z1752,(R u121 Z2531 121)⟩,⟨⟨Z468,Z3570,Z468,Z468⟩,⟨Z1163,(R Z4109 u100 100),Z1163,Z1163⟩,(R u7 Z1976 7),(R Z2698 u100 100)⟩,⟨⟨(R u6 Z653 6),Z3787,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1377 27),(R u44 Z2234 44),Z2800⟩,⟨⟨Z840,Z3918,Z840,Z840⟩,(R u32 Z1496 32),Z2369,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3101 u108 108) u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3943,Z886,Z886⟩,(R (R Z1586 u91 91) u127 127),Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3415,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4026,Z1048,Z1048⟩,(R Z1874 u5 5),Z2583⟩,⟨⟨(R u44 Z540 44),Z3629,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1225 57),Z4142,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2023,Z2739⟩,⟨⟨(R Z709 u31 31),Z3835,(R Z709 u31 31),(R Z709 u31 31)⟩,Z1416,(R Z2297 u61 61),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3965,Z925,Z925⟩,(R u65 Z1673 65),Z2464⟩,⟨⟨(R u65 Z396 65),Z3472,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4046,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1905,Z2625⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4162,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u57 Z2074 57),Z2761⟩,⟨⟨(R u32 Z758 32),Z3875,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1455,Z2330,Z2862⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3315 u96 96) u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u52 52),Z3983,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1724,(R u57 Z2499 57)⟩,⟨⟨Z442,Z3519,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1947 70),Z2677⟩,⟨⟨(R Z631 u69 69),Z3757,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1319 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2784⟩,⟨⟨(R u1 Z809 1),Z3902,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1482 32),Z2356,Z2896⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3352,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4005,Z1002,Z1002⟩,Z1784,Z2548⟩,⟨⟨Z473,Z3577,Z473,Z473⟩,⟨(R u32 Z1174 32),Z4115,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨(R u70 Z667 70),Z3803,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u27 Z1381 27) 32),(R u44 Z2238 44),Z2804⟩,⟨⟨Z854,Z3924,Z854,Z854⟩,Z1506,Z2376,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3027 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3929,Z866,Z866⟩,Z1517,Z2381⟩,⟨⟨(R u71 Z302 71),Z3376,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z4010,Z1022,Z1022⟩,(R u44 Z1804 44),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z496 u43 43),Z3596,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1190,Z4120,Z1190,Z1190⟩,(R u71 Z1999 71),Z2713⟩,⟨⟨(R u70 Z676 70),Z3818,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1386 32),(R u44 Z2243 44),Z2810⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3948,Z896,Z896⟩,(R (R u32 (R Z1612 u31 31) 32) u64 64),(R Z2432 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4032,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1881,(R Z2592 u122 122)⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,⟨(R u57 Z1234 57),Z4148,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2035,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1424 u91 91) u96 96),Z2304,Z2838⟩⟩,⟨⟨⟨Z161,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z161,Z161⟩,⟨(R Z948 u91 91),Z3970,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1687 u105 105),(R Z2482 u108 108)⟩,⟨⟨(R u65 Z411 65),Z3498,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4055,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨Z609,Z3706,Z609,Z609⟩,Z1297,(R u44 Z2118 44),Z2767⟩,⟨⟨(R Z786 u96 96),Z3880,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1462,Z2335,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3321,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,(R Z3992 u100 100),Z986,Z986⟩,(R Z1742 u100 100),(R u121 Z2516 121)⟩,⟨⟨Z453,Z3545,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4088,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1958,Z2686⟩,⟨⟨(R u6 Z641 6),Z3776,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1344 27) u31 31) u59 59),(R u107 Z2215 107),Z2790⟩,⟨⟨(R u65 Z826 65),Z3907,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2361,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3933,Z873,Z873⟩,(R Z1529 u96 96),(R u63 Z2390 63)⟩,⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4016,Z1034,Z1034⟩,(R u44 Z1817 44),Z2570⟩,⟨⟨(R Z521 u91 91),Z3615,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1210 u96 96),Z4134,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z2004 71),(R Z2725 u61 61)⟩,⟨⟨Z686,Z3826,Z686,Z686⟩,Z1390,Z2280,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,(R Z3956 u100 100),Z902,Z902⟩,(R u1 Z1649 1),Z2439⟩,⟨⟨(R u1 Z373 1),Z3445,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4039,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1889,Z2613⟩,⟨⟨(R Z578 u108 108),Z3661,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1252 121),Z4153,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2051,Z2754⟩,⟨⟨(R u71 Z730 71),Z3861,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1434,(R (R Z2323 u105 105) u125 125),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3301,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z952,Z3974,Z952,Z952⟩,Z1701,(R Z2486 u108 108)⟩,⟨⟨Z424,Z3508,Z424,Z424⟩,⟨Z1105,Z4059,Z1105,Z1105⟩,Z1926,Z2642⟩,⟨⟨Z616,Z3735,Z616,Z616⟩,Z1303,Z2126,Z2776⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,Z2341,Z2887⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3328,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3998,Z992,Z992⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨Z460,Z3564,Z460,Z460⟩,⟨(R u71 Z1155 71),(R Z4106 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1968 7),Z2695⟩,⟨⟨(R u6 Z648 6),Z3783,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2794⟩,⟨⟨(R u65 Z834 65),(R Z3915 u100 100),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1492 32),Z2366,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3940,Z880,Z880⟩,(R (R (R Z1582 u91 91) u96 96) u127 127),(R Z2404 u43 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3390,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4023,Z1041,Z1041⟩,Z1864,Z2577⟩,⟨⟨(R u44 Z534 44),Z3620,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1216,Z4138,Z1216,Z1216⟩,Z2017,Z2730⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1394 32),Z2287,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z3962,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1659 1),Z2450⟩,⟨⟨(R u1 Z383 1),Z3467,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4043,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1900 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z584,Z3671,Z584,Z584⟩,⟨Z1269,Z4158,Z1269,Z1269⟩,(R Z2063 u100 100),Z2758⟩,⟨⟨(R u32 Z749 32),Z3868,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1451 u31 31) u61 61),(R (R Z2327 u105 105) u125 125),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3312 u96 96) u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z974 u52 52),Z3980,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1710,(R u57 Z2493 57)⟩,⟨⟨Z434,Z3514,Z434,Z434⟩,⟨(R u7 Z1120 7),Z4079,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1941 70),Z2646⟩,⟨⟨Z625,Z3749,Z625,Z625⟩,Z1312,(R Z2142 u58 58),Z2781⟩,⟨⟨(R u1 Z804 1),Z3897,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),Z2348,Z2893⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3337,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4002,Z998,Z998⟩,Z1758,(R u121 Z2532 121)⟩,⟨⟨Z469,Z3572,Z469,Z469⟩,⟨(R u32 Z1168 32),(R Z4110 u100 100),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1977 7),(R Z2699 u100 100)⟩,⟨⟨Z656,Z3789,Z656,Z656⟩,(R u27 Z1378 27),(R u44 Z2235 44),Z2801⟩,⟨⟨Z845,Z3921,Z845,Z845⟩,(R u32 Z1497 32),Z2371,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3102 u108 108) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3944,Z889,Z889⟩,(R u32 (R Z1608 u31 31) 32),(R u107 Z2413 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3417,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4027,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1875 u5 5),Z2586⟩,⟨⟨(R u44 Z543 44),Z3632,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1226 57),Z4143,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2025,Z2742⟩,⟨⟨(R u71 Z714 71),Z3837,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R Z2299 u61 61),Z2829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3966,Z928,Z928⟩,(R u65 Z1676 65),Z2465⟩,⟨⟨(R u65 Z399 65),Z3483,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4049,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4163,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u57 Z2081 57),Z2762⟩,⟨⟨Z761,Z3876,Z761,Z761⟩,Z1456,Z2331,Z2863⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3317,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3984,Z978,Z978⟩,Z1725,(R u57 Z2502 57)⟩,⟨⟨Z443,Z3521,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4084,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1949 70),Z2678⟩,⟨⟨(R Z632 u69 69),Z3758,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1320 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2785⟩,⟨⟨(R u1 Z811 1),Z3903,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1483 32),Z2357,Z2897⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3353,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4006,Z1003,Z1003⟩,(R u107 Z1786 107),Z2551⟩,⟨⟨Z474,Z3579,Z474,Z474⟩,⟨Z1176,Z4116,Z1176,Z1176⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨(R u70 Z668 70),Z3805,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 (R u27 Z1382 27) 32),(R u44 Z2239 44),Z2805⟩,⟨⟨Z856,Z3925,Z856,Z856⟩,Z1512,Z2377,(R u121 Z2936 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
