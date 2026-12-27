import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2104452 : Store4 := (node (node (node (node (node (node (lf 141841429217284) (lf 15704563818) (lf 141841429217284) (lf 141841429217284)) (lf 15906250925) (lf 1540282755446259734) (lf 17114718443)) (node (node (lf 927837191354318982) (lf 17046839422) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685107381) (lf 14832853149) (lf 69826438225983)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 56630687899719) (lf 15369789635) (lf 3473689)) (node (lf 125906229469349) (lf 7315497035) (lf 16712016103) (lf 3359079))) (node (node (node (lf 1122437) (lf 1523847) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 136903762043081) (lf 17248936169)) (node (node (lf 1243008891927830532) (lf 117659019165736) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 105015844126878) (lf 69825498701855) (lf 2105599)) (node (node (lf 10805813397) (lf 126459138850916) (lf 10805813397) (lf 10805813397)) (lf 8486466154191170060422) (lf 128108474425541) (lf 3506487)) (node (lf 8486285992611741450374) (lf 8707854109071898132676) (lf 9150634525732254580904) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 15704580202) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716973625493) (lf 9150562459341049888920) (lf 16712130791)) (node (node (lf 5838725143) (lf 15704948842) (lf 5838725143) (lf 5838725143)) (lf 15235326147) (lf 140202699612375) (lf 3350935)) (node (lf 10671579287) (lf 110514274869385) (lf 1612345848116068390) (lf 3490121)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 1941613) (lf 3539327))) (node (node (node (lf 1679517) (lf 14228267092) (lf 1679517) (lf 1679517)) (lf 101716906541208) (lf 122060489179290) (lf 141303956054201)) (node (node (lf 119309428007063) (lf 123158724870216) (lf 119309428007063) (lf 119309428007063)) (lf 125907571876035) (lf 1585320401457348640) (lf 3211535)) (node (lf 15235063971) (lf 12175256455500821782594) (lf 9076870067985174806694) (lf 3473751)) (node (lf 1053937981860438178) (lf 186923151433796) (lf 15906676909) (lf 1523845)))) (node (node (node (node (lf 1204359) (lf 17046741118) (lf 1204359) (lf 1204359)) (lf 8707709976289488486564) (lf 122609976533143) (lf 16040911055)) (node (node (lf 401425) (lf 116558433779736) (lf 401425) (lf 401425)) (lf 12685058205) (lf 14832804045) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 98531217785703672605851654) (lf 15504007331) (lf 3244315)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 136904835915945) (lf 3359083))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 136904298930389) (lf 17248919761)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 139650795946142) (lf 69825364451407) (lf 17249067233)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 57729259987013) (lf 128108474179749) (lf 3350935)) (node (lf 1384489) (lf 5302214727) (lf 1630362445917274154) (lf 3473785))) (node (node (node (lf 7379454313395251101828) (lf 17046757502) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101167217803412) (lf 1558297154291458122) (lf 16577781975)) (node (node (lf 118208171548823) (lf 14228602964) (lf 118208171548823) (lf 118208171548823)) (lf 1613893) (lf 140202699579599) (lf 3514795)) (node (lf 14966579351) (lf 128107668906181) (lf 135805324288167) (lf 3211601)) (node (lf 58827026571307) (lf 1712209) (lf 1639370194458083372) (lf 1106053))) (node (node (node (lf 385041) (lf 14630920282) (lf 385041) (lf 385041)) (lf 105016045559963) (lf 51133398294605) (lf 1153058410315055288)) (node (node (lf 7969714099905612644488) (lf 136352864600136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 125907840344261) (lf 123710025212121) (lf 3326223)) (node (lf 1017906985415508131) (lf 129206375243971) (lf 57731273498665) (lf 3391835)) (node (lf 3288703013) (lf 121510599237829) (lf 15906676909) (lf 14228168788)))) (node (node (node (node (lf 1597587) (lf 1187975) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 1108004270018969750) (lf 140203773485287)) (node (node (lf 1450129) (lf 126454038577176) (lf 1450129) (lf 1450129)) (lf 516127) (lf 53332690034775) (lf 140204310257855)) (node (node (lf 6241394717) (lf 128657491050586) (lf 6241394717) (lf 6241394717)) (lf 127007083520195) (lf 1876069) (lf 3309861)) (node (lf 6912548903) (lf 14832738507) (lf 15638241449) (lf 3244397))) (node (node (node (lf 581639) (lf 14630838362) (lf 581639) (lf 581639)) (lf 3288703017) (lf 136903762026649) (lf 1153052362330144944)) (node (node (lf 117110136348821) (lf 1523892) (lf 117110136348821) (lf 117110136348821)) (lf 175925887369248) (lf 105784551419033653416149022) (lf 3162371)) (node (node (lf 6375612447) (lf 139653681234026) (lf 6375612447) (lf 6375612447)) (lf 44535120437257) (lf 1044961022799544484) (lf 3490115)) (node (lf 10920940888539839889416) (lf 7449731143) (lf 130307900334251) (lf 3219847))) (node (node (node (lf 630789) (lf 11275477032) (lf 630789) (lf 630789)) (lf 516119) (lf 122610379350219) (lf 25233924200)) (node (node (lf 963857191810515078) (lf 15302344804) (lf 963857191810515078) (lf 963857191810515078)) (lf 55531042021443) (lf 9371954918371161194654) (lf 3227913)) (node (lf 6509830175) (lf 8560226109437932765320) (lf 135805726941383) (lf 3375445)) (node (lf 102815948431523) (lf 14027448521) (lf 15906726061) (lf 1187973))) (node (node (node (lf 1433745) (lf 15302008932) (lf 1433745) (lf 1433745)) (lf 104466222637210) (lf 123709890978005) (lf 17248788669)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 8412634141899923931268) (lf 141302345474265) (lf 3277077)) (node (lf 95119098552483) (lf 129207314800843) (lf 66527500738633) (lf 3375457)) (node (lf 7315234853) (lf 120960776315028) (lf 61030076833839) (lf 14630821978)))) (node (node (node (node (lf 73733) (lf 11275395112) (lf 73733) (lf 73733)) (lf 11879702699) (lf 136903762043093) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 12080971816) (lf 10403111059) (lf 10403111059)) (lf 8523341871) (lf 53332690001999) (lf 1153061708849987774)) (node (node (lf 85837127663781805736280084) (lf 126458870415456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 127008023044291) (lf 1603338648727093284) (lf 3195179)) (node (lf 127004935774371) (lf 15906513101) (lf 16712016073) (lf 3309935))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 11879686313) (lf 136903761928345) (lf 1153051262549885104)) (node (node (lf 1237015) (lf 14631207002) (lf 1237015) (lf 1237015)) (lf 5033746499) (lf 140202833862871) (lf 3227907)) (node (lf 6375858207) (lf 12101532530700077023240) (lf 61029808136231) (lf 3211591)) (node (lf 101716705222821) (lf 16040730831) (lf 1071986469458690218) (lf 3408255))) (node (node (node (lf 1286289) (lf 1523857) (lf 1286289) (lf 1286289)) (lf 101716973658265) (lf 122060556427466) (lf 141303956300009)) (node (node (lf 1261025489527685128) (lf 17047175294) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 55531042086981) (lf 1843297) (lf 3260685)) (node (lf 1008894837821505680) (lf 1663051) (lf 9076870068535266394278) (lf 3490133)) (node (lf 129204361715875) (lf 15101206729) (lf 15906726093) (lf 11275378728))) (node (node (node (lf 1695879) (lf 15704662122) (lf 1695879) (lf 1695879)) (lf 1548349) (lf 121510733455565) (lf 17181671612)) (node (node (lf 120409073885339) (lf 136353669906516) (lf 120409073885339) (lf 120409073885339)) (lf 1630279) (lf 9445746397715736690848) (lf 3277079)) (node (lf 125905692565667) (lf 1053962173398221003) (lf 15638257893) (lf 3375461)) (node (lf 12684992683) (lf 52232641372183) (lf 69826438291503) (lf 15301910628))))) (node (node (node (node (node (lf 1204357) (lf 16643981317) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 122610110881991) (lf 16040943823)) (node (node (lf 1187857) (lf 12080840728) (lf 1187857) (lf 1187857)) (lf 12685107373) (lf 15101305045) (lf 210015244632158)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 56630687883331) (lf 15369789603) (lf 3490073)) (node (lf 125906229502117) (lf 5436448837) (lf 15638257865) (lf 3408231))) (node (node (node (lf 1220741) (lf 13422362631) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 119311441666201) (lf 16040927409)) (node (node (lf 99516071190675) (lf 119858042454056) (lf 99516071190675) (lf 99516071190675)) (lf 139650796044462) (lf 52232909938767) (lf 17249067233)) (node (node (lf 12684894365) (lf 128658162139236) (lf 12684894365) (lf 12684894365)) (lf 8486466157489704943750) (lf 128108474425509) (lf 3522871)) (node (lf 1035920284480454790) (lf 5436465223) (lf 1925227) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 16643981319) (lf 110512261243017) (lf 110512261243017)) (lf 103915996881045) (lf 9150593986187843141784) (lf 16712130775)) (node (node (lf 10256777031044749778950) (lf 16644472952) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 13624729795) (lf 122610245099679) (lf 3416479)) (node (lf 12819095707) (lf 119311039013061) (lf 13208364209916567142438) (lf 3195211)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 59930565189709) (lf 57349))) (node (node (node (lf 1679533) (lf 14362001425) (lf 1679533) (lf 1679533)) (lf 136351858458792) (lf 1810525) (lf 136904835801273)) (node (node (lf 119307817394325) (lf 125357748158536) (lf 119307817394325) (lf 119307817394325)) (lf 125907840311491) (lf 12986944728738600452128) (lf 3244303)) (node (lf 11476983971) (lf 120410416455883) (lf 1908841) (lf 3490135)) (node (lf 1417261) (lf 186923151433748) (lf 1941709) (lf 13422362629)))) (node (node (node (node (lf 1335431) (lf 139271) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 1108007568621101254) (lf 16040911023)) (node (node (lf 663569) (lf 117657945423896) (lf 663569) (lf 663569)) (lf 851282596235411612) (lf 14832803997) (lf 1720444884026638398)) (node (node (lf 1946378261) (lf 123159932829786) (lf 1946378261) (lf 1946378261)) (lf 98531217821735768226848774) (lf 15772442819) (lf 3490077)) (node (lf 8412526040113757855876) (lf 7315628109) (lf 128108608430249) (lf 3391851))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 8781505959783715651750) (lf 123709622493337) (lf 17248886993)) (node (node (lf 99516339658901) (lf 128654135607336) (lf 99516339658901) (lf 99516339658901)) (lf 175926021685296) (lf 69825364451359) (lf 2105593)) (node (node (lf 14832607389) (lf 136354877866086) (lf 14832607389) (lf 14832607389)) (lf 40136939708425) (lf 130307497435301) (lf 3440961)) (node (lf 26940786663461) (lf 6375989323) (lf 1630363545428901930) (lf 3506553))) (node (node (node (lf 237585) (lf 10200743953) (lf 237585) (lf 237585)) (lf 103366241058964) (lf 1558297154291458074) (lf 1144050661371723990)) (node (node (lf 711652314142883974) (lf 14362820694) (lf 711652314142883974) (lf 711652314142883974)) (lf 46734143692867) (lf 140202699579551) (lf 3547567)) (node (lf 14966841503) (lf 128106595131529) (lf 128108608413863) (lf 3244369)) (node (lf 163830319906859) (lf 53331750395977) (lf 15906726117) (lf 139269))) (node (node (node (lf 647185) (lf 15033171985) (lf 647185) (lf 647185)) (lf 103916399583387) (lf 51133398294557) (lf 1153058409375531192)) (node (node (lf 7969822186296669536392) (lf 139651399532616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 125908377215173) (lf 141302345490653) (lf 3178773)) (node (lf 1351717) (lf 129207314784459) (lf 66527500755017) (lf 3490139)) (node (lf 4094042157) (lf 121510599237781) (lf 1957999) (lf 14362001413)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 1108007568553853078) (lf 131407411994831)) (node (node (lf 1712273) (lf 128653061865496) (lf 1712273) (lf 1712273)) (lf 1040447) (lf 53332690034767) (lf 140203773386943)) (node (node (lf 4093878293) (lf 136354072559706) (lf 4093878293) (lf 4093878293)) (lf 127007486189767) (lf 59930162274341) (lf 3309863)) (node (lf 6912598055) (lf 15906480331) (lf 136904835899593) (lf 3309933))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 11215841098488869093392) (lf 136904298930377) (lf 1071986469257216176)) (node (node (lf 6641530511650192507012) (lf 13423247432) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1597507) (lf 123710025195735) (lf 3187075)) (node (node (lf 6375596059) (lf 139654620758136) (lf 6375596059) (lf 6375596059)) (lf 12101532530700077023300) (lf 1062975421309026468) (lf 3195205)) (node (lf 10920940892388331929608) (lf 7449862223) (lf 131407411962059) (lf 3416479))) (node (node (node (lf 368669) (lf 1474577) (lf 368669) (lf 368669)) (lf 319511) (lf 122610379350171) (lf 3080313)) (node (node (lf 1253401) (lf 15436562534) (lf 1253401) (lf 1253401)) (lf 46734412161093) (lf 9371954918371161129118) (lf 3178765)) (node (lf 6509830173) (lf 8560262138234951729288) (lf 135805726941351) (lf 3391829)) (node (lf 129204227498147) (lf 15101206735) (lf 15906726117) (lf 10200743941))) (node (node (node (lf 1695889) (lf 15435874321) (lf 1695889) (lf 1695889)) (lf 855787295844155546) (lf 123709890977997) (lf 15906611389)) (node (node (lf 155033153011739) (lf 125358553464916) (lf 155033153011739) (lf 155033153011739)) (lf 8412670170696942895236) (lf 9445746397716005191888) (lf 3326229)) (node (lf 99517145063587) (lf 129207314768067) (lf 66527500738601) (lf 3440993)) (node (lf 7315365933) (lf 118761551593620) (lf 69826438324303) (lf 15033171973)))) (node (node (node (node (lf 172037) (lf 1474567) (lf 172037) (lf 172037)) (lf 12819243183) (lf 119311441764505) (lf 16040960233)) (node (node (lf 84672462880915) (lf 12483625000) (lf 84672462880915) (lf 84672462880915)) (lf 8523341855) (lf 69825498701911) (lf 1153061708313116862)) (node (node (lf 10537361557) (lf 128657893703776) (lf 10537361557) (lf 10537361557)) (lf 127008023109831) (lf 1603340847750348836) (lf 3178801)) (node (lf 127005338443943) (lf 14832738501) (lf 16712016041) (lf 3342703))) (node (node (node (lf 1122313) (lf 15435874311) (lf 1122313) (lf 1122313)) (lf 797232803100295312) (lf 9150593986187843240136) (lf 2023651)) (node (node (lf 2080579607) (lf 15033860192) (lf 2080579607) (lf 2080579607)) (lf 1450199766641705027) (lf 140202833862863) (lf 3260675)) (node (lf 10805829787) (lf 12101532530700077006856) (lf 1612349146718330950) (lf 3342663)) (node (lf 97318121808009) (lf 13893198023) (lf 1071986469458493610) (lf 3441023))) (node (node (node (lf 1417361) (lf 13422362641) (lf 1417361) (lf 1417361)) (lf 136901614280873) (lf 122060556427418) (lf 136905775456473)) (node (node (lf 1261025489527668744) (lf 116561655005256) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 97926090784102505085681668) (lf 53332690051105) (lf 3293453)) (node (lf 1008894837687255184) (lf 58829979623499) (lf 8781695141208057757862) (lf 3359063)) (node (lf 129205167055019) (lf 8265082710607389065360) (lf 15906726061) (lf 1474565))) (node (node (node (lf 1433759) (lf 16643981329) (lf 1433759) (lf 1433759)) (lf 173726931189788) (lf 14832853205) (lf 15839494332)) (node (node (lf 120407194820755) (lf 139652204838996) (lf 120407194820755) (lf 120407194820755)) (lf 47833655337027) (lf 9445746396616225063072) (lf 3375385)) (node (lf 125906229436579) (lf 1679437) (lf 136904835916005) (lf 3391845)) (node (lf 15906218155) (lf 188022797295686) (lf 13503516619794991923246) (lf 15435874309))))) (node (node (node (node (node (lf 1335429) (lf 16644087928) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 135804653084887) (lf 16040943791)) (node (node (lf 139273) (lf 12483493912) (lf 139273) (lf 139273)) (lf 12685107357) (lf 15101305037) (lf 210015244632126)) (node (node (lf 981886983952629915) (lf 128657222615126) (lf 981886983952629915) (lf 981886983952629915)) (lf 56630687948871) (lf 15772475619) (lf 3522841)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 15638257833) (lf 3424615))) (node (node (node (lf 1351813) (lf 13422878792) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 136903762043033) (lf 17248919785)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 139650796044446) (lf 69825364451415) (lf 17249067257)) (node (node (lf 14832378013) (lf 136354743648356) (lf 14832378013) (lf 14832378013)) (lf 1646665) (lf 130307497681093) (lf 3178813)) (node (lf 1035923583082487942) (lf 6376005711) (lf 1630363545496281162) (lf 3424633))) (node (node (node (lf 6198790635083801870468) (lf 16644104312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103366442524836) (lf 9150593986187708924056) (lf 17114783975)) (node (node (lf 87421443301523) (lf 17047126142) (lf 87421443301523) (lf 87421443301523)) (lf 15235342531) (lf 140202699612367) (lf 3449251)) (node (lf 14966579355) (lf 128107132035269) (lf 128108608643271) (lf 3342667)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 59930565189677) (lf 1105925))) (node (node (node (lf 918828892453732484) (lf 14362484822) (lf 918828892453732484) (lf 918828892453732484)) (lf 136351858360472) (lf 53332555817045) (lf 1153058410315186392)) (node (node (lf 119309428007061) (lf 126457259802696) (lf 119309428007061) (lf 119309428007061)) (lf 125908377182403) (lf 1585320401457250336) (lf 3260687)) (node (lf 15235080355) (lf 129206509478091) (lf 66527500755045) (lf 3539287)) (node (lf 3020251173) (lf 186922681532436) (lf 1941677) (lf 13422862408)))) (node (node (node (node (lf 1597575) (lf 1187847) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 999917878962077846) (lf 17114718415)) (node (node (lf 1187977) (lf 119856968712216) (lf 1187977) (lf 1187977)) (lf 1564735) (lf 8265136760400524181660) (lf 141304358756543)) (node (node (lf 2214830101) (lf 125358956118106) (lf 2214830101) (lf 2214830101)) (lf 98531217821735768159698950) (lf 15772442787) (lf 3178785)) (node (lf 1368103) (lf 14027432139) (lf 16712016101) (lf 3178861))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 1450033) (lf 136903762026697) (lf 17248886961)) (node (node (lf 117108525703317) (lf 136350717116456) (lf 117108525703317) (lf 117108525703317)) (lf 175926021685280) (lf 69825364418639) (lf 2105569)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 57729796874311) (lf 1062977070778040516) (lf 3522881)) (node (lf 10920688686960707141640) (lf 7449731147) (lf 131407546245347) (lf 3539321))) (node (node (node (lf 368657) (lf 10201735192) (lf 368657) (lf 368657)) (lf 846777897163456660) (lf 12765570287955624935450) (lf 2039929)) (node (node (lf 963853893275631750) (lf 14631256154) (lf 963853893275631750) (lf 963853893275631750)) (lf 55530236715075) (lf 9371954918371161194702) (lf 3383707)) (node (lf 8191210140627843104918) (lf 8560262142083443769540) (lf 131407143526599) (lf 3293521)) (node (lf 102816082665643) (lf 12396576851988690042896) (lf 1941739) (lf 1187845))) (node (node (node (lf 9961593105864873607174) (lf 15033573472) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015911211163) (lf 53332555767885) (lf 17248919773)) (node (node (lf 7969822190145161576584) (lf 117661971955796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 125908377247941) (lf 141302345490649) (lf 3195157)) (node (lf 55528357437477) (lf 120410416439491) (lf 66527500754985) (lf 3318163)) (node (lf 7315267629) (lf 121510330671253) (lf 69826438324327) (lf 14362386518)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 123709622509781) (lf 140203773452495)) (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (lf 8523341871) (lf 69825498701915) (lf 1153061708850118878)) (node (node (lf 6241361941) (lf 139652607492186) (lf 6241361941) (lf 6241361941)) (lf 127008023060679) (lf 1603340847951945796) (lf 3457321)) (node (lf 10847144907794660253702) (lf 14027432133) (lf 136904835899561) (lf 3342701))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 11879702701) (lf 123709622395033) (lf 1153052362329948336)) (node (node (lf 7822122132367603810436) (lf 14228553812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4765294659) (lf 140202833862875) (lf 3195139)) (node (lf 4228112407) (lf 12101424440460528091144) (lf 1062977070777794724) (lf 3342661)) (node (lf 10920940892388331913224) (lf 14027448523) (lf 129207851638955) (lf 3359103))) (node (node (node (lf 630813) (lf 1474705) (lf 630813) (lf 630813)) (lf 4228177943) (lf 121510733373595) (lf 25233924200)) (node (node (lf 1261025489527685140) (lf 15704997994) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 55530505183301) (lf 9371954918370892693662) (lf 3195149)) (node (lf 6509830169) (lf 8560262142083443769480) (lf 135805189808295) (lf 3424597)) (node (lf 129205167038635) (lf 14027432137) (lf 130307900350669) (lf 10201636888))) (node (node (node (lf 1302663) (lf 15436226662) (lf 1302663) (lf 1302663)) (lf 103366643761306) (lf 15101305051) (lf 17181802716)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 8412670172895966150788) (lf 8302034753247350751392) (lf 3162391)) (node (lf 125905424130211) (lf 981897982156300482) (lf 57731139051561) (lf 3490145)) (node (lf 11879686315) (lf 120960574849172) (lf 69826438324271) (lf 15033475168)))) (node (node (node (node (lf 303109) (lf 1474695) (lf 303109) (lf 303109)) (lf 16040468655) (lf 123709622509769) (lf 17248936173)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 140200551866543) (lf 53332690001951) (lf 1148553160883421374)) (node (node (lf 12684861595) (lf 136354475212896) (lf 12684861595) (lf 12684861595)) (lf 7896134315035445444742) (lf 13134568226422339960868) (lf 3309873)) (node (lf 127005338427555) (lf 15906480325) (lf 15638012073) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 40134926082057) (lf 40134926082057)) (lf 103916265447589) (lf 8265118743802991411352) (lf 2015458)) (node (node (lf 47830836387863) (lf 15302295652) (lf 47830836387863) (lf 47830836387863)) (lf 13356277955) (lf 140202833862815) (lf 3293443)) (node (lf 10805829783) (lf 119310502125765) (lf 1612349146718330918) (lf 3408201)) (node (lf 6789194545579406164104) (lf 14966972619) (lf 1062978719843958954) (lf 3473791))) (node (node (node (lf 1679505) (lf 13422960712) (lf 1679505) (lf 1679505)) (lf 136901614280857) (lf 999920078253801626) (lf 136905775325369)) (node (node (lf 101715094462613) (lf 117661166649416) (lf 101715094462613) (lf 101715094462613)) (lf 97926681079912863791333380) (lf 1585320401457348688) (lf 3326221)) (node (lf 11208532131) (lf 58829979639883) (lf 9076843046387410583718) (lf 3408215)) (node (lf 129205167022243) (lf 1744981) (lf 1941733) (lf 1474693))) (node (node (node (lf 1695903) (lf 16644186232) (lf 1695903) (lf 1695903)) (lf 103916399665325) (lf 121510733455517) (lf 140753327849660)) (node (node (lf 120409073901723) (lf 119861129461846) (lf 120409073901723) (lf 120409073901723)) (lf 56629748359235) (lf 15504023779) (lf 3408153)) (node (lf 99517413531813) (lf 5436448843) (lf 128108608659657) (lf 3424613)) (node (lf 11879686309) (lf 188022797295638) (lf 13503584176538449985582) (lf 15436128358))))) (node (node (node (node (node (lf 1597573) (lf 17046683653) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 135804250415255) (lf 17114718439)) (node (node (lf 270353) (lf 109961363914776) (lf 270353) (lf 270353)) (lf 12685058221) (lf 15101304989) (lf 210015244501054)) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (lf 98530627489893313900199942) (lf 15504007363) (lf 3195163)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 136904835915977) (lf 3457383))) (node (node (node (lf 1613957) (lf 14227767303) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 123709622493385) (lf 15906709713)) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (lf 1144019321196232862) (lf 52232909938719) (lf 141304358969569)) (node (node (lf 12684861589) (lf 139653278580836) (lf 12684861589) (lf 12684861589)) (lf 44535120453701) (lf 130307766132933) (lf 3277117)) (node (lf 1035923583015338118) (lf 7449747535) (lf 1630363545496281130) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 17046683655) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103366442524820) (lf 1794139) (lf 17114783959)) (node (node (lf 118207768879251) (lf 13423296584) (lf 118207768879251) (lf 118207768879251)) (lf 1017924579749298371) (lf 140202699612319) (lf 3482023)) (node (lf 12819095703) (lf 114912455598217) (lf 135805726957799) (lf 3178833)) (node (lf 1400875) (lf 8781650092566125297862) (lf 1639370194860736556) (lf 1089543))) (node (node (node (lf 253969) (lf 14630469649) (lf 253969) (lf 253969)) (lf 105016045559979) (lf 53332555816989) (lf 1153058410315186360)) (node (node (lf 6789122479188201341064) (lf 128656283091016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 117111747322053) (lf 1585320401323032608) (lf 3293455)) (node (lf 15235113123) (lf 120410282221763) (lf 57731273498697) (lf 3359067)) (node (lf 7315234859) (lf 1531274456545656852) (lf 15906676941) (lf 14227767301)))) (node (node (node (node (lf 1335443) (lf 1105937) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 1108007568621101206) (lf 17114718383)) (node (node (lf 1319057) (lf 123155503644696) (lf 1319057) (lf 1319057)) (lf 516143) (lf 1826911) (lf 140204310388927)) (node (node (lf 4093911069) (lf 126458467762266) (lf 4093911069) (lf 4093911069)) (lf 118210990497987) (lf 8634112179769926238370) (lf 3227941)) (node (lf 56628003282983) (lf 13758980293) (lf 15638241481) (lf 3195245))) (node (node (node (lf 319495) (lf 14630469639) (lf 319495) (lf 319495)) (lf 3288719401) (lf 119311307448473) (lf 1153052362330144976)) (node (node (lf 117110136316053) (lf 139649252048936) (lf 117110136316053) (lf 117110136316053)) (lf 175926021586976) (lf 69825364418591) (lf 17249018081)) (node (node (lf 4228128799) (lf 136355146301546) (lf 4228128799) (lf 4228128799)) (lf 44535120453641) (lf 1062977070778040484) (lf 3547567)) (node (lf 10920940892388331929636) (lf 6375989319) (lf 130307900334283) (lf 3187075))) (node (node (node (lf 630801) (lf 11274616849) (lf 630801) (lf 630801)) (lf 516135) (lf 1558296054712582170) (lf 25233924200)) (node (node (lf 963857191877664902) (lf 15033909344) (lf 963857191877664902) (lf 963857191877664902)) (lf 46734412128323) (lf 8265145767599913156766) (lf 3178761)) (node (lf 1318945) (lf 7969930299079227113608) (lf 131407143526567) (lf 3342673)) (node (lf 129204361732267) (lf 12396644407632502292496) (lf 15906726093) (lf 1089553))) (node (node (node (lf 1302673) (lf 15301640209) (lf 1302673) (lf 1302673)) (lf 104466222637226) (lf 53332555767837) (lf 17248919741)) (node (node (lf 7969822190145161560200) (lf 119860995244116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7822338331541218279556) (lf 123709890961617) (lf 3227925)) (node (lf 1315075283132653572) (lf 129206509461699) (lf 57731273269289) (lf 3342687)) (node (lf 4094009381) (lf 120960776315076) (lf 61030076833871) (lf 14630469637)))) (node (node (node (node (lf 1089541) (lf 11274616839) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 119311441764553) (lf 140203773452463)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (lf 8523341855) (lf 53332690034719) (lf 1153061708850118846)) (node (node (lf 6241624093) (lf 125359358771296) (lf 6241624093) (lf 6241624093)) (lf 118211393151171) (lf 1603340847951945764) (lf 3162411)) (node (lf 96218610196643) (lf 14832771277) (lf 128108474212521) (lf 3285391))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 11879702697) (lf 136904298930329) (lf 1153052362061512880)) (node (node (lf 7822230220957683957892) (lf 14362771542) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5033730115) (lf 123710025195679) (lf 3219847)) (node (lf 6375596055) (lf 12101532526851584983048) (lf 1892455) (lf 3162439)) (node (lf 101716168335525) (lf 14966989007) (lf 1071986469458690250) (lf 3383707))) (node (node (node (lf 9887797121271134814212) (lf 1523729) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 170428463366166) (lf 122610245001371) (lf 25233924200)) (node (node (lf 1261021641035644936) (lf 16644522104) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 55531042054213) (lf 9371950412022486253726) (lf 3244301)) (node (lf 87046200935750735069642768) (lf 8560262142083443753096) (lf 9076870068535266394310) (lf 3473749)) (node (lf 102816082649251) (lf 15101206733) (lf 130307900350637) (lf 11274616837))) (node (node (node (lf 1433735) (lf 15704342545) (lf 1433735) (lf 1433735)) (lf 104466155389082) (lf 123709890977949) (lf 17181802684)) (node (node (lf 120407060603027) (lf 128657088397396) (lf 120407060603027) (lf 120407060603027)) (lf 8412670172896167501956) (lf 9445746397716005126304) (lf 3227927)) (node (lf 99517413499043) (lf 1053955576194228418) (lf 66527500509225) (lf 3514795)) (node (lf 11611234469) (lf 1761367) (lf 69826438291535) (lf 15301640197)))) (node (node (node (node (lf 565253) (lf 1523719) (lf 565253) (lf 565253)) (lf 11745452199) (lf 136904298930391) (lf 16040960209)) (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (lf 140200551866527) (lf 69825498701903) (lf 17249067257)) (node (node (lf 14832345243) (lf 139653010145376) (lf 14832345243) (lf 14832345243)) (lf 8486430125394151096454) (lf 130307766132963) (lf 3359031)) (node (lf 783718705347707014) (lf 15906611405) (lf 136904835670185) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 15704342535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 103916265447573) (lf 9150593986187843240088) (lf 17114800375)) (node (node (lf 5838675991) (lf 15436513382) (lf 5838675991) (lf 5838675991)) (lf 13624713411) (lf 122610245099727) (lf 3326211)) (node (lf 12819112095) (lf 128106595147973) (lf 13208364209916567142438) (lf 3457353)) (node (lf 8560081976655523119240) (lf 16040714443) (lf 1071985919098699946) (lf 3506559))) (node (node (node (lf 1417373) (lf 14227767313) (lf 1417373) (lf 1417373)) (lf 136901614182553) (lf 120960977551514) (lf 141303956185305)) (node (node (lf 101715094462601) (lf 119860189937736) (lf 101715094462601) (lf 101715094462601)) (lf 117111478853827) (lf 12986944728738600452128) (lf 3162383)) (node (lf 11476967587) (lf 58829979607107) (lf 9076870068535266164902) (lf 3424599)) (node (lf 837765199746654370) (lf 51132995510293) (lf 15906676941) (lf 1523717))) (node (node (node (lf 1695919) (lf 17046683665) (lf 1695919) (lf 1695919)) (lf 103916399665309) (lf 14832853197) (lf 2089087)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 56630151028807) (lf 15772459235) (lf 3424537)) (node (lf 125905692598437) (lf 5167996997) (lf 128108608659625) (lf 3457381)) (node (lf 12685025453) (lf 188022327394326) (lf 16040943847) (lf 15704342533))))))
set_option maxRecDepth 524288 in
private def p2104452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96c42a453f8a6e024c048808d00e601c4408859d0c6e06fc1a885eb031a0be429f87810d9a1e8432a887d0842069c00983229507024c046851913260b2442e859d06a125ce2f589729337024c04886a113352a0630c863494ff1b4c02b4a7d812602442e086390c0e158c53dc53b10e929ce247849514e529e630c863294ef15c416b851494eb26f428a4a7388b221a2538c3fb07ca29be17c82c906a12546359895094db0c041fd4a6994d21eaa535c5c10c7129a64e883e294cf1b143d2865294cb0d4442e4a6385ae1454530c9cd07c11e663428687076612842fdc06d0bf61b9c3b6879894bf0afc1c782f494bb19e433b848b128d296e1cc83950a590676305819d0ab129064c2837486370c6c5204a59873e295e243806494ab0e6c1774a5387360bd2528c08f01262194436841f09f1293e01a8039082620b2526c5dd10e1292e01e80da92bb12044ae4a498b061562523c48f13c129161ec835494871eec508864e8e7f1e7439f4a418c12155a51fc5850ab128f64e587a28eb31d6432886c90f5528ee101806494730a4c3424a0984ba19a2502c6cd0eb60fea4fdc601131127b636687b5145527a624d89e185261a1a4c8c7a70ebd1f9e3db875a8faf265c3bc4051817e01423e1c5e5050e19da3b7c3010a751cf627f863c8e0306042c8833589fe172c297405181721c0440180bb0ede1fac39e86490c8e1fec40382930fd601443e5801f0036006432987c30f421e8c3d487ab0dbe1b3436186c70d921acc3da87530e7e1c0c3a386850d0e036c2fb848f029e05543f983cf13ea1f9c20a840d09f20be41ec83348e7b1fac00d80190ca61e8c3d586c30d921d4c38180db02aa1fcc3eb873d100d1f5e00c801b0ca61eac364870301b605543f987eb052627a23b7c7011006006c00c86530f561b2438180db02aa28123a0c76f0dd301b436086e88e7b191c4f689f50fcd1c0605f87008e2b055406d47018fd6190c00f801b00321aac380841f08321fcc3f3873d051a055414980db0e2a201a39ec41f0fe610643a087e68e2b1bf4361875307ce11944f087ee8e0302e43f586ab0e021f9c38a87e30c8619942b189f5003e006439e87528e83007c00d801902aa036c37e86ff0d861b143a9872b14120f9a38ac64314251c06321801b00322644208848f0e2a1b1c38080db02aa1fcc4f6880705261d0238ac6430cca158c20882f9003e006438a873f066e1f8c3eb89fa8e830be43328563003e00645098740946f17dc3414a358bbe0192519c9c50ef128c64e78992945f007c00e8518945b0bac29649478bc6251a515c49b0d0d28a626486150d290cd619a87e2944f0c542ab4a258e061b24511c7ab0ca528863418a1f938a1dc24eec69713ba1a6250ec2250101286e3628772874f127c27283a70d0527ee00e80190ac6167c4fd47d78c8610843eb86649433166c3334a178f661dea50ac7770e051d0634387e30e821efa509c5990cc9266617383ee8faf26643eb4a118d8a1e92507c7a50f4e1caa3ebc7fb0b3e06443eb4a0d82960aa2505c68707661a12504c2ad08c609e433c4a078f621c1a502c6ad0fe5271e32989c70d0d280e1fd83b10d05280636689ff8f6a1a1a4fec28104e127ee0d887d693f31b1c38a49f78c0e1a5a4fac01f00360f924f9c5810cc927c6210866493df125434349ed882a12e420749e3933e06c24dcc9b90e291f0e3e587c30ca61e8436687b50d0e1a141d989e293d70a0433b49e9803e006c3d087a30d9a1b0c3da875307ca1f9c20a840f091e12e4343880693cf26cc38f49e58f6a1a124f1c5f900d92786260869893bf181c34a49dd8996183c04049db87ca27663a989d78d8627563d1865293a7177431c49d18d921d6239ec6c30e7a0cdc17c8410939f0f944e6c77f0f3a1d5a4e5c7b30ea5272634289c78f4227163db87b4938714ec4e0c9970f4126fe28c89bd92f619524ddc4c1082526e63ce87a8936f1a144dac7b513671b344d8c7a10ca526be2ee8676935b0c544d0499f933e1c524d5c2eb06ad1d0619b86c90e8126a62e98676934f1aac33249a5860a0fec1d9853a93471d7c3d387ba9343105c208499f8d8e1ea432a499d8d9a1e8432a499b8c0e18da4ccc649062a108420849978f6e1e024cac39b00c9264e16b85188d4f18fc35384370cd126161c8898493231064207498f8a6214bc1ce85e100c9262e298852f073a0bba1e1c3c313152636320863c8f131edc3c4498b845202024c4c63f0d4a1a524c3c50900290e4e1c981fb00c926161c98674930707341394981853e0a74040497f8d421a624bec6a10c1a1a524bdc77b0f661e8a060c0c112ed25e63ce878692ef064c49ec93d000125d604e83e292e71a8434b497181fe116a4b7c6c70efd25b616b83e092d70ff41f1895f92be1d6a2d8c5b10c7925a62e685b692cf19144b2c5050c79258e31d85b692c30f844afc6cd0ea1257623f806492b716e42df8207072601924acc6a10ced255e2e6867a92ab18042dc49538d4219d236ac6e10d6f015c35b86d492a31ac4000494f8a160dcc2de494d8a16143400a494b8002015c35887af0da525263db871e928f179403249458bb61764032494386e225062628458927f0c54205493d80da1ad43d886e092771b84036493985820afc2db4937815e0fca49ac023012e046c080806f00c9) (q (ReplayFast.packedGroup 6 0x28ce519851686530b3455d8861065229f6214886d086221341668a7d1102126c54085170ef21b345664ad1851a1a1a540c093012201cc03885c11462197c2c08a8094fb10a44368ad1059a024c048863f0d4a199c2c0887506022b4c36687790a2e170431a85eb12a629f423d878710d21b1c248876107f52b4e18086a50c7e1d6c3c083fb0a76123c2f5869495a30b3404980910cc2198c53586370a2e17ac3bc86cd0f021ed4549888113362aca194c2cd15762184214886d086221342b1856710ea266c440849b14622b3436687790a360ca41fd875f0d8a2b3e3dd89e8959b1d6c39bc0bf07f91bf6166809d0dfa213456588610e6e10e442e8abb85ae0f943ab86c70efe146c4c9856314631aac5354737859a1bf44268acb10c2027443e873710da10d442e857105ae28c239bc87d059a1bf44268acb10c21cdc432842310ba276e2b889bd13251cde26c887d0dfa213456583f708760c9443c82cd0dfa21345658861013a0394288809301220234408805b0fa21cdc2b185730aca2aec4288875038605740c480a3002a0c441a882c913b51cde430880d0f9a020c32787a10f461b34361875b0f6a1d4c3bd83e307ca145c1d5846308de0b442e085c500ae1b4c4a986b311021cdc24d868307f617cc2f68308959702bc42a4ac984f219ea560c25b0ccd2ace3b7887495172af42b1856515311bf637e86a101a625cc038805b00b21f4433c83eb016a003c04b81e104ea21623a2c5630b022acc43a46fd859a2a2c56080d312e61bf43a289cf0cf12996049808d0ac615d453249cf80ba01645654745859a034c4b98a8b15821bf404e807300de017402c87d10cf2118c1f58861016a004404b837708c213543a2887d152e146c4e683e68dfb1bf443484750cf11bf6049808f00e601bc22386fd07d6105426b84f68dfb111c440809d0dfa21f42888093011e0234039806f00ba01643e88861016a00444e782f510ba107443284d7094a13dc23183e30ea21d5c36686c70eb61dfc1fd851705f2158c1a84ac191022b0443486ad10da12545644acb87d61232564c6ab158f21f4562c65315871e8436687b513c12b0635687450d5621f23a2c74513af275c3bd47458c9a2a2c06982cd01260234039806f00ba145c28d85630ae615942b882c910a221d442e874506a210fc26a831107d60ddc22c4a8b92e6034c039805d00b21f442e08a8b0d561ab443e886d02aa194c3d286c50ee619ec23183eb091a138405a848f0022025c55fc37708c126ee32389ba957b26f428b4abb812202342b18573038a21424e7ca7705ae273a55cc00f0022143e287863c8e5b1f0415686cb8d961cb255bc6190c6d2ad60c8885095670c04558c5ed0a752a4e24d86828dfb10cc214885d10c20b5c4e7851a859b05ac1668a9310a90b3642c8aab10fa0b34361885504ba213412d88510dfa05ac5588865017e2abc06b80d5007a055442e843310d92ac616686c3155621f442a825d109a096c42886fd02d6107c210886d10ba055401e80db155f0274556c28104952aae4eb82cc9537159432744018bda14f2166c401059a2a6c132885502d62a72554c0af04952a9e2e08aa18d5a19d254ec0e506c1144e166887d10aa1dec3a988651542106c54e88610b82144c1f08463154b14fc33d4aa38d5a19f2550c2cd0802099454d4a9f8322150254ec4230836217453b8860953721540b58a9293cb0a4c4f243ab8b860b6428a42cd8802214442a877b0ea605ac16683ab15362184216885d0aea14542e08a8707d6092254dc3e5013a09221d5c6610cc629ac28a857510ba10b41d5886094d7024c0488a6a9533266c43a43ab87ca02741b0c53f04950b36200885102da1d4c40687cd01060b3442e842d086610e4430886d109a0b64168836107c611bc4a54361901a1f34041809f12950b3654b88650a26100442888550f1605ac43c880d0f9a024c04882d705aa0b344308429086221b4426803d1526198433186370bd602fc0aa80d90df61b343ad85a507fa00041d5849106c21afa549c53f04892a1e3558674880305ac048808d080221d4549887d0b122a1a54bc4210832217416b8860952b1b143dd86849527100443a816b01220234038805b0b0a06fc0cc81e10b0a266c4408093012201c403786530f421b343da82a905261a142f588590c6618dc337826e951b0a4c12b46b58f621ad23a2c093011a162c18a83508dab054c360c6d500d90d861b086c10e8914e60f781e9056110060b58539151a1002547c5ab0b4e0e041b04a8d90f22a3c330887d0c9e1e8436687b5151a2a462f68a38951f024404681bd038a063432f887d0c9e1e8436687810a7a17b4546c6a11101100629c8401151717044b98676951314f44cec99d0f0125ce42a853f8502216229cc16b012202342b18565038a2a1443e44018ef6145443c816b059214fc42e82d710c22a2443e86550f561b2438187a10d9a1e043ad871f059a2a2c2f585ed0be217bc44084010a820c04432841b0c8e213434b828d017720343e6808304ae02ec49e440182d62a3429c85ed110217bc2f5880d0f9a020c4b9869b0c8e123c43280c108012a36038806f05422154140867907d6092a545c53b0a7a0c0419582ff10ca105420d886d109a2a2c0aa80d8951720343e68083017625da544c091011a166c543c1c5150b) (ReplayFast.packedGroup 6 0x170405d886d0c8e123c2318093011a2bf4579899b0bd621d42b286510f421e8c3d586cd0d861b243c0877b0e0614ec28a82f905920d5420883f310ba02e406e809d0656035c4264afd90fa17042b186510f461b0c3bd851505920fcc3908a09959621324ffc263015e0992289c6a1152602ec20c8512847f215402e87d1047e18f41f982c105e1144e32386650b0216342cc806f1022144c208885514122ae4065451380e6204426bc31f058a18f205dc05d00b2135c05d84b90982123205dc4d710c2123c02e8059110202ec436848d08a2114c28989ff0122024c2e686350bd62bec2318afd0d9a1ed4149868895fb158c3b887a10c9e21f432184e102aa213442a8425141127fe57d85630b9a01c402d86710c421aac2dd85b710fa059c32781df0f4209c4366828d13fd2bee2e6809301222bcc2f586390d5621f457cc9b50d05144e43c888108c620343e680830a261a0c34385eb042e17cc2f6887512d621f432987a30f4a1b0c36287530ef61dcc270812f00da1b7c35986d315e6158c2bc858310e221741d582d7132629dc1f381f1021a015a579c093012218dc336863292d7024c04886ab0b0218da289c09301221ed43dc86cd0d861de43d0865310fa1aac28988710b1a274a289c5a30126024403980710a26158c2cc858110ba186416b896b0c69144e32185a307ee28c43328513152e146a4b5c5c10a29161e049808d062a161c210835489d7055427044e9832214f205dc88109ae2184247846309d213ac259886912d621f432186690cca2bcc43a88551412096c42688510176163443840bb83220a4c2b1859910ba0b5c1f087510f6e1c7c3b38781089214f42a083ad0bf20bf405d4af78f762bd63d3878495e7190c4f94af18f7e27441f04ac78b9a1862541c9d310e129a628285b692d72204358c48f158916c6038805b02be16c40f0452593fa216226bc48f00e601bc292888109aa13a426b8ac68a4b2184432848f08c625ac4368a690a4a18fc43e843f0ca6034c40687cd0f421e8c3d286cd0d861b143ad87530ee60fec1f083e3056a000435886b30dd6028408684e094d717742974a0585f22812292c06f00e625ac267845314d2123c231852492cf0394070809a8a4b18f4432806f10222a0c43e869f0a4a259c27e898710e21bf404d86c70cce038406746c78ac629aa292c86110ca01cc40887d110ea2bc4280850306460054292885d087a0c041fd875b0ec21b3436387510f0e0f8c04e809b01c2199c2b18595156a1502292c093012202342c983510a4a18e2578c87510c22194438895f10ba1664578495f86020b5c1fd895f07c12bc6049808d153a0b141608350953b024c0468073102201743e8832305ea0d42542c69f0ac615a4542866695072184432886d0c9a10ec21f86530c9a024c047808d1022016c3e887a10f461e9436686c30d8a1d6c3a9877b0ee60ff41fd83e307c2137427080b905f2027416482b50706054c04d835101ce25342b18af1002a14044388aab1506061c54e826295e321e440687cd0106140c00088710d622aac35985170da62bbe2e28056930f20443e88507130d25ae4308865091e118c047808d09d225ac26b887d0ca61e843d186cd0d861d6c3a983e3013a03a4576c73710992bae2b186370c72181c2ee88750aca21c2534c86109ae21f44b5848f08c621b4047808d0e422134074809d143729a4329472182aa194c27086fb94361e9226bc07300de135c275869f09a9135e37d866900e601bc31f84d508ea135a37dc86510c2123c23186fb09d6215412e825b109a214405f83fd0eb61d843b186cd0d8e1b243a887870e422bac33286410c7e21d4440819115192bae575885d0b1a25b44384aeb8ac6024c046858710ea06441f0854105920be41a746fb90ca123c039806f10da135431f869f0cca215412e825b109a214405f815507fa1d6c36686fb01b200f42cc885c95d321f4573c3fd136726cc3ad496b90c2118c2478855011e0234037881112d62b9c43e80cf04ba03ba573c0b910ca024c047808d00de20441fe875b0d9a1d443d083e10592033c07782590caa21442b1857715cb0d5c42e496b8172219404e896a95c71f9c3d04ae18aee195256fc09d048e215256ec35510b92b6e038806f15ab0a041504a93812602443008a818b9a18d253ec2cd14d628c428b87790d9a1e043bf863f0a22024c048808d00ba1f44352899b0c6e21d42f5853b05f20c0442e842d06a20bd4160863c8eff29ac166888114fa21b4219842910ba218416b89930ef21dfc36686c70eb61ed43ab83e108c6024c048808f0d5e18dc27b85eb091e1a2c12883fc94fb220453582cd0126024451885170ef21b343da86ab0c6e17ac5494a718bd618ca535c2cd10f229ac44085991502217428b87790d9a1e043a24a6b859a29ac2cc885d132629f44304a6b8ef21b342cc858110ba2b4c43a432986521664538869f14e22b54194842d10c20b340498091011a29ac28b87790efe1b3436387810eae0f94164835105f2266c31b88750bd614ea56ac56314e218fc352899b0cce21d42b48a85950a2142538c329085a2184440843310da126c538809301222b5256cc5eb0d0529c6049808d0f6a1eec36686c50ea21d7c5384a6f94de0fea56bc2f906a12b5634185eb159b1aac31b4abb88f61162194c32910b9))) (q (ReplayFast.packedGroup 6 0x2b62220c6a108812ace4e7887d090621b443484911506128c438813501260234579899b0bd6220434187bb0f4e1d7c3d283fb0c9e0be42b88adc9507273c43e848310da128c438813510d221d42b28ab315e617ac541886509222b2c42e8ae586022b6e1fd853b12f21d82565c093011a2044039835506ae0b7c1914a8395662bcc2f589cf10fa21d425188710aca04d405d8a8309b20be41d84a83939e21f443a84a310e21594241886d150621a2559c9cf10fa21d425188710aca120c436813510d2118c5658ab315b621943238a8295b7023c04684910caa1e8439087b715b321343ad83fd0172215405780e89597273c43e84a310e21594241886d10d21a845414ac794861a1a559cab310e92b0e5218682956b024c04885eb0bda18d42e688789567273c43e84a310e21594241886d10d202ec038806f14a2220434c869510aa186c56a8676939f04d405d86ab139e220431f86990cca1a5430d867715b621524e7c48310da21a424a867f0d5604d454c89f310ea1a0c3dd87a70f0a273c555c093012201c40398af3158e18e24e7c5630b36273a4f9c64113e52a6604980910bd618d44b585cd151721d42f688788e0f097c42844a3826a21a405d8093011e128c278887d0e0e2bcc4d786a10ac621b4541c88114a312544efcac30cad1c1e25187069357024c04689aa939f2ad429e44d98c8e102a251c5eb026a21a405d8093011e016402e85dd094618042ff84ff110221d4278887d135e21b426c848c9387163c51649af8d5a13e2278c5dd01260244355858d0c71136624a86830f761e9c3d2864f0ac615ac29682eb10b9128e2ee85eb10d2024c04884a30af2181c31c88810d561ab443e886d092a2be2251c07100e621d430c85dd0126024435086390b1a21f42c888510ac617ac196c6570f521e743c384e8826b02ec231832d09b213c409a886514a2105420e887d10c2217437084a310e11e0627e81810afe14c23acc6470d291c1e2ee8093012218d2370c571094f0b5c21bc75907c104d619684f110d202ec231813510fa10a421b843310c2213442e84a710e20b5c1f087510f6e1d6c3c086e11102129439b46e18c7e1a542f5860710ea0c04542853a894f0cb427884a390b2215421ac281135d04d6434832d09e2118c09a84a50946129c44087070869110632289de886b10d43ba809301222a4c31a85c10bba21c45558abc886b110421a885d0b6219543d4879d0f0e1b82371c6e300d911062f588610c9a0fdc4068093011a020c3e684410ca61e8c3d487750c0e1ecc3ce88750ea61e1c1f0853b0a7a0b2415a82f900020d4435c859d0f3e2144371818f00d91c1e241832c8dc317ac3038ab2880f0c041ff43b19386193a09ac32d10d220340418463080e220432987a30f4a1e843d987a70f6e1d4c3b487bb0eb6112c341868707f60ff410b83b1026a01b437087b10e0e273c2418860939f0f8c3a2c10b01e51c0e2bc852c880f0cb427880bb0ca61e843db875b07f61c0c21a840710b91c0e3d087b70eb62bb2203c3010e050cb643480bb00b20174436848d139e101c20d842f0862219442e887d09220cb444085b10caa1e843db875b07f60c043508703950621d43228694865b10c443e841b10ca10bc42e8463092227843dd87b50f4e1edc3af87a50ee20fec32b832d09b9101e436840701762134381887d085a106442e886509222a2c4408a990d562204049809110ea0c041fd87610ec61e743bb87870f7e2b2c57986350b9a1d1443c4acb95b2220254cc6ab0922024c048846312d616042f585ff0c7221e42e086730e6e1d743b187b30eee1da43c587bf0896169c34580f1038e0a34139885895171064432842d10ba1a7c31f8695150717ac04980910c0e21d418083fb0ec21e743c3853b0ac6159c5414a7b89221cda4e9c5dd12b11dd6049809115d51c0e3ba8881109a21b405d84630d421c0c3d4879d0f0e274c43284170c8e217420986950b620be42f5860714f5274e3d287a70ee6124427547038d42024c0488a8b0e06181c43a8a9b10e2163c4e94a8b90ba16c432a4775909a21b4231849509d61dd43bb87bf092a1bec3d387a515151bee231877309d5101e05c840711021bec24a841b0862219443e83fd0eb61d8c3db87770f421efc545c6830bd61c0e06e8af28df7101c44084950172118c42686fb10ca0ff43ad87b70ee213aa37dc41910fa213423187208da7287c2704407880e2162366c15509c21bec32b45b18ac615ac54c4407817201bc408840710ca033c248843115d1101e03788110836101c065809910aa0a0412582750b622562364c7770ee91b1600880ff157d1b0e1a7885c8d67055439b84e10fce1dc211fc59d10a103762b186548177037405d807300de11ec24184ce81bb037411f4513812602342b1857115c908fe05d807300de11ec24184d281bb12e405d886d0c8e123c231809301221a8454980dd12b218e431a85eb0c0e21d443c851310fa10642c68599047e19a2289c563101a1f34041864f0f421e8c3d286cd0d861b143c0877b0ee614f429d84dd09c20e8c0a981510322064c428806d0b3a164436f885d10e21acc19383cb0da62bbc28a40dd817612e43508a930b821774438851310fa1b24436848f08c6023c04680dd0e42213456580ee8d930b3454540dd89721774438851310fa) (q (ReplayFast.packedGroup 6 0x28d24b0c67b0c4a19e2152c45b08b2081c08e898500c90a8e152807b0545216614d84af0d0d1e1654a87848faf122c24480648f93121452b479d88ca1d7e24a87208c4f1594328861f93821502260c98b004e14c2201c6a50c861d7c260807500ee1f2440e84d708062b5433c89590bca251c09485dd0f92002c0c3824a8807130440e86430d4a1a5c201861b12b20a0441044038d4a190c34b8403098220743eb84d70c021d7c42c86990972187c03b800d0016269c2ee850e89af166c56044c18c8621643af86a513ba1a943af87d70c862164260898109ae183c10d875909721e744d786270c6a158c3f088b1128e0a2433c8a5d08c6258446449cd864e13724d7c58d11a1135e3af864310b2135c040417582ea14ba4d3c9590c720a1c11d49618ce6178c2468129049605ac4b087a785ae231a26bc6a50c86132c0a3885908061f5c26b44c18c8621643af86a507ee130434c869513f6293c30780810286051c22d8461082611fc3d344038c8621643af86a50c0e11044f985810d2e132c201855f131b00dc50e495f8c1e0a7434b4859899225f23ebc6430842284a3d3c2c306ed1e962c685348ef707fc145461f8c3e1dea3cec6310c6e1e1e2f183da8c4f189c3bdc3db072e19d23afc8590d4a0fdc07086790502215226bc4d708251b7e3d786de8eb70afc1bb47558a761f5c28a46ed8046049c4a340c1865221f443880e1026a02ec049808d08c611d423d886d10c2030443a86ed0ac615c442e844115e622042f5849b0d061eec3d387550ebe29bc1f046ed865221f409a847510ea038423d886107ee024c0468463086e1bb416482d7087e21742c183568ea7110444046ed90ea038409a847b10c20ca423a886d10fa118c32784370f461e943d082d705a21ecc3d387b70ea61dcc3ad83e30dda126c3bd88808ddb034c40687cd07f6137427083a3021a0c2439c87b10dda02823bdc0bb08810306070813508f62184194887d10e2203404187cd08c615943bd8a9b086e1ea43d082d10f3a1edc060477b81c20be409a847b06520fdc23a846310fa21b44af843b10e2159443080930122023454d84370f461ea416482d90f661e741a8877b0f0e263444086a11526167416688510a2e170431a85eb09d1263643e887115361e943d3877306060c1424d84dd064a203404187cd079a25443a3496187c2273428c495f90e221842b2880d01061f3454d84370f521e8416482d10f3a1edc34f80c18f0e1d6c4d2854101820ffa194c32910ea038427886ab10e2257c31f8a9312c22a1453e495f826a11ec43084f110e21aac070847510da0ca443a846311022aac24d859912be21724b0c13508f62184278887101c20ca443a84630c7e269c2b1859910ba0b5c4b08ad28f6b18fc35286648e0f166456546c38f6e1ed44f4469f8126023417c83010d850ca6194864101761c1c34f86c68e0f0ca4383886d01c21604440849b15f51c1e1948581012602442ff8706929b1e9c3aa47078d5e18da363c6110d290ca62c083290c82269a194c64101c20fdc09a8093011a1f4402e898d0a0e13f443886c708ea11ec17a8329129a199c55f8a7d06a22994383843c929b19c43308ade8d8f263427e88710d8e03823bec7a70ef91e663db89e481c32194070887d0c8618f443280bb01c221f409a89af0f322a0c05d813510ca038443e8643135e104c50488750f32108442e847b10c21f444088463129a13fc04c809510e2118454b85670b5e29844c9816b10aa038443e87990126024412582490ce2198c31c4a838c86104c212806f102201cc02e8a82941301cc02e89870a0a28224d7c86501c221f43cc84210c8620440398ab3058a26ba559c0e110fa2194321863c935f2b6418f46ff8f4e1bfa3ccc0e110fa1aac3cc47bd95661ef23ccc0bb10ca038443e8643081e102c334866515b201bc40887990196097442a4799902201cc0088599063d1bee20b86fa8e3f17b427440e190ca0384440813500e201bc38f863b0c9221d432987a50f4e1eec1548293152221e42e686850bd6215442c85b708aa27f238fc13508ea21b443280e1110202ec56e841301720a4c4d78537101a020c039805d0ca61e943d087a70f6e1eec38f868504ae17ac10a818d0f32158442c85a30d8a261a4d7c0e1110202ec56e8413052601c403787d1102221d457686710552194c3d287a70f762a4443c863d10b2253406389ae95db21d44408aab156a158c575c9c90c9d1c8e397872295bb038456c888115ba17ac574c293136d2b7657985630c9e1ea43d2879d0f4e1e1c3dd856310ea0be44088073152221e431e850b0a820c7c11fc191047d2b6631e8abf8a8a15345794ab392f214ea070c135017601cc02e84630c8e11ec3508a930eea1104430875910ea17ac32787a90f3a1e1c29d853d05f2102c2098a09031a0244046806f1022032c0c8842301c2214442e81c30dc216444384a83819628260088099157d16d62da8276939f0a4c44049af80de2044065809904e1128e0aa84e6826b02ec049808f00b2017409a84a3135e123237dc649127d128e2518871139e21f4241886d026a21a405d87d100ba2a0c220888115661254432864908160c6418a82f107e6144c32787a50f4e1bec5044ab3939e21f4241886d10d204d4047808d09222acc2b1864f0f4a1e843d387b70df6) (ReplayFast.packedGroup 6 0x2ec27d4b4d89060fc227cc08f012613e2513c4fd144d24fe20e893e96132c2449d4b4b82aa0aba5a4c3ef168f0afc5a2c38f05e12d0e59e83f49683105c1f747bd88f60fc217fc5f705fe1ef451b4b3f967e11622e5c5cb0a5929ae2bc84fd14d52cfe0a2845e967b046c04b80b2861b00f419c830d0675289e2be8a269677174c33d4b3985f20ce259bc5d30a652cbe2b185730ada15dc45e88bf165e22ca59ac38d07b52cce42a8009001a002c3b64b3189d6225a597c4fd14592cb600587629657002c3cf40d78ca6210a028c5ed1255006600d801900a2035a594c2eb0a69280e2568a02964f19e433b85e912b92c960aa8882964724ec57e83e105a21ad2590c583144d2c7e36f893b15fa286c04f8a7f059e1ad258ec49b07f92c6e2f6891a9633058c0ef4b178f2a171a58ac423062a1042589c085011206d2588c20f042a06ba167c2cf07c12c3e2788870961b190c4f84b0b8a1a074c2dc4b0982a20ab256cc46f15b12c1e0068009006d2c1627f85d70a652c0e01e833a854b19e415286749603251433b4aff877a1d6a418c46910612bf6237846d0d6d28162368a0495f715d44c94af388ca25b2577c5c700ae1e52186c2b506192bb6439883b0d812b7e2bb88e295bb063c49e4ad982a6138254fc5ed158528161e584dc93db194c50287a092b704ac24648fd8dde1c22434c5790aad21264f687a0908b022c04384e49083173433a473590d20034004800b0e51000616e80010e6920f64c282c7073a0e6c33a430980620ea4184883980021cea41ac46d10630b641f0482d9172124445b43a789c20e9c23686c0905320a4416890b094a23fa416c495093623f2414c91f1212124448a4825839e16ea410c1dd12b520761a183490c6520664938573115d20564c0806505da14ca408c223044e05a2407c1dd128a16e2404c9450b6d1f3e2c7852c8b7f01fc1de85bf0f9e077a402c5830aad200601c803508211ff60a281008ff31bf443844d1915e2a7c49644cd89a201f426647f58c4218942db47f18a0e155a024c08d00911fb61f883ef01621d6c3f4c10108bd1f960fa85b88fab003c3ea47e180c204023ecc039006e15823e2c15f0f891f5605487d18492091c10181868f9f16dc0fd85be8f8f055415847c583ee06123dbc16d0a2d1ece1948a86802b1fb400a47b18fd21f123d7c7f50f6d1e7e40287b28f2f20243d8478f90021eba3bbc7e50f3d1db63ee87968ed71f543c747698ffa1dda3b3c7f90ed91d8e3ec876a8e9b1f843b447298fe21d9a040c7d10ec500ce3e7874c8043008401940298f8e00a200bc0170e5101260108048808b008402240478042011a01fc085007d01060428040807f00ac01f404180560102006c00d0101002e0058080801300240404015905a00523e2c82900291ede41a80148f67211400a47b1909200523d7c84100291e7e41280148f2f207400a478f902a00523bbc83d00291db641c80148ed7206400a4769904200523b3c83100291d8e40880148e9b203c00a407780ee005203ac075002900e601c8014806f00dc00a403380660052014c02900291ca63e2801480f301e400a4035806a005202bc72900ad000639480008de71ca4379406d8eda01b235ec76d0d791d0e3b6874c8db31e5c36c46bf8f2e1afa35dc7970d751ae63cf86b88e1f1e7c38746f78f3e1bda377c79f0ddd1b463cf86d08e631ec43c7472f8f621d0a38cc7b10e311c5e3d787168deb1ebc37a470b8f661da2382c7b70ecd1b9e397870485771ddc15d41198eee0462372c7770ed51b763bb876285771cc415d41198e160462036c6e700d91b66372806c80af1b7402b46d78dae015a35fc6d900ad000635f80008d7b1af400046bb8d76000235cc6b90001298e2b38a6292ef00bc4bb4a958ca62472549c4ff15291c1e2168706946b097c51a49f78c8a27da3bac6a10ee90676284819c818700b40614233811208ca0abc08702ad05be00e816e832b00bc0ca430780620c1a186c03106190c2e018830a861300c418442dd803e0b7216dc01f05b500fe00c803e879f022c1e743cd81160f32020c0190081028600d80a08f0f024c3c34a558d422a4a013c02714a9294e0138a52935b19244d6432380720c8a18ec03906390c8601c8320863f00e418f42f3804e0bca024c03300910f6e04983da8167008c05940b5804602d205bc023016d08ee048823a808b00cc022415b811e056a023c033008d0f0e01c83c2819700d406540cf806a033a066c0350199069601b81a4833f00dc0cf40d1806a0342177c02705dd062e012818a82b3023c0ac41a3806e068a0d3c037034d068601b81a085eb009c17a42f1804e0bc217bc02705ed06260128188830f00940c34185804a06123adc38f0eb5297e0138a5e95ab05bc28b4ad382aa0ab2565c37108b12afe31883b90c712ace02180ee8637192418d4a278c92289a555c6490c791e2e3d9878a952f0ba429a4a958baa16dc1c7852c950b05141384a8383aa09ba36fc6df00d929be0fd81e094c3191c25c869885370a6c25086868db7015c3b686da935f26bc20546b58d6a000252bc1db04dd293e3a487338f621cca51ac59f087219aa50ec1e104dd284e0fb826e941317b434149e5892a2b0a4eec1dd04dd26be2478682934f0f241a7498b85d214b24adc27704de04744ad49818bc2)))) (q (q (ReplayFast.packedGroup 6 0x153c049809100e201cc3558403156d153e0c48755065201cc02e85050a0e1604166899b12d60ddc51888810bd61dfc28b88650ef2107c4e2886d14e61a0a0c4c5110eaa01742a7842d10ba26ac2b3818910e9153e2b185110eaa024c046805d13e6062443a856710ba108454e41898ac614443aa863b01220234284896b0a9e15345328851031219840e14a9d953a0b141a84b1d8b66116254cc42d13560fd24f9c2c105e913d631d8093011e01c4037807300ba123c5a984f510ca21b4205840f092a29cc162873506ee116c286809901011d563558754935f03fc22f47558c7619942c688710c761994194805d0b3221744d583ef10c20b5c58e888113e621d431d86650b3221742b183290cea2a642e087550a2a0be4180877910ca27144d74b1d8c7619942b1832900ba27cc2c6859910ea21c442e89ab07de218416b86750806170430d88650a2a1a543bc848f16d526ae16082f08cc7285c3ae418980b6135c0c48662926b24d443a89ab0af22f524d5c9ab10ba24d443a80930122017432987a30f42285c4e28b1d09fa141c43880c105e22d4c1f7868310c217ac5e98a76963b194c3d089c5163a03045a989e094e329c43414b1d8bba2c7432987a3139601c40378073166614bc29682c90172023c046817b17b221841f2809d01d202fc4264bd985ca020405483f10f7a04d258ec65300e201bc03987a10fce0ff45c58b1d16a61cd423a886c97af11ec09a455f8c76157a4d5c9ab17ab03045a98ac497a717043194b538126023c247849b09ea21b2076c0ed01de025406849ab926a21d4049808d0afa26ac1aa835710c20be416489b30126023c1fd848f093621b427a846313cb27641f04935812602344f28b530f421f9c49a8b6b10ba0fec17c858f06a92dae3f38a6c926b030449a4b5387ee193c29b8093011a01cc2b1856b16d621724f2c49b10da01bc0388073094a1cd4047848f012611d427a4935817621b424d8871017621b454d87a10fce1e8c4e583f70cfe01cc03784d5126a21345e9869e81771ab405d493590e22a6c3d087e70f46272c33f83f700de01cc43684d50d3e0fc45a980d315361e8c50b856500e201bc03985150b8202f439a805b00ba19ec22d893505022cf205eca9b0f421f9c4e28565101a020c3e68b37171627941fd8217017a24f234fc07100de01cc43083fb0d3e0b2452f83e108ca116439a4bd390aa2f4605783f096d70d545b58356979f0a0413746118c8a18425a2c93916892f3646c871f11a92f2e0ee85bc97870924122812717852f261228bc784fa09fc0324bc58a060924122852f0a62049c1ce8bc3840e01925e0c63b0b712efe1388277025607e403246e588961b943df4bbd8a0614ca5ddc39f025601925dcc649062a26b4590855f0fe2031c2848036890f2ed424387c9128e2ede1418676976b19e433a8285128d2ece4a282890cf12ec61ec842709e5299e26d8a668a3b007c00e851c8baf175c22d4baf909a002c00680090ed5198e048808d037e198c0de4995856a0fea001c00313292db60018b6c96af000c5ab45d580061752580c003160128ee0018a3a854b000c1524b2780062c9a583c003160d20560018814901f000c40748218006208203bc00300ed2026001880880eb000c03a4035800600d203cc00300f100de00180369003000c4004039800600e23ecc0030fb11f5e00187d69303000c4c047c980061f2252ec00314b929660018a58928f000c4a3495d800625721c9c0030725263e001898e80cb000c0324945800625125d6c39d05e12eae2528682975310bc0744ba7871e0dd25d2c11d0201271e24a89c6974707dc0ef4ba1823e040a5cfc2470496096c0c34b9d8c9215825cdc49b09b92e663518674962314142ff855a95bb2c0c5ca8b1115b92e5e2c18350972b1edc4a54add95ba24ec0d781ed0d6d2c460c78b110a792c0e0b6894a81ab02fc06a4a3d947a0f92308c6110d2d001e01e8b03000e0cda5c9c49107f52e4618f8412971f08c40b681ae971b17b43424b8b894a0ff25c4c1510d812cde2528686825f04bc09886868d3b1a743108698879f13fc59b40238b9a18ca003c3a3079d001627383a50799000e0018005000e008a3eec0bf04ad009616883e080471d343ee8023004a2ab25c3c6ab13e52e16323863c83d307a41554b8388360fca571c2290551283e50782ac827b04f4068438585a21ae2199c5f30dbd0b5616a838506651c9e3298ae307fd1afe2c8853482231afc393410f855e043c155410d97060ab4088810d07c52e0e08b8b8182260f8a5bfc6b7026e24ea5bec1db0b711e663cc87a096f7052c0a2827296f30554533c2ad0e57299c3954425884a097c3344b7781de03ac09e815896eb01fc1504b7385b20b444a545d7877a117a2eac5d70baa01925b8c27904952dbe2cc8356927b0c0c182893c96db0a1c1448064932b19dc33a82870512265251dc6770cea14bc0958a3a96d70af41914b69823e09d25b3c27103f209da5b2c211039529be1388275044229ba5b1c1810a5d2d86436800b00121eba5afc14101952d761d7813912750bee17d83fe96b715cc3284b5985ce2d025abc00b001a00d25aac4a9146d2d4e16483ee96a30bb43814b4f8116021419d885a8e831ab433c44fb867e0af417844f988e20fc2258c741096102ee27c808f0126) (q (ReplayFast.packedGroup 6 0x8c43e851f011e21d432987a10fce017405e89f301260234432843b0b062b5c1fd41a1811e21d44c3802310fa02e40638ae710c90596047887500ba147c05e89f30046024c04680d3087e111418a8b96811f147c06081a1110206f416a886d0a3e21c4011887d0aca02f443082ab0c9e1eb436587ab0d9228543d18a1702ca023c40680830f9a145453b851705b20b4442e8423109a2b640aa83df0e41068628f8871004621f42b280bd10c20aac327816505aa21b43d686cb0f561b2450a87a3142e023c40680830f9a2b640d0885d084621340aa872108da0e9c28a851705a20f7e1ef853901b61b5c3688b9500810e9e011887d0556023c28f80c110e2159405e88610c9e1e844e2816505aa21b43d586c915b2068442e8423109a05543d686cb101a020c3e685c10cf609e415682b1052a0a5c0f683a683430b54436851f10e2008c43e8565017a2184155864f0f561b243d18a1702ca020c3e6899314ee281416681f103410b5628f8871004621f42b280bd10c20aac32787a3142e023c060841d10ba2a9c53b42ab8a3e21c4011887d0aca02f443080c100e201bc039864f0f46285c155885d14ee170433d853f16650aae011887d017a147c43885650c9e1ea44bc805d13e6024c046823f86ae0d3c17c823f0a810596247808f0a3e21c4011887d0aca14dc05e88610c7601cc32787a3142e059442e899314ee170420f840b05560b5220fc2c5063d0b560478537017a147c438802300e60b34222850d0a16197c04042ab8a3e030455041658a3e21c4011887d0aca02f4430864f0f5225e43d18a17064a107c0b2851505a20b5415585eb0a3e123c060863b09ea2204350869485571ea44bc832505aa0ecc3d686cb091e023c1fb851f10e2008c43e856501822034041807100de1f34039841d059a21b435a86b90e720c1c2a082150dc6125c15587350b5e116216ac08f07ee147c438802310fa159440687cd05a9059620f851f10e2008c43e8565017a218432787ad0d961ea44bc87a31396123c047863b101a020c3e685c103e2059429d853d05f20ebc2058423083a213443682ab03262c7a0b2c51f10e2008c43e85650c9e1eb43658165011d107e28f802310fa21c42b28abd017a21844df82d1064a193c3d686cb0f5225e404783f7101a1f340b282d58a760ebc41c83068557147c060867b04f204e409882ac837b17044a941658a3e03042e0816509ea254c44041658a3e03042e0867b04f2108c20e884d10da254c440868115a5023e28f8871004621f42b280bd10c2203404187cd10ca193c3d187a90f42285c4e5873f12f21f9c4d2808f10ba264c53b82d7060229b40f883e107ca14ec2a083ff05aa045410a8b7e811f01cc29b81650a3e02f402e89f3012602341a8808f069d05961628322811f147c0608165011e17044b9867a8343015c2d18b16831307b4155408f8a3e21c4011887d0aca02f4430864f0f46285c038806f00e6145428b82d905a22ccc28f8871059a05ac011887d0aca02f4430864f0f5a1b2c3d189cb101a020c3e6808f10a22c0c52a89cf0219023e28f8871004621f42b280bd10ca193c3d489790f421f9c4d289490182024c048808f011a020c3e681bd04b2213421f8737017e123c27b86a3110212bc4bb8a8c82cb14dc03881650b3a068205ec51f018201c4037807303120b0405e83f1084e143420f442790f2109c43286af0a3e21c4011887d00ba06244d580bd012602341aa831510ea159417c899d0a3e21c4011887d0aca024c0488ab10a7622042f586a10c6d1abe21388650a3e030405e83f100ba06244d5802310fa18ec2b1833f1342102c04a89bd017a0624164851f10e2030403780730a2a170433a867b12a6215435684d305021fb2213c0bd03120b24011887d0a3e21c4060893511021dd44a985c114e902f602e851f031226ac164802310fa21c41a48427082e21b443280bd059a26fc32987a30f42285c4e2851b0b821abc3ba88808d5f024c048849b14e102f6011887d00ba147c0c489ab082e2194217884d084e21b41a482c910e20304049809100e201bc039850510ea2a6c2b287a3142e14542e08a551102135424d80bd0e6a2c74319461b8b9a2a820c4c51f01820fd443883ef0dfa1434285808100e601c403781888a3f13f427f851f0126024403880730bba18cc31c86a10c31147e35787bb004621f427e887509fe21e404980910ac6147c32787a912f2163c42e861b01c20c0429d8ab10bd6220435086348c37017403984ff0a020ddc33a89530d5a22044368a730c361a0a357c02310fa284406e8a11004621f432784fd09fe008c43e8093012201c403987750bba29e2330c0ff04e9197e31d8423018e2e4230dc4fd09fe2a2a2d6c48f13bd153e3a483cc80472c3c3aa832900e201bc039805d0a22008c54c87f90a1a142c20fc081031302a459940238a9e14443aa8093011a017443089f30046217421085991539008e0c4875500460b3453e899310ca1de44e287890f661d5420f886d10f2153c43a83290b82100c44085ed0d0616941ac8a728047008c3aa865f0126024454080230eaa197c194861b0ce9008e2a7887503121d5404980910cc2219453e8301004617ac30085ad15b6220431c849b0d5e21b2011c0930122008a330c093012219840118093012216b435586388cc3) (ReplayFast.packedGroup 6 0x261e0118bc8890f008c243498180462ed24b9c0231789000e011800292d7008c5b645d5804617524aec0231601251e0118a3a854b008c152494580462c9a40ac0231029203e011880e9043008c410480980462022005c023001500260118008801b008c00647d780461f5a49ec02313011f2601187c88ddb008c376493580462972440c02314b121f6011894690f3008c4ae439380460e4a43ac023131d01160118044808f008c02343c380460f0a032c02300c921c6011894490db09d413781431741219601180590012003400580390ab521862b2851490bb17342dd447d804611f423c806490ab04941f848518d522982426c5010a061e7a102c02316da19dc102824a9073008c0068b2a901b008c0c08b630a620e745e147f9832224623f6c023178d1f6601189450b711f3e011800d16591f3623089bb08b2047c0a047b7812a032a3d9c14b15091e1623c845e8eff16f42db822303bd1de6011800b001200343a647758b6e16ec28687558442077a3a9c023176619d239cc1910ade1502161c3bb05860dd236ac02306d6019423b80f508b505060a086d4826717b446040f3889e112409980f28e0f08d431a4705876a2cd22fdc5ed06ad0eb64e287050d0e1a0c2248217075a17ea37ec49109b91b5604c81008d5f008c0048b568d3f0d4c1aa839505e9089e1138059804601622afc023023601922adc55f0ab5197e00e8b028c3f00c449e45bf8ad62b922d8c7fb15d916be2ef8b50861315a43db42b985720c2229fc3c50b7d147e3238a2889e300c45ae443b8a1a2f2a20ac41516990d8610f8b1885570eec155407382be2e8a038c09916bd01be011800b001200343b4405d80460024006800b0fb1016e011898c80b3002c583402380e601c40378b3300b621f402e802310c2194c3d189cb0a7e0b241f083e508c602741b0805910e214ac552405b80b22c3a011c05910e2016c42e82eb0a3e0164438805b10ba008c3e740e18c0e289a02ec05910e2016c2c7885c80b7147c02d82c900b221c4278887d00ba22044a985b108c62f5c21b886080bb016443884f10a3e0c942d78aa510fa01740708bd707ee10ea2d7c07100de01cc599443b887624d22c3c1510da9153650f8b9a80b7016c29fc05910e2008c28f852c80b70164438805b0b1a21f202dc05910e215e402d886510ea0c042b1805910e2164442886570322187a047c9790a81016e28f805910e2163443e857910ea164442883f701c2158c42a8191011e191c44086570f5225e4200887900b221c4011853302f601c402d853d0bd616e40ef82811675149600780b28a3f01645264513883602ca213c6450c790b362bc8558811b05740cf4059811a0164440863f011d08fe12f8a18811b016444086a1011904460af818681830a0433d4093822209ea048c1dd0b71023643e805911021dd443e808d10ea0164440899b0b06217404880930c0e18d42e08a550a22030432a87a3142e145453b85170592218416683ee811b01644408a550a220304049808d0c9e1e8c3d48a1712f2109c42e86750b82145428b82c9059a08fa213c0591102295432787a3142e144406086750b82145453b82c9084e218227ac2ad05620834119442787de1fe41fa43df8c8a181c52443a783da07cc15841bd87160e1c273408183d608ca02cc08110a201641ab8875037a21f43cc8b5a86af0a4c2b4819106531e1429e41bd80b202044288293037a0174436857510ba161c5c388650872126c4268689038702fc3dd899107f906f602c8293012602444b585810d562e1c2ff8639059a1704519868480b3020442885eb00b21eec5088b5b10fa06f44b58874837b1aac55a405980b221d402e886d13d2070c432405980de01c4039805d10da0b5439a85eb0cfe0aa401185ed10f217342db85b906e6016429288548103024c04881bd0bd6020443e859b1599020602e886d0ca61e844e289e9037a17ac32987a1138a219407081c310ea17b443c806f00e201cc02e886d05aa1cd401185cd0b6e16e41b98059148e116a02cc06f00b2020400781dd02010206038805b010203fc0ef42d5892a2782155c2c3063d070e0118aaa837b06f4574887c837b0a4c34287bb037a215435584d6837b26444a6859b065219fc288805d10da01bc03986430c82219426a8875093606f42b3885d0e0e1cdc34f8439109906f632088750c86219457a8093012202343b7853b0a7a217417c818d06aa19740e141a1949608ca0b2c4a514d904d63f389c5140502f60bd824a81770a542fc8684811f008c31e405d8d5a0172041c37308b1017602e89730cf1017623a81348047059405d80bd10c2147c43881bd10ba0b5c0d0802310fa01744f981650a26023c43a850510f2030440680830f9a21b432b87a30f421eac50b89c50d920eac28a85c10b8a254c4408ad90d0e1a0c53f8295052e0cca0dec165011e21d402e851f017a27cc049808d06ae15141a741a182ca023c43a851f0182123c27a875282cb0174039808f10ea141428383770a3e03040d0886d02ca123c53987528343023c43a85050a3e21c4166805d017a27cc430802310fa024c048808d13b621740d08abd0ac60d442a686ad0c6d068628f80c1154d05960b2884d0a3e023c43a8505034221c416680bd10c2008c43e863b0ca61e8c50b81bd162a21742b88992837b))) (q (ReplayFast.packedGroup 6 0x158c2d982df0b322db22d9cb2b16d6123c1468b470a96117c2f583c514e209b400685bd0eee1fa431d850500de1a2c3dd8af50ede2d442a2453f88ba2cac1538345014e2dac17180ed0d1a1a4c26284b51272152c4a08b47069227cc146876a814f117415382e301da08a4110853f0a9603fc1b58b4704ea0d241f880a714050d1622e8b2b054e0b8c076828d0592020c4b88a4b08b6116403b876700f207541348b4706920d142d987e10b3220e44a189d70ea9250e5d8876a8fc31e5c03b8079051a158c2f5859915d620e22d9c0ed05c60a9c4b8808308b609a452581d508b20b242b189550c7616cc34a875512de1ea432a89fb0f3d1d562b1851902d629522a5c5bb04da117a29fc229127201da153c54b0fc20b940768b2b05c6148458182a70a7e0a342b18755104b16343f4c00916d91d5659582e30a96148458180ed054e14fc3468693096a16e44a081df03ea18d2153cb0308b61fa4080805f0eaa16e430082a68fc30b8c2a58521160603b4412814b0a7e00343f0482585c6152c29080ed01061f862c787e08fd32b2c00447e196be2094177454b8a962cac15380ed05c61f84595854b12860034004828d07761a4c34684b512821fa41a4876b13e716643cf476b801a2d8400485630c9e1eb43658635045a2ccc5e88b4b0ed51fa65a28ad705e10eee22c845b168e13cc1dd454b81da0b8c3f08b2b0452152c5a28349068a0fc4279845b147a0a8a3f0ca5f0fd2152c3f084590a7e0f144f98ad780c61dd23f0ca5f0fc2117a412c0630efd152e11488250ee90b8e076854b0a522d5c59682e30cea19ec141828500ca0e3c56b868d05512db63cb848f158e1e7a5aec971166b2cd422c42e380fe088410d875b135e117c03b826901f20b8c5ae4b6b80120ef44d745bf8f2e00543c787770b7e1da25b1c8d3179a226a5afc38f057e0bba0d2c38f057e0692596cb2d05452d7610480648fa724cc49788e9120e24ac5c6830115ee2ac200cc0190fa52cb6596869316ae131425a89410d1a29e41504b5780fa1d6c3f44b2d88b611640a18b750eb5152e2a58b2c964f2c9c3dd4b518832200259ac75b057e01e2596c45d16562a6433a84f30f7a0d245a38b2d08b104ce09988be963b09641234941868a0e541ed445d963a117232cc6590c79117652f87e9166a0a9c52f87e912821f845a8845c8fc3003400487e105e92d4e5d2867a96a31a3433a4b3594be2cd422c44f3812e13ca59ac21b0452175c31a8b2d8d1a0a8a58fc41109a9175e1a2839505ed075e4df8b1881db03b4595800b0bae075c2a5c54b1531075e07681d71656002c1108229163e140c17582ed0b721d6c22c800b0546086c114868d096a0f6c31a4b2b8296050c22d4b1f8bae2c7a593c77d0a312c7e03d81d7001e2c7c1a483f109e62a6258fc07b0026003c178806102022a622ebc50d1605075e07680130bae2c7c281852903ae002c07e814b08ba1d6c1b581a483af08940eb8168963f175c58eca5f0cf609a422f4b19914e24844918b8d15ee1c7a4ffcb5b115d175e4ff858f0bad2c5e32b88d6960708a411085b88baf004c17a8a5f00c2175a51ec21b04521a3431a49ff80260bbc030838f0baf175c3f4c14b028611722ebc00f0fd113ce08d810081db03b426cc07f00fa0a821ddc34907e10c8651e864e834b163c17740ed80fe175c13680ed0a0614a42c88579034903b600980ed0b320bc41c78b1681db0c840768b0e80a30144497434b924617b449040ed8bae03e403e8013098a25041b183bb076a0bc41a4834b0b3a136407686a909e503b6032815907e227fc0768b3d02ee261a190cb19161e163c262860d16060c8258cca5f162f25045874b15937e249a587c07f00fa0aa2583c9190936240a0d2c1a502d12c0e294850300fe004c31e845908b619241b1826d05de05a42cb81a49603241c24d891c8a9315240b44aed8c9618f256dc2450496096405a4ad788ba152e134867a864314a4281801305de0e3c1ca845d078e09b4190854b02d12b361428064956f19242084ab580ca0dac4044aa7844a0aa2544c56515112a9627e8411081e0f0420f4aa1831e17c429e4a73801629ca54eca290cf12a662eb875b08bd2a2e2eb845f0eb60fd2542c41b17a109360be824c950702bc5c14a818b062ee253ec6a1148d1c7607e806e89eb1c7427a4a3f8c0e28fa53ac319007129c65388a7494f3086c31a47418cea28a43a04a7582960f141148a73801200343cb4a71878a052c114800a94cb07a411881b4840318dc317820104751c3e38786d68a8b0034004800b00290176432805d0a8a104a36ac5090a0e00d225bc4b70da9296630282370c65059e2dd85b702ce077a199c5f5066516fe2f685be8ce719cc52c4a618156091a52ec2810182296612380ab10f929563168625041129362328a1a9497116c22c80f906d60192524c2831505291e49a8a29146528ee21685990f6928ce33b8675091225aa518c6790cea28a62f1896a83b307640054a2784ea050c0814a1f8cf628661428a03850601924e7c6790cea0a1449e49bd8d4226ee4d2893505061f5a4d2c6a11301121e12289ff049507be3568486831307cc0c441e983de07a24d0c10300ca050c4cec28303a209ba4cdc6030c0a00224c7c98f114e15b4490498f8aca15cc454402380462eea4c6c023177d) (q (ReplayFast.packedGroup 6 0x11c43f0453f924a17ec4564471891e0b2423842ff85821314053818b08a621e4013843b05e6131c10581e308ea115c24784630ac60b842bc853f1006210c43d891d11f224cc49588e9076e0bfc3df86c9140a2b645c484e08a7f15e401382c1014e062c229887908760bcc263848f0ac61cf426280a70316114c43c802708760bcc46c84c78506260a21dc4c5031621e422b82c1004e114c1cd8463014e10ea262c18b08ea21e401384c5098e1a844a0800d0c1e1c1a21dc48f0592158c21d82f70b062d9c46b84718c9e1e844e283b7086e23ea21dc48f0ac60b842bc8b6708750b0601382c10026062c228894f08e21dfc0fc87f50ced11c60ea887888af11ec0c540278316114c1cd80a7131a009a179c4bf098600320c5ca8703160afc22c818b057e0044179845f167e2d4a21dc43b0f422c5a21dc9c50fce0edc475890914da24b21dbc70f0d050bce4d280c10ac6230c24789df1189068e00681a304550b961db83c50c69062e5438549014e009c0c5847105e60b9429f42f38876115c179453f8a7e16d44d7876c8b6b115c2da453f8a7e0e3c50c45498316009c05389dd004e0b94053827101fe1db229fc45f04d616f2238c2e50316009c52581d508b603f422c8371014e09bc4b882030eda143441088110015065e0cb822a831711c40c5895305ca158c24788c5118604cc5614471804e11c4053899d08b2116c1c780f900c911c60c580270ac62d742478aff135e1e7c3b4878f134a2a7c3cb418b831615e42c1858508e113e6141867a8317009c17285790b0616145a382f1153226bc031818b0eda142433d863d04d6152225ac7990c9d0bce0ee827685cb009c05382f305ca0e6c1f6847d08531fb4509834488330a4c58c42f3896a0b92072c24b01ca0912172c0c1004d075e2df879e834b0a4c3e94027804e16040d2802705e619640eb859905ca2d1c0308063073610a420c865b08b2117c59f87fd09aa003c55c807f0c06077c2dd44298a7e0fc20d2c02705e610a427c8659034a16645a3853e8eab01f427941d7814e009c17986590c7e166417286a50d3a2d1c03087850d2e131c262860f03ad0bce01386590b320bca32cc58d004d03b6125824504ba02d2013c0ed0cb211ec013465981da15e446b89530eaa03b42b185910cb11d56076857901da254c33a867b0b1e09e429485210ac6188435687f50b722d7c0fc8815023a049c22d87bd11ae195c3d087ad0fce1b2c46388cf11a623643aa841b110a0a4c5694755891e29b4465473d91a62a7c46a470f91aa17b4469468d813200d232cc65113822d8a2d9cb01126513b6481873711210eee4bc87388773098c073434991ea23b453688da867f2114435416f8e1e05ba08ac321022a10da04ac095006909b613287d0844716dc11185bc82d305c40b441d9877e1d6a076c56301da09b44a981d90e7a16740308063071e0bcc1dd845f0a7e2cfc33d87fd0f7a210413c899b09da059c03f84d50836236446b88cf110a193c0aa8293141d07660768471067e0d2413689530ac6210433d86210d5a0ee417387bd12d6049c1458b0b03f21f6431d81d9118a152e149854a877309b417a8a5f00c2018c22c845f167e16dc0b387fd013218ec03f8b1e83b3104404a880081f714340ec85b881eb03d407d83b900c914fe22c80ef08bd11c65a385a10bfe29a21dccb0b00e904f654c87bd01df051427940ed84da03b424783b90ac623644f087bb14222c5a075c0ef0faa04f407540ed88b203b452f43bb968e0bc41cd84588773254c136c47b14a5075e0048100834b11c452940ed88b20eec03e875a814f075c2c680ed03ae1a3416080a70b6611c413681a5057a0afc1dc82a90cb214fa1dcc29d0eaa1fa44c483b9001916ce0eb80a70736166417b42e58b1a0b920ebc68d01da09b40d281d70a52029c43c828304362564154421b8442086c104426d85820afc2de8b03127209b4230814b0b651fa614e84c50019075e053847b0d1a0b0415f80ed014e21e40eb81d50b79075e07680a710f20e6c17b859d0b06175c34682bd057e0b240d282830eaa158c154828d0442086c104816b03ae1f864928933125e22b42fd892a83af075c58a476b878e00323aac29d053e0034262860d078d1cf62c8859d05e11a4e482849b123506960a581a48d1b029c23d868c8a7f01fc29f468d814e12d60138a5288ef21e4141894481db03b415142a788ee0192076c0ed054e052c25a868d098a003429fc9410a7d1a4647b869111f50a9e07682bf054e029a348cb8d11e91a3e094812b049503b6053847b01da029c013c58f004d188e21b88c88b670f14006454b91b22c5c4658849119d14fe1148a7888bb10340a0846081db029c23d80ec85cb166417841a580fa050c3ad846081db029c52f85d714a600440768461034a0a8a171c7a90c9e0f8447c42a7802203b423041a582961a3434984c514f20032076c11f02860402053c28d0ac603b417182a7014e14842948b03034a0b94595845d0a7e2dac03c88248a7f292c22d81d504d216e4311820888bb1174348863c88bb292c0ea85b90d1e1cf20d2c0a70b1e06940a582a705c6029c2908b0308ba03b4146856316be152c1e2800d1049117605382e3034a1a4439e41a5814e069422c43458fda092a053c53f08ba2cac1538345014e2dac17180ed051a) (ReplayFast.packedGroup 6 0xe8c3a4834e825f005401f892b025e14fc497412f807e04bc46b423389d62252097c03f002a168405b8233118625ac0de867710f218840ea8b0b129e04ba1dcc8ad1256005449285fb125d0d3e49d83cd02a2138a097c6610f3d00fe00a85a1025e00fc1a7856308f6173442080b70cf62d041fa86ad024e0194141854a869f173c1b583d505ce11e41d04317810e0224157403f807e0b6e2b189de858300243e742338b9a0dac1ea847f0741068e0d18a49159906f64b5867a835718ac1a741a384e209bc07c8456807f005409785a1091e0f1c01f816d91a617340f981d50506253c33087690a1a075c1dc871d04e900fe247803f113617340f981d50506253c33087630a1a075c1dc827501fa1f3a087c233021d00fe2b186510ac607b401f88f110be17342d183250526068c0b6837b11e2126c476848f116a25ac33d8463031e22242118316831f1eac36487a3142e05540de84e7070621820b6c4a10f5225e40c7841f093e24ec39887330f46285c51787ad0d96171c35b88610a2e054c16d82b50a76150434081ab055d00fe3d686cb0f561b240f685cd007e022c043808910d6139c2318ac9056100fe2b181ed0b9a0c940b687a3142e0c243d48979083e28bc3d686cb13f2272c0c4803f08e222ea0b6c1ed0b9a158c16088bb0ac60b0423887a1138a282c0b64471851a233c0608a4910f105b62b187a912f2063c20f87a3142e28bc3d0894913f2272c223816c85831ea44bc818f083e1e8c50b8a2f1396127c160418f831e17e429e41a38f5a1b2c3d18a17034511760c881b288af0754032441f806200bc2a043c7891e005409782f391a217340f981d50506253c33087670a1a27740eb83bb04ea050c00541f390f2292a0f6c4750c3504be2b1812f13bd06d635b8093161104460fb8110825f04bc4558929002a248c3ff883f10ee0bcc2d083250ac6193c3d487a10f561eb44fc89c512de2744365836d1236126c48281ed036a23da0f6c47b148e2d043128026836b128424f803f0d0a17e459181a383120c220b6c191171e068a01fc4a1093e0a5416086e3061205b40f681f30da206d43e3803e862f1e844a487a912f206442a0825705f202e420642c189422c8a0d1c1910a82095c1fc8137034504be17980150b420b044548921025e0a4c34387bb14222d6a097c563062e04ba1b6c4750d5a1d02097c9210c9e1e8c3d089c50f5a1b2c149812f11e90c5e23d8a470c4a1ab405b8b41160d04be34285f51416272c50b83ab062e17042e2812f021a16c218bc3ab14161fec41d88730a2a145c168865f0d720424371887d025d0bce46082c1117d04be09784a1055a246413c847515450b062b186570f42271454841a3964612c20c2c185030621e459d41858406174c27f817b12d60dac3bf4015830a177400a81a3058213fc299818302f621e43bf8b3b06d625aa160c5dd002a16442b18b6315ee15220d1c5dd002a22c2098c137026203620c2c527004d05761498932802b02dc00a84ff0a660b8c0ae84ff0b2218843e285b882bb11dc33a401582ba148c00a8933118a0304556846308f6027450d88fa802b057429185030a0218ec0f7858f0ac6005442680ff1186030455689fd08f60254051828d088a2a943e9401582ba148c0f7858f0b22158c0c280c105022ab412286570f42271400a848f08a62b444fe40158a06140400a8079014609920c2c15d03de163c2b185ad0a0614040c2801512e21db200ac41f08fe1b141608014830b01f403f807901fe25c443c82a916cd057605b853305c6231405b853305c6230c2c880b70a660b8c3e28563030a05e40ae88790cea19ec31586210c5a0a1403283a106c6068c146826908b6123c563422b938a28045838b8d0d25068e13b822b01fa002a0c2c591016e14cc17187c50ac6061410186610b5a068a171c0c1030621e20d1c0b70a6607bc2c785910ac6061410189450c5618843b682f30346195c3d089c5051a04cc34241a3830a07f43e282e301fa068a179c36d078e0c5c1798b0713bd0bce14982f286cf116c22c80f906ce0192171c7c505c6061221dc00910710eee3028b7c87732c0c52b42a788e60a9a0ebc3710c0616da00ac5010a06075c00a849b0f5d0b0631d82c108250bce26288e7120a22ac1808ae107761ea2171c20304e50b0628085030069062e4958ab1125d050600680fd08c102de0c5847b004e0e6c05b858305ed02de2bc80278582009a053c28312b1009e22b818b004e118c16485630c46235a013c457016e297c0c5839b05ea009c23080fd10f20a0c2eb84fb014e19dc31082f304dd02de160843b0cb20af415f8457004e062c23180a7016e1f3417082c90ac61644350869b0bd6235c32b87a912f211c421b82e311e902de05b852115d902de0c5839b0a5210ec32c82bf05c20044240802708c2040409d814108ea0af422b845d088a131c05b85910771152646a88d91522234a1dcc0490771131e4b580e4898b193c2f689c888e322842748902887714a422b802703160e6c2c78b5f05de0af4230811f01fa019414189450c5618841798a5485ff044c53f42e385fe1e0c4bc89cb05c50bfe3b788e9086e236a179c1cd0ed5009e01382c183160e6c2c6859908f60bda013c2c1098a029c0c5845310f2009c21d82f3098e115c1cd84630ac60bfc17b85830b3a))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c29641c58302096c0e0c973034f07140e08237034d0bce12f866a8447088c03985bc816b025c08d80b485b725d412342ab873e0e5c31c42a5917e22d445e8a63116509a635587c310f228c2067c0cf0135079600481e481d702bc12e843101d5094e09988c484570d2c493422191ee17b447d41798bd205e42994213877e0dda0f8c91b02aa224a0f6c5010c79079e43c85e5176d0796005800d0ecd06d623189a482db00540b680a7934a21e42f280a6834b1714184419784a615020b6c01502da065c4588953145225820cbc8790f8622c20c5c07d00fe1834150869a82db1a8400a41638f42252412b414181562c7209cc0c70069048e3968b8c81f7087c0b181a681ef10bc1f7408382fa0192013c1210246091a00ac02711b2009c4628083050203ec43c845301ee005208cc42f17a1020e01388d90106009c14088c48107020c01388d88107009c0418015118a03ee060862513010056013893108c611ec23f8879090211d448f88c50ac6009c47d89330c9e1e8c4e5801504ea07dc4ba8344802b009c4968015124e23ec0f189330ac6193c3d189cb142e0eac07d80f101fe046423985a08233158c32787ad0d961eac36487a912f2078c423880710fe0c942ce88af1542050409c815302320ab404e828d085104e653f86b7036a1b7c3a48139069d05062f7853b075e0f1a07dc80710fe2e0404940838b9a020c43c81410c4219da041c97101061e5c0ee89dd04ea050c07c887101f505060ea8141161619843cb413d844209c2059c1cd04dd026623d8935108219d443e86ed023a2a2a01fc00d16c1009e00a8563007e167404c816d125623a449785ed032e11ec0d2848f14121eec3df86ff15ea1b240c5876f120e130c05981e5004e04f454c8625080a2ae45d2893483cb12cc48e848f07de0fd420d809d112a0554272832f01b502ce23d89810c4a02dc33d80c107de0fd4142840508362ae405941a5832e11ec04c816d007e167400a856308b20a945a3862511ae11ec22d83f507de030459e841b0349065e04c816d125e24ac01f859d11d20054492856311f20b5c0cb81e7091e28243dd877d0a2a17040f288d683cf05b446b8015007e167404c816d032e116c07c887d03cb0304461419791f224bc47489251256118c0ae82d715e22e320b6c16d0ac616b20b6c099007e167400a8563055605b42b1864f1246238c1a5892110de111c3d187a90f421e2c4bc89c508022ac45048b8d04260ebc17e84f10e321cbc22c8a8f06b22d940f385a482db02640b680dd0f4227142a4416d8ac6005401f859d01320aac0b689df11ca25c42b1819708b6116415281ef01f22d1c3128b0707de0fd40608512832f23d432787a3142e29dc2e080c1117d05b62b18015007e167404c82ab12e205b422d8459054a03f431286210c5a19ec1418a1904d609a4327836706c61e844e28a090f1e065c005416d8ac6005401f859d01320aac4b8844702da116c22c82a503de03e45a3862507de0fd406080b30c9e106c3d487a108e208ac39f89790d020ce43b781e5120905b62ce8563088e05b40f7864f0f521cfc0f685ed03ca217c16b8b4e83db1e8c50b8a2f10ee246c47b89db14ee07c40f6846f08da2bba0b6c7e31046239c2f682db0c9e1e8c3d487a108b2285c3c5897906b216942e289c502d90b6e35689808557111c231847f10f211d423d81e30c9e0aac46887a1138a111c16d81ed1412235216dc8e5094e23d2155c64f0f4227143d489790f461e2c155886f12420d2c4718923122e1a1429e853b1412127c10982fd09e21c643978b65151d0aae3d089c50f46272c16d81ed1412239c47b82d713b60f9c0b582ab11810b6e4e588e511ea0b5c4ed83e702d622fc155c09d068907b63d18a170f5225e43d089c5145e107c0b684a711ee217c2f681e482db216c47388e111b62e3455884010936127c25083ab04261ba436f8a7f0e760c1c16881148133026415588d70b9a02dc0f6816d0b9a07b450f42ab807e026446b82f303e507b643c845301ed05b61b583a10c5619d207bc28301eb075413a409985b605b404c81ed160102660b6848f0b9a00fc2ce83bb0106116c22c836b06e20aac420862101ea03ec21d879f01ee02640328413039e2f021ddc48f10f2235c179c2390b9a0504141847682db005401f816d091e0bca0b6c48f02da173405b847b08b6116433d80830cea0fd41b586210abe03d414184f282db158c2ce85cd016e05b41dd81ed160d0eee0f685630b3a0eea238c8dd093623821ddc64f0f4227141dd416d891e17340b6847b08b611641f783f506d6106c0de8b3c82db11c4247816c88e3123c32787a1138a11e41ddca39091e193c23883bb0f5225e420f87a3142e28bc39f83b30bf2233c25088c905ae276c53b8b4f03e224ec57e84a688e3123c46383bb8b9a05040f98283047207541dd84710cc21ec223cc4750d5a0a9219cc08b010a218c1808338877317441dc447783aa19841dd879e83cb1e8c3d487a1142e1e2c4bc89c508022ac45c68213075e13c417e87190e5e2a3c5b285c503ca145a239c17d15b5075e5a383f481f714340eb800b0c0a03ea1ddc17103a608220a0c50b06e6075c1dd814088e30824330816b02e2276c3bb43b984fa08e40ea817d041104be4b58678807f04bc2e6803f07710f1e56c84dd0d6e) (q (ReplayFast.packedGroup 6 0x2401a87b1002a29cc3508200806b005453980a70e6a03cc232803481e7002c00680090e9a026421d86530f5a1b2c50d809d020203cc1568b33050211dc58e803f02aa2eba079c0990876194c3d686cb143602740d1801514e6029c39a80990876286c08986530f4600340058009002e00a40798164834709e400a8a730202078c0f58b33055e2c745d78155007e1a8c3e4867881e7272c1f0870b059e0dfc07986b90e11059650d81130066005c0494159891e25fa080c28d002a29cc05387791666002408089fd0b9a040c08f80c08203002c0048b330a42040c02f827f1439005600a8035847a00fa010c0990ca610ea00ac0990876194c3d089c513c204043d089c50bd6026433f800d001600240108059091e126c24a85450e52017400a82a9006a01bc548863b0cbe17342db85b906d6068c0ef8073023707d40df4101852602644db843a81d71614588409981d6002c00680090072008404c84a7086600fc2cc8545099e05942168a3b06a629cc17381c50e52056408d81011669046e006800b0012008435783ed1752070c5d741018012116c1f8811b02010716006800b0012059404c84a70b32008401c842d086600fc51d8a7306aa0f242a282d50f7e1b245cd84630d5626043bc41658a8a002c00680090072008404c84a7086600fc3d8816508722ebc0e18a73014e1cd423281c482cb002c00680090f6200e40108099094e10cc01f859906aa0f2413487b50e6a29cc232854d05a903ae04c84a70b32002c00680090072008421986af084209a420687b509a502660b28099175e10c4004800b001a03ac0f2874d166624dc17682e28133002c006800902ca0bbc04c854481d70024005800d02ca0bbc2a280eb01322eba177c64316a102661778a7302ca00340058009017e1aac04c8735171626443a687bb03de0b5401f40eb8d560024005800d02ca10c4398851100420bcc0758b3285df05943528201948e2cca0e2c4910d650596006800b001207140b2859b0e9a156459941658d5605920d3caf105a90596100816514e614f45994165801a002c00481c50ece1ec410082690e6a0bbc037856700422ccc26b825b0c86069c2a2816b0a260592177c64109ae2cca100c00d0016002410082690e510806006800b001207143b382c10aea1ec416b8325047a00fc10084650bd60f843a889c5132e0b5453985a109d201ba11ec47716650716005800d00120c9401c80210af6163459981c50b1a1aac2ee823d05de0e54031853e847b14b429a863b0cce08f433b443388661cba399c48310811cc632188008e5f166452246ff8bba254a262c57d0ab5105643e80b10829080626286ff0401102632484090292089a38ec39b04961a3c1f6848c8e330d742f785a48e0f219c053887e8dff0f6c031823a8387126c0e189e889e7118c35284f28da7125436982d48ab31aac4c082810cee21f4347811f0ab11bf613a826f02862b8a376c29311b11b1e44584eb11fd15ee32086370c1215ea065c411081605243db80cb07e2004424482f08d8b15c432846c18cee19d414187c88b13008c51944d58c82162433344cf899e029c26a46a7873e123234dc0c70daa29d45ce45d5926a187433d417b89fe1754299818302f61dfc1c880648d271254467466389fa2aaa2e8c5d10fca18c2330c6450d8d197e006800900161e3a32dc6450c2e1a52076c68f01d9196647e80a08bc31784319463789fa21a2200c199080100d6004803489f707dc0f040a7814e13ec45841c184b20702190c2d70ae2276c190816b155d0b3627e82cc8c6b05f4125417f90ea05fc032457b8af613f4113462d93660fea0cdc58b0335186e20b83f082db160c0b644f98c0e160c2ad410180ca13e408040f781ee186a315c17b1779188e18882c68c43060c582461b9686116a2fec8ff08f2245a27cc47b0bb613e22fdc17d037d0e4e3cd85fc84d709ac1c9867a8baf2a6c4bd88608b97096440645bf8ae215cc44e419b8336156a2dac153055916be1a2827d03ee09d22d6c155110905660ac812110a916862c0860710c9009e0138158833b06740054559822209d22abc3c1078a155a290c52104ed0f0e0ea85d10b7107460e8827480b7089c02d83c30ab100d6006800b0069089e2ae82270aad157e12e86a68a97263422d4221844223d22a4c7f7106e21bc3604035807200d4209413d827a09d229fc6390c5e087411d439d82fe14ba17bc39d05ed0e164a6838507c114f631f86a509ad14a62ef898a8a4f017c0c1887485c709743f68987048e060c0558064816f13fc2e982e30a6602dc297452196ce078228ec29f0d31144e331899284d3193413481e78d56079c4c0426984d2235a0e0c181038113ee35087c310f213ce54e895289e313fc2e544e382aa054c05044c7929a0f8a179c59b05e5131631b87870c6112ce39b8896894f0024006800b0eed08fe355823e88e7003c239405d8c92017223cc5670edd11de35687c30f9228c223ac56915b911ce4d0810688e3147456a405d8d5e0172102c0630409062e350818a8853018c214440588ca1bf2200c645147d0f1e324893e8777143440741798a0605e21d0c4fd0b5d081e15f8ba68047081c0114367810e0224158436382a213821a7c5f1032614f21a5c49b14110ce63378a9712d50c2631c8abf07b509a613488b0860f) (ReplayFast.packedGroup 6 0x5e010887d025217943eb80331102008c23185e30b8218fc3208643004e01f400a81dd048e038c00b8013008a197417a8b6e80fb00842f288790b9a220443e811f004617040924027804217943eb86430066220431f864110fa047c01184630bc61704355807d01ce0f6c00b863f161e009a00bc00d03ba2324468801714c6231a073c0210bca1f5c43c864300661734440864110fa04a408f80230b820f440738125002a07741238013008a19741918352824b18fc458827104ea0a340e388c50c8218fc09287b90f16230412985a6824b18fc32188290c821a2c09285ed12320b54487412592360b5448840e7828222c4071c25b048d01f632188810252049408f802305ee294c1a183470022004c335801500fa03460a088b080fb098407480d1028e009e4c688b0804306e4320863f03f61aac33a8677025608dc03189850556121424483970c5e087411e800d0a7e096c33588d90042009c0ad807d01c618641118248804318fc00686430c82234c00686ab0cea11fc24288290dda17ac34587bb119626444a6825b001a19d4244847f090a20a44c286770256118c1fe8a6d07f602e417c883d004202741f1816911b5008610e8249044605cc0dd861900be039c010423d8d5604ac29f8141051508de355867712d6286445841b98d5619d433b812b037107ee35586750cee04ac31d81b98cca06e403281ff0c7213bc184842d04d207ea0dcc6ab0256018c2428489072e14fc0a084d7051500ce355858d0bba08dc019863b0cce19d433b812b03fe01941cd83970f4a06e429f40338bba16343558032846f17742c686ab0c7208dc2ee858d0d5618e431d86650cea19dc27782ab02560c24032834304061e9211bca5b128d08b62c785288453120c55142278cf21a9c33b4217916e20b424d80a711890816144893c8403165456041fb8cea256c33b41e789fa1c0a0efc1df050e0a2449e81e683bf1a8c0ef41e78f922e620f2c71d0cf505ee3ca85c8800710d42e987531352000c095817a83bf19dc33c85e90f91071625d81c483bb097453041c5897a00220d1c6030c0a00220cdc6950d2e257c0a5800882cb28643558489130105063558140828709d413781430551050600688bb08c600340a081650b3606a40cd800d116e079c0068463110622e40e180bf14f60554462875d0eca26443da870b0dce1dcc21e80d909be0c940d1804111821b443a5844906fa0d741e641a38b9a180433b862f07aa28620cdc1e708c600340a0816504be28d411f84d50c7e231445c82d50f76264408088be82cb100c0b288bb118a27843df86c9164a13820b8c4cb001105a64788463146a046c44486b311d9050624781410c7e1a5434c8229053e25f40044141801a050446241658c8610920a0c1e7001a22e409bc4951175046e321859f13e104064598a6d116d03ce0ee827481d705c408d8168819f0c44062c2df069901e62ab822680ef238424a88ea80eb104c20783150889017e03a807900ee002201bc5050c7a14142e685ff0b6e033c2c2805f0e0a18cc01b88c500c225ac0de868f025206e412340378b9a17fc2c280cf0a0a16dc02f87050c6608e41168a5911d6192448489330b72019455a8a9307220da41b28829099a249c33d831d00121b1413c80eb0f421eb40cc83610fce1b2c01b826b04ce0ac40a7814d018a12ca02fc0cf0c92242449985cd0a0a17fc48f858500be040444b804301e624242e685b71266019455a838f071a20a44f68350820324cc2e685b9020219ec0fc8ab5122a26cc53d41018b9a16dc1c8806501e70f0c46c405f9212017c0798897017e040433d887910522b9a080c289118903ce46280ed80c225ac0a040cf8d5a16142ff80ed046e033c00483d30b9a18ba067c0ed047217fc2c281010a0a03cc07580cf12d104062e783d70c5d03ce07682390b0a17fc28285cd0f9216e42db862f0cfa0d841c68a1881db16142ff85cd0c61033e25b82c28133182c3048008812f1324265831503360022037c0af08562d3202ecb3713462e2a02cc6b5056a0f9201fc5970b9500e634182170d0d00ce33a852d0736251a014c4d90d2e0f1434c402180fa0414067400d8d56003200bc891125a240c0e18918801b005c0f3800c802f0a0433b8679073e10d4007801512ba019453780970409005602f8129173d003614086770cf20e7c21a886d03f61f5c03280ed0252057c5cf400b8502289c5e74009804229cc005800d001200e400b806f00b2191400a82c1013210ec27c8607094e18dc2bb87670caa1e8c4e586a1166628c4523846312da1ec2010c0090016003400b806f052600843d089c5147217ac343848f00ba151459b8a2b0e5200fc1b6876c802f026421d8015058215b40798a730cae1eb436587a1129227143d489790f46272c005800d001200e4019801700521abc0c8829304ae278408086850a82123c1fc81370bf2151449d86d9081a1ad437c82fd056a030c2538417083a1ec401f83e1169608c457e4101946e17dc1d7854281e7026421d8015058215b432a87a31666285c04c843b001a002c00480f30ece0054160856d0202170428b816b0d4228c4347887c8203040404c843b002a0024006800b0e9a0a0455680c1090e02742318a1b0f61040600580f3002a061c143895881e71de459980358502274a00ac00b001a))) (q (ReplayFast.packedGroup 6 0xf7c2f5887f04aa1a1206ac0d510a504ce2b98b1313f21ea45ad40d581aa0376006887a81ab0354026806b009e01a402580670112021406e85490ae62d6c3d487ad13f21b2c0d9824f062d037627e809d010a021c32987a90f561cfc50a80db109602ac49e85330a5e0b242b1857d169d035632987ad0d962dc41b340b7817e0362045c65113722c4a011c08b10de141401185d30a5a0b24006887b01aa01cc060846301a2279442f4073866a02dc29385d30a5a088c039838f16be1f5c0de40b7816e061206ac1a90046022c43785050ba60cd43e281328117008c0d4800d10f615cc04586a110fe022404386510f5a1b2c14982ae811714142ff85cd0b7218c42e882190475008e011858110f5008e01185630112021406e87a913f21cfc0d9818d0ac61414042808b0bfe160c2b08b3910b5008e2bc85630a0a19042a3864910f6218c011858310b5008e026804f00ce01a4035804b0a92021404586550f521eac4fc873f142a214c589833b02d60b2416b885f01aa092c1fa80230d1e16dc2dc839103f2019206ac087013a02bc06a884a800b0014270405b8aae016a0dac505026506762f784e8833725ac125809d13b20f9a03ac64900e9051e24b8146814b02941f94179802614340bc40e9868203a20ccc593161901ce27f83350ba6088c296820705d20b8403f807302f316e42de83bf06e905b6031839f0a7d0586283850900bd04ce2ff85b8806f144432688190aca00dc49640d18fae0a1c06841318a060582068c7d70306092c3eb8183091624f41f68130804f009c06887d708f619b40c181e5049604c6299817902c103462ee80c0818f003446140b98a1218f202ec9b505a900f6441800d1186017445c80c700ba22e444c800d118600f445f856d110602e42f580e3117619543d087e714f622c445b86a10c8e1d6434b829d02e102e62b6832c80bb00f445f800d1186226405388c5033204cc05388c5033217ac047856d0322220c32a87a90f4222c44bc89c5129227842a08257091e0be405c80bf116e104c0f9863b078500f601e888301a222dc05f88b102622314047805c8263191409888bb0d46067430a8617026b071428e8008826322dc10b81b50d65034601e800d1186220c09880c7918a034444c879d05aa22d43dd8a110cae2d6c06388bc8263192430386a10a3e066c45840c78bba2cba01ec00d118622e401e89e7110602fc46180a7118a06642f5808f10a61f6c40d8257031a085432987a1138a1f9c09a885907fe24ec17c86b50ab60bec0b688b2807b22dc324800d118622e405388c50332023c4418965116e17ac46188b9014e231429b889910a61f6c40d88c10bea17cc06388b3007a15dc32b87a90f421eac3d689f90e7e271450a86cb0d0e299409883330dd212c439d8155061a036c15683cb05fd031e590831502da14242ad819f116201ec10f8225018e09da0eec64912c9066633f808f136d03ae0cc80ea818b0c3c06241bb873626aa0b8c4c902e106e6354819d92be071434a40c98d960622063c0990c92011407f85090636067203cc649156e102c06480c700f1069e26e84e1070e161a0b4c6ad0e65059625582970d0d0586280805e820304042c4875282970ecc10786de82930b7452783cc824f044c1f341258a0e142404a4107864e0f8200dc01b024902a61fb812680bf02a402f40a5814a017a051c0a300bd03fe07f805e8023004408341038022040a066c0110199003e0078102828f11941b1414188d20b4c21b412789da0ff453680bf110d002e09487d708f602a40fb800a824b112c224810b056e252a080c67909162572063c0c70da9016e0a5805a81cf246458d891e813702642ad408f85262312022c3190fe100ce093820304860a2a014c275027a0782013c9cf0fae17a45db4015899218343ac400d804e1aac5238027001a00544644027802a22c404d88b4802b00542c080330d56009c31f840301ce023c01488b108ee13cc02288d100fa0b5c2f583e10ea2265c465847911a5023e0478027080618fc1ee80150b32166c01986ab03de156421e82610cd1023e01384030c7e00542cd8033020207bc2ac808f091e1a744be829f0089040645880e7004e100c31f8269002a16042b180330d56157c2798029008a01f42f588d105ae0f8446587510202265c23c890e8203233c2488ae511a5039e01380150b32231c00a85990806237413488df0b3600cc0f7855911c21244047402781ce11dc073800d04d200542cc8033004d039e13488b9011e231424a80d181c622ea065c40b0822032c0a487b707e5023e01988bd011e100c00a8599116609a446288b9116207bc04d88bb116a0b5c010408f81a200542c085990b36158c07388ed11b6227c47a834903220c04047876081cf00542cc88b3006622f435588b11302118c00a859905ae0f843a887e7020200542c088be81c707bc45840d19162026e35581651269009e46888cd11b21e9c467802188ca069a00ac6ab002a28c44c088b0802f026c02f4015804217943eb8881002e0054068802680fb1a5c0a58694808b0024267860f1311009e0108033004e005c00a85e50fae118c2e082a50d561994333843904c1009e00b80150d56199c010887d023e09843328667004e141c31e40278c7a14244b3805e802b0084019802310fa1a3c00a81610c79) (q (ReplayFast.packedGroup 6 0x22e448a800d122609ac3508a31044e1a3c0b58abc856f1a8404242ab814a06cc3778260854f054c00242a58b82256214fc0af16390a76284840084ef09dc48a42918d2e26144b142558c021a842e6895904aa1a5c50c82850c762614404427f8e0a18ca0e8c48b03a109de53e88b884d711dc45c426985220382133c2d1005509861f281150141097e18a841284bb15f427e85dd145903de247882908fa03da12dca7d0d4226ec458405b8a0a191402d406b885e01aa0c5c2e50315095614f829d001218342e6825b12fa0ef412a85ba84b7173431d85b904ab099c33b41718c8e00544af800902e21472042ca31014e10d41408959044e19cc042868f04b204420b1c7a1138a0a4c50589e10f5225e42b680bb02c6037437b819707f2030a0b1c56d0322058c328424f852626d453389e0849b02ac0f08874847f0d6c2348448831315940c481e9157908f616b85750a290486090815a82171ee438587bb129a11ac1f1810b089500e60b2803901c108ee05c805e846f140415f852c845b177c183413f869e04fa114c8e10bfa2462112c1f70fad087e245887c83a312243eb847b143211cc0e8406b85d601ac4e1417989121f5c23d81d302f1016e330805b0c21087606a839280ff01fc03d84ce825304a414482468373265c3f381b884372c8437d89ad0b0618242044219882a08a210bcb7b09a50826058820790fa19ea0c0c1810d7d080e12c824c840319ec10487d68167086c05941fd8a0e188a0fdc91d091e125455d8912806700cc29941f3855e07ac04941e591722f3c46641e18a02140c05141c5900e1fec2f687fe8383158c2fd80868377247448385b30922029c48941b9832e0ffa0d3c0d7011900ae01586b8804700ac01181a68297008c015814a803700ac011801a80b300ac02c41b38056008c5b9416f804605ba000c02b000106b60118aee833300ac1c2418d8056008c19941858056008c1d640938046024a0acc023005611d209fc0230c3d04d60118afc826700ac35d412f80561ad208dc02b12a1038601580231275037601580230dc5035e011802b0dbd035601580230dd101b6015802300d902de01186da80af008c02b40a580461b5a04cc0230d6d02360118a7e8117008c4bb408995ee11e2043c5bf15be229a042c28116d2089a021c59d069900be23180c0805b02c443e402b80560034421808710360224419802f005a022c40980af04ae0a4c4238043107602144158607150a2e0c3318b85150206ea044c00d0131021e39187ad010d00ae043802b108e00bc01687a112922a32018ca4313dd00ae413800d108600bc0158085105600c440b881b011a0294411857701122b82052c0851056010c41d80a501c220da052c827001a210c0188817010a20ac40d808d005e00ac5ad857301131e8c4f189cb02d60f8c04e8aad103d00c640d80851056010c41d8031011220cc25c83c68113010c41d8085105600c4006884300f2022c40940798b16013e18a842300f100c6413808510560234021883b0c8a0034421802b0062208c04483e10eae1cfc19b85630ae220dc27e81810c0e013c31b408d814e20bc021883b08c6119441984b90d46214433a865b0a3e04bc0048399027e13da044c04310760b2416b8781106d010e02180b7010a20ac0468089106e159c2b488230236205a044c0851056010c05b808d0c860664411856f102e080440d4043814a204c421802f0062189c41b86530a6e02242b1856b0ada208c40b881b00860702052c84301160264419408b805600b40aa808a813302144158843014a211c428828d005a210c0178098814b00bc01680a4816f206c0068843005e00c43138837011a158c2b5856d1046205c2ee8181165214d419c882705920ba433d846303350296149809993ce095a046c00d10861944044c7a912f2107a043c00d01ad02160068843005a00c4393406b8a0614040524069842e22ea033c07b0285013e29882bd0981008e01180dc807f03441fa82ed12d6092a011c6530046013c01f887f0112021c3d587ad0d921b2c157828d02b20cfa01fc293007d013e23b8852809b1aa40dc895f0c1a04d2025c13107e9008e42b8023007f1cac18b4023944a288c035806900ce013c025804d0dba1b24149887f0e0e191c32288630b6202144258023007e1a8c360403f90d6124419f40238c76008c427880b00d601a4033804f0f96012c02685c104a2214c1ff84070606216c35e803f0e2202342a44085810a021c05b408d8046013454d85650f46285c238408b944a0362011c06700d20134035804b009e008c2d8800d10f615b44cf806700d20134035804b009e008c2d88089010a003443d856d08b9008e011800d10f603540b5804d009e019c034806b009604cc2a4402381ba008c42d857701aa05ac045402381aa13f40b581a901120214011822d030a21ec04686450c9221fc43186530f521e844fc89c5035a063426285eb01321a0c3428bab091e0a3442b886701fa152a046c0230352035427e857d0aba2014305808c830b15f427e86410af6157403d808c80470c54431831106260be42be80d509fa008c1168377030a1904322855110f621fc316848f094a126c433886b08b20f6415381fd0bc1061606e831510c60be427e80d502d6022404286530f521e844fc89c50fce06b41ff818d059a) (ReplayFast.packedGroup 6 0xf7413184c70f762e3451582d503ca01d410740a58d0a17d4092400f8186031c140824100f604c4007811f01e2118c0488263014a019415f84950dca0b52052c091085205f4154820b0149003e08f800f02ee04a615f8064814b09ac08f816b08c614441ee826304aa061c03182ef01fe0acc015812f0e96029409281530f761efc3be86c915f6001205cc0c30b820304231828104ce008c0ae83dd048a091c094807b026202d405c8065057e040c00780a2826309d409e81308173091c122809104c609540fb81770286028c10582b3025e02e409241638e3e0792092c29b1416038205cc7bb129a0b6a03dc07b0262019a03ac649018202e431e82d3057e141c03280ff0516058c0518125054201d215ec29b031a1a12153c6490c7a141c05c81390d1a0494170826d05a60afc4b5863500c90a8615e82a100110a5e0a28104804707e42e08023052e030a11dc41b0c92104c59e8319047503be17180ef0051076657f875b0eaa0b8208ecaff071e2d1c0ec82e1037a207408e877a852f0b0414b408984660794006808906950a562178998844b142455541a78a4201fc170402384ce024413185c1092a0a9c01182950d121efc36481a7044a13ac105800903f2030c0f980c701820a0455487d703ee019a112c2630122125414a86890f7e1b2406182f303e607e458780c701820a045548225179d0bce2758262834f0bcc0614023854e030c13182670122170401181a705e7118c14bc0c1018d069e11984950d061ee4385835d0891008e15380228133054c0a881a68047098c1338091092a08cc2e285c304aa170404c8a210045026624a825508c6119c33d809904f2038414b81510e5a1a22153c23304ce02442fa85f3018617140ae82630122125412a85c10d0e1efc36480c70182118c0114267818e1a842e086770502030a108c4630ce20b6a026c2110c8a099c45d804d1161099e06382110fb6052c05388c104ce1e8c3d5870b0d92096c45a8a4d08ca1104247872108922b64050835f02361baa133c653018d084605382f7018e22fc17988bd0aca19443d586c90f46285c17a88c10fb608442f785f101c2035c06e8747054e145445889bd04ce22d2153c5c30b8a22c43ed809903de26f445d88b5026a0a9a108c0c7117e0bcc45e85650ca21e8c460814b05ee1eac36487a912f21e2c50b86a105ea1f6c544853b0422170c2e288b102e207bc4de88b7117601a445a8ad9080a0c1403e42118a2a1c642d382b5042204bc07042f7818e22fc17988bd0aca19443d586c9029622c40f789bd1176051c45a42f591620bcc45e80c7029607bc4de88bb116a119437042f3916222fc28880c703de1a8437f89bd117605c423188b5116e01a4329862d060a0c044f287ab06061b240a484dc809f160c02742ef888e1232008c4470021003e223800e8207111c08142eb888e0de2174c44706e90416223810485cb111c266402988be00a2171c45900510b8622d802881ff03fc01442dd88a200a2169c48100510b3622a80288587114c01440f981f200a207ec0fd00510b0623d8028857f11fc01442bd898600a2152c37100510a8625f8028853b0dcc014429186d600a20cbc997032d06ce13d84d082ff16440bf403f81a200fa0a4c383029105be2b28abc82db0e5c0b6401f803e06ca00ec01d02dd0a2e03185ae8003007c000407389fe01ca062c417018909f62448b58806f00dc04840458c92011213dc819012104ae230802880a302c4095400d801a01420ddc00d037507ee00681fa84db00341364075801a01d20aec00d02b909de006848684cb0034132426b801a22b2131c00d123909560068802849f003421f4233801a24ba113c00d04c5085e00688e8842b0034221420f801a241a0ffc00d152907e600688f883e7003444a41eb801a192a0f2c00d12550736006892483170034119412b87e20fd420b8bac814f17344ac86a1108207342e682550c02029c095828b03fe07e40c587d90a16290442e41cd8b9a1a8412a86010f8619dc3a9896b05220e443ba41a186b2113204fc3e107c6027c0d9416384fa073413a415f912e23140af892703de02445428a8305020a7c23d82c90e3a20644ff816b0f46285c28c415f83de2314013c281004d052e05380288263057c27d404980922dda08bc39f072216ea01ccb550071030e00688d6812f04c401f4091801a24ca01fc3f5007e0bb429581bc80fb02642a740558a1a0242014c8b9001a244c4d88029138a0a4c135890b00520a6c03e888d0d0e1a14505826b1216055400689130ca61eac3d68a150d921b2c15782ad041e052c0f5871b0e4a1d1c13d80550226045c27381a1079901f646680290cfe0034489826b1216034c149828100fa009c14f8487121a04444518b5b03ca1bf403387a1161e2a9c4e28217053627840b18829121e106c32480b90d36103a03ec00d122600a4135890b0fde23bc32987a10f5a27144a486cb053627844f486851416016c50d846f09b611b40f9824e80b7016c37580a1022616d202dc6f501ae030c10a8256805300a4466404b81a20bb40254029917200a44868035122900a645c802905022332014c27711722454135800d12260a942b185710aca15cc46f890f11461a843228607053a11044fb87c31462089c02d807d012e01fc08f802905410a9648a82a504ee)))) (q (q (ReplayFast.packedGroup 6 0x2c413e8065082e074400580b304ee017c2ce830f018a0f441758009058e1ecc31d840a80e301c446740878432010e028865308ee1e843d589c50d92082423182c10086233c37680e500ba2cc2021c47704120b041f583ed0912118c00981d10016017c13b859d010e07ac31e82c500860f243d087ab138a1b2404b891b123e2a4448c409781ca1372043c0cf03fa0f44175402d90fa030200cc0ef03b20fba009ca7d005a1f5c00985db01a2122424582c10906014400c80af0406021c03b8097150626ac5a382231551025e376808b8cae01ee3d089c5011501de52481d50516019c587810305d2090200cc02d00320344023c04b0fad0066016801300ee1f5c2ed817900be0acc1f5809d09060344160846300a2022402386ed0ca61e843d589c50d92233c00c89ef166101de3eb85db02f2017c008c48305820b943eb848b00ee056c0688089019a0a8c008814c80ef142c0d188090fb20dbc0e78008802729f401680d10912122c3eb82c10906118c0288013015e080c043807715060bc403d88cf0ca21bb43d089c513de236203dc34500f60a2a03bc0870cae1e8c3d0870b138a01dc376808b80ba236203bc28b085203c4146805d123e03942254013805a03443eb801307da012a009c02d01a21f5c009804b849605dc04d401380a200b424182c101a2004c3eb83eb00ee012c023c0470c920584065831900be05dc13b858501d501de04e802d00a2120c16080d1043e011c3eb846303a2050c005809700be080432982b301f61e840e089c5006200644f086cd112d006632987ab142a00643648495092e124c03b8927112e24b40aa84a301b60cbc04586268063247c07384b4802700b406884890fae00c41f682f10026026e125817d04d900c6028802d08c6120c16080d10136085402383f3012e00c204dc6530f521e843d589790fce1b2404d80e501521b1a072c491092a242204dc0e7045100c637688d10ca61e844e287e700ba00c42b888ea80631bb402e8031123e29ec484409782c218f410f87d7090607440a1800b00be09dc2c281bf0aaa154c13f82c6805b255c53e802c80e312541db402d88ee00b202ec9ef166e23fa016c02d00c219ec43e80b100ba1794038405d842a0fc2016c2190059012e32987a1138a2364022c6ed13de039c51c402d80a2018433c867b0b8200b443e85e30c4a18741648b4705e20114025809700ba1bb432987a1138a0edc4f7822c80bb01740bd4097924e175c496404b922e175c48c402d805a0fd2019c96b0502179c176804b00660fd2031c29101dd0146028810102d229f42e682630122025c057806308c60b043eb867105aa12543dc870b0186075414586fd01e2068442e409794fa0244028816904c617340f9815500c6118c36982c0811317340bc81010ce21f5c1dc8277001609b2028c23908ee098c028846305821f5c16a84950f721c2c044820f038607cc22580c3015e03c4145408984c6014416082d50f761df43eb828700c2058c0e6808915060b2428d816b15510226131805105820b543df86c9092a118c0c5405184c6014410781c303e6018451880630bca21f4337811900e302bc5e883f5175a004c076818701c901460448061150a098c149823300a21a1c16a8b8d03f60b840f280710c9226b42078b4704760fd2044c293091e1a1c131867f00c207345188051041e0b9403f81c303e602bc08c83f5042e2d1c0448029028a00241e0806310fa18945d6809b002603b40cf40638182030a028ca310f821b2c3dd877d02c6073454281f302aa0ab413c867b12c2175443e862900a202c4062804507ea085c0f282c90ace1452030c5dd01a206f401f80970cf601840318243102900c64478031112d09060d1885c80f701ec081423994fa0242101c287040508c6147826883fb0b7c0fe41b1832215bc39c8aa1036206bc19782310132139a07fc0f9046e0eec07f4237853a142c2db4193853217e40c98328846b142c07f827483db141430981ec845b123c171420b841616da109c5b70786082e148806483eb108c55941ed854a16da0bfc29105c505ee07c802882eb03fc170411b8b22046a0b1c0c303de003a0a1c1f5046a050a08dc11b04d504ae14080c1026208b408f82ee820f1644083812b01f203fc28082370a5a05fc1cd82e282571644170812b05a60afc11b8377042601941da82390bc1041e2818174819313f42bf839c80af0b4c0944027804e0a041238245016a04c2007c05703f2003c0e680c3004e031a02bc00f039a098c1198255020e058c048817b071611bc33181e500ae0574064417b801e058c0488107039a08cc0f6817b02ba082c3a889c5171a198c0f2420b8b820f8416481e703ca03265c680c90f8107b600781cd04660dec1c0838907c21d444e287890cc607940068b8d0b560a3406181c7143209ba0bdc09104c6057412a85c900ae1e343c9879102a60af43a187bb0f7e253436483e1000a0b2c0154163801e07340b180c6820f003c0e680c7020e02440b1c0350185041e063800f041e098c56781bb041e098c2e080c30182041c2318b9b0d861dc2083c99107f60e8c4a680c108c60f8408389950291015e02b817a8237158c2bc816281730acc08d402383da03fa007c5c10466170c2e28267004605740618091018e030405c800f155a02742e080c108c6) (q (ReplayFast.packedGroup 6 0x96458e8a5d048a02ac15f808280bf1eb436587a3142e016a02cc093016e13d200fc05711f624c449387a3142e24b42b283ab091e1eac36487a912f2272c403834f11b20c844758059112e011c21181b3115e0be41d781a5081a007c1558099018211bc08a821109ce0b2406f89a680b315943d686cb0f46285c0aa805900b7171429c851680b3272c50b801f005e027a029c927125a1594019891f100e242424e87a912f21e8409f81b88077002c003803300762314020c06311b100ee005800711f6249c49887a30f421f9c4e58033123e201c484849911b223141408057064223ac2c1803b04f600c4128823100e20ffc02c8111013a092a01dc8eb12121eac50a87a10fce1e8c4e5891f11f6201c0d48047112e093c0aa80bf01b20ffc01d804105f21a7c05c86ce808f09641088a5c80631e8c4e587ad0d96043441a8a1700be024c5bc82aa803b0d741e680a10de61d3a00cc70b07c61d142254007958a00cc00c8495122e00c400c84950066002c48d8ae9092a245c25284ab09521a042fa818d01aa037437587470e7614dc47887f30ca61e8c3d487ab0f5a285c4e5873f0d9600ac168835f05760c2c2b8814113b6098408a805f000e007200cc01900a600cc005804715d2071411586810942127c24d80611252194c2fc87a10f5a03844a486cb031204d403480d300b6286a034c6530f5a1b2c0c4849f094203543a7806d0f261eac364889303e2063c00285c714c5018634084a1093e17d40c680e10dd61c6c034404791e623d41108060803301ac00c88bd001600cc03188d080332ba403580530942127c247800b0d02011c45a88c10ca61e844e286810942127c2fa818d014a1c6c37586530f5a1b2c3d586c90f46272c50b87db0031011e019800b00c623542fa80e1031a002c46486530f5a1b2c3d586c90f46272c50b86490fbe011c2b888c7054e097a035c0530936241424d89010ca61e6424f84a10bea063438d86eb01c21a0424d87eb001623b4034c6530f461eac3d68a1713961b243658019808e15cc00c815302aa136c0508a1a808f1d1c1d5805f026a02340238099079a0ab416b812680a700cc48b803100a600cc00588bb119e018e1128075050221f407c8a6e80a700cc48d891700a6246407380618aca12d202bca310f86015a029c033122e2ba401988ff095e12b42fa818d0d0201b4389872b0e3600cc00588f100c2014c0318573021d018e32787a313960432030c71b0e1a14dc47f88f10fe601842b981ff00321e840ab8949032a1f72030c64f0f46285c1d5808d00bf17140f4851680930afc0bf4047813204d4273403f82ba1a1200fc5c110fa1454084801e806711dc0714019855e0204156401387460e94316401190e2082a005c0470016013400588b10026004400585dd117623140198019092a00fc45989c309fe094c57c403f918a22fc2b58a508033004c008800b0bba00cc45f88bb118a0b04030867b04a6230413c803f116601ac00c8b2500c60a34091403f918a15ac32b87a1138a023c342403d807e2362019c0110bba079c1d0800b1162004412e80130016286433d87d709160fa41f680c9007a089c024401184b60044005803311890066030841700160b0403480188067011c4da803305aa002c00988ba806324642b28030806700cc00582c100c201a402f841700332d0400c83f080bf004c019805f158901a6217829507e22864056820680c70184160800b00c6286414282e7052a0fd459e8525034d018e160820701f209c2030c2c10b9a19ec0148a1880bf0b04005848f05c203e4103828314320b9c07b403f8d262b12019c00b118a011c562800b002604dc00588c50016031c01f800b05821ac401982e105c6106c59e81d680a301a44f040478016031a014c2910052010e07f80fd034500fe00580c700162314009800b00d22b12019cb4905c5006659e8042802707bc008c8b1001729f4005896b0912004c0288a85007e0a1c14086ed002200642ec848905220b8c014807f028a068c0b3401180160a04376896b0912004c0288a85007e0064005896b0912004c02880af00660a0400883f50bc60474171848f0ca61e844e289e111b100fe037801280231224008806307e1004e53e8012803301ec329401388ee002c14086ed04f2014432987ad0d96233c2d682ac802300641f8400b94fa0044009829f001602bc01f824b022210bc080805100e2011c24182c10fae122c244866d02ee0fcc03b82df036a263c0458139002e0a5c082840d027603a2008c04701a21f5c0258a7d0016011c080866d02f2017c1f583ed013a0344160848308c6004c0288011012e022418786ed0136021c030803b03560d4a04dc917138e249a043c0370aca24643af889080c31bb432887a10f56271450a88cf13de1c5444b404792ae002e53e801300a2002c06980af085e11dc14f8aa900c204440b5804705821f5c0bb83f305920b7c0388087027226b44c780310136057c46c409b931e27bc5938418810f021c4da805c80e30a345e786ec808f002c08c80128017002c03080470016004c30d8070810f249c13d89be80e3004c00580610baa25841f883f505be0cf4125824704ca05cc0db855b03d6143a021c02915fe0b82005c013010e010c10482c100a2002c46c8097136a01c204bc1610435002e10f83ed0582) (ReplayFast.packedGroup 6 0x22940ee80c10ff2246423182570ada02ec1f0819701c20ad40974007800600cc00380c7118a04dc5624007800600cc005800704c602440fc80c3092a119416a82810f721efc38586c908960bcc07889fd027a0aa4004c12d0f7625343dc810b07c6196400c4007800600cc01e800300021734019800b050203042318007001223ec48f87211436225c04e8aad163a044413a86fd023e045c1774009958a001e00085cd0182118c14080030b4600cc0058007100e23ec48f892701ca124c24b80370ca610dc50d86e103ba1eac3d682d9013a24b436486cb155a091c020816b02de06b40c483a700e205540888259112d001e00085cd0182118c00180330016125425484a509561fcc478891711fe077448c85650ca2064c3d180dd13960032001c00b0002001c00888b109fe173400180730b1e1fd41488b5f037a18840074007800e002406340118002173400d80010b9a010c50c80f30022008450681db046a2c0a010ca1904e60754007867a802317340218a1901ea0042004c00700020024061401f8766087200dc2bf0051004602482e1001f0b4c03240078002001c46c80091189001e00388b10002194c3d089c50526173434286870bd6123c11b805502ea0b4c15f8065042628640ea8234800f00cc00580070002002446486ed119e234c46887df0ca615943d187a10f5a064c56389cb138a1b2c24f84a1024a062406e8135001b009401540098b9a010c14080c104ea0b4c15f8456800f00042e680330bfe14140f68969046e16e4148896b037a0b4c16e82cd0022084c0e981f7039e0a8c125800901460254090814c80030004019800b001e07e413180070bba007c2328091092a08cc12a815d0d0e00843dd87b90f7e0b244a6870b0f161b240f383e3047e11240a3800d00360d741af85a7025e0724070401f8002030c00080c7000e00041198091005a1eec57a811b0f7e1b2401982630bba030400f846303e6009c2758265091e00c2016c001012200cc1318007007e27a40068663041d007623284950072059450389d50033272c00c4001803a001c2ee80330016000446c86ed119200b44da8044805b079c16488cf13de11945784001803a00cc32987a1138a000449882d51235000600386530f561b243d4897913f21e8c38589cb003a17742888033001600b440388fb123e00bc232892d07c2286c164809d118a0a040608181155a04c408f88af02d603c4177844f06f60d7c1ae81b1000100b600e86530f4227143d189cb0066002c011802f05aa00b2017c0070bba00cc0058a6b0af213f40f3812b05920f8423288ba80470b54478401f8bba030416982bf00ca060c1268aac803b007446a801d118200740198931001623dc48d82930ca61e844e28a2b120a001c2ee802f008e0a8200ec01d003e008c46240318bba041a011c0310ca61e8c4e580070bba008c01d85dd05422364023c28101820b0c09e403b91b200be00385dd05020304083846305a60afc0328183155a09140cd826505920784299402383d600bc46c82c9018218ac23182d3057e008c1f18065013a0a2a018c6530f46272c00385dd03ce0b24462802f87c200bc46c401f803e00c432987a1138a2a4445f40318ca61e844e289e10ca600cc00f802d000e00742ee829315221a1405285f50ff61e8c3d686cb0f561b244e584a1093e04bc38780c108c60b4c15f8a1b07c20b3c03282cb0082078c2d8402d923226d4548401f803a001c019801f0ca61e844e2866300a1007e00f85dd03ce0b2433186530f4227143d189e11396126c1f084630182232a00fc5dd03ce0b2401986530f4622ec4e583e108c60304467401d801623ec01988f1000e0a4c32987a1138a1a444f4866311d9001e003801d001600cc13181f9039a1194048849504aa057434387bb0f721efc4a681990e161b241f187090896051c3a2401d800e031c01980070122003c119801d03ca003404881cd001600fc1ab87b904d61e2c06185a7050201840e3827501f202d4016804b0251007600380c7000e00cc005800f0466007c00e80c7041e02440e689e10f761ee43be89910f160fec17c800b03f214dc12a80c30e6e0a040f9806104d608f410b82b90b0616a42d281c70bd62f3c0338aa70ab5007e00380c7000e00cc0dd800b003b018c06140078ca6002c00388fb0066247c49389310f461ea43d587ad142e272c38589f912f21b24365801f08ca2bcc41883e107c60b44462891f028e11940188ad909d6112400e84dc8063249c48f80e5092600ec4968565013a23ac403804102b200c4457814f02aa225c12c81f48077249c023827b008200ea023c8eb100e01e444b802b02aa1d2c002404182a6044c00282b1055a1d1c10680d6807723ac403803102aa013c44b403189ce016c03e401f800e231400580070066247c00f8931006224b446c88fb124e0c843d18a1711f6249c2b283ab0f561b2456c87a912f21e2c403803b02a2055444b8061115e0694550808d01ae1c5c2f783b103960ea42d5403b8f46285c47d89270aca0eac3d586c915b21eb436587a912f2201c272805f00b2067403e403180ae007c0058007006600c413d80410f421f9c3d189cb11f62424259804711b100c648f804112622424573892711f6201c1288030803f001c4628007126200ec029800b0066007c48f40618502))) (q (ReplayFast.packedGroup 4 0x52c002800700061e8c4e583e107c60b2404e80110d42274c37f85dd002a0604144896b02da18f42c785230a020c7c12482650272005c14b8412802302f4102862a801b003c00680010296001400380030a22194c3d187a10f56272c3f386c907c2232c2488b93080a27344ca80130291003e001803500010036000800303be00d446740098002000c27e8426800b000400181df0009001e000800308c61bfa001c001014e0004350800711a20004350800708ee00043508a3108c60014000814b0dc21f7c46786530f461eac0018a1a800f28c414089eb10fa1a3c08f8130800b002c32987a10fce232400588f100021a840a5808502e2222453d88ec8007272c364883107c20034168874b0266001437884e28003001c0638007118a001c00080030b4600cc00586530f422714011816511761254232801d0309001e000800709fe000c019800b001e098c04881f9092a119416a87b90f7e1c2c364844905e60d644b480090345003e00080070e02000c2e685a30066002c00788fb123e22bc32984650f461ea43d589cb13f225e436483e1028e0b241e781e709e205ac49685630b1e064447589e3035e0cac198822f0a86007c26e400f8016000c00080070e0200cc32987a313961e844e2802313ea05944a485cd05260b5402e8a0b119e) (q (ReplayFast.packedGroup 1 0xc0618001000a1a840b840058006083c23b81bb000611dc13180010296002c0fc84650d6607cc061800100160ada001c653001e0024000800d0c8e) (ReplayFast.packedGroup 0 0xc02680008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2104452 : (runProg 6 (evenMask 217) (s2104452,get4 s2104452 0) p2104452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h25 h27 h28 h32 h44 h58 h59 h61 h62 h64 h91 h105 h120 h122 h125 h126
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u57 (R u27 (R u25 Z1220 25) 27) 57)
  have u29 := (R u57 (R u27 (R u25 Z1229 25) 27) 57)
  have u17 := (R u57 (R u27 (R u25 Z1231 25) 27) 57)
  have u9 := (R u57 (R u27 (R u25 Z1232 25) 27) 57)
  have good : Claims4 f s2104452 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),Z3930,(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17)⟩,(R u70 Z1099 70),(R (R Z2195 u44 44) u59 59),(R u120 Z2834 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4014,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u126 Z1514 126),(R u126 Z2365 126),Z3231⟩,⟨⟨(R Z627 u69 69),Z4125,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1754,(R u121 Z2522 121),Z3436⟩,⟨Z886,(R u6 Z1915 6),(R u120 Z2678 120),Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3952 u29 29),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),Z2257,(R u120 Z2890 120)⟩,⟨⟨(R (R Z442 u9 9) u26 26),Z4038,(R (R Z442 u9 9) u26 26),(R (R Z442 u9 9) u26 26)⟩,(R (R Z1581 u91 91) u96 96),Z2392,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u70 Z670 70),Z4147,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1796,Z2570,Z3578⟩,⟨Z947,Z1952,Z2697,Z3858⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,Z1309,Z2273,(R u121 Z3027 121)⟩,⟨⟨(R u27 Z493 27),(R Z4058 u26 26),(R u27 Z493 27),(R u27 Z493 27)⟩,(R u65 Z1676 65),Z2420,Z3328⟩,⟨(R u71 Z723 71),Z1829,(R (R Z2618 u49 49) u59 59),Z3658⟩,⟨Z1001,(R u71 Z2002 71),Z2753,Z3886⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3994,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2328 u105 105) u125 125),Z3097⟩,⟨⟨Z563,Z4105,Z563,Z563⟩,Z1722,(R (R Z2458 u44 44) u64 64),Z3384⟩,⟨(R u65 Z828 65),(R Z1874 u5 5),Z2646,Z3721⟩,⟨(R Z1053 u69 69),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2792 120),(R Z3912 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1105,Z2214,(R u120 Z2838 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4021,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u126 Z1526 126),(R u126 Z2372 126),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z633,Z4131,Z633,Z633⟩,Z1769,(R u121 Z2529 121),Z3445⟩,⟨Z896,(R u6 Z1924 6),Z2682,Z3801⟩⟩,⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R u71 Z1156 71),Z2261,(R u120 Z2899 120)⟩,⟨⟨Z457,Z4042,Z457,Z457⟩,(R (R Z1585 u91 91) u96 96),Z2396,(R u120 Z3298 120)⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1802,Z2583,Z3613⟩,⟨Z951,(R u7 Z1971 7),(R (R Z2725 u49 49) u61 61),Z3862⟩⟩,⟨⟨⟨Z190,Z3978,Z190,Z190⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2297 u41 41) u61 61),(R u121 Z3039 121)⟩,⟨⟨Z507,(R Z4079 u29 29),Z507,Z507⟩,Z1693,Z2425,Z3337⟩,⟨(R u71 Z730 71),Z1839,Z2629,Z3690⟩,⟨Z1008,Z2011,(R (R Z2779 u56 56) u62 62),Z3898⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3998,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1457,Z2334,(R Z3101 u122 122)⟩,⟨⟨Z575,Z4110,Z575,Z575⟩,Z1731,Z2462,Z3390⟩,⟨(R Z840 u89 89),Z1884,Z2651,Z3735⟩,⟨(R u6 Z1069 6),Z2154,(R u126 Z2797 126),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1122 7),(R Z2220 u105 105),Z2843⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4026,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2383,Z3256⟩,⟨⟨(R u6 Z648 6),Z4135,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1775,Z2541,Z3495⟩,⟨(R u27 Z907 27),(R u70 Z1940 70),(R u120 Z2686 120),Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1174 32),Z2265,(R u120 Z2907 120)⟩,⟨⟨Z466,(R (R Z4049 u26 26) u29 29),Z466,Z466⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2404,Z3317⟩,⟨⟨(R u7 Z695 7),Z4161,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1812,(R Z2591 u122 122),Z3629⟩,⟨(R Z975 u28 28),(R u7 Z1977 7),Z2733,Z3868⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3982,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u27 (R u25 Z1334 25) 27),Z2304,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z526 u91 91),(R Z4083 u29 29),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1701,Z2431,Z3353⟩,⟨(R u32 Z749 32),Z1848,Z2637,Z3707⟩,⟨Z1035,(R u120 Z2043 120),(R u120 Z2783 120),Z3902⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4002,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1477 u89 89) u125 125),Z2356,(R u126 Z3200 126)⟩,⟨⟨Z580,Z4115,Z580,Z580⟩,Z1742,Z2473,Z3417⟩,⟨Z872,Z1892,Z2661,Z3758⟩,⟨(R u6 Z1076 6),(R (R Z2166 u105 105) u122 122),Z2819,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3946,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1139 71),Z2252,Z2858⟩,⟨⟨(R u65 Z405 65),(R Z4032 u26 26),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u27 Z1552 27),Z2387,(R Z3260 u125 125)⟩,⟨⟨Z656,Z4141,Z656,Z656⟩,Z1786,(R (R Z2565 u49 49) u58 58),Z3519⟩,⟨Z928,(R u70 Z1947 70),(R u120 Z2690 120),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3966,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u120 Z1202 120),Z2269,(R u120 Z2911 120)⟩,⟨⟨Z474,(R Z4054 u26 26),Z474,Z474⟩,(R u1 Z1653 1),Z2414,Z3321⟩,⟨(R u7 Z706 7),(R Z1824 u44 44),Z2613,Z3644⟩,⟨Z988,(R u71 Z1994 71),(R Z2748 u125 125),Z3882⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3988 u29 29),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1415,(R (R Z2323 u105 105) u125 125),Z3083⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z4089 u29 29),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1710,Z2435,Z3376⟩,⟨(R Z789 u96 96),Z1852,Z2642,Z3713⟩,⟨Z1043,(R u120 Z2054 120),(R u126 Z2787 126),Z3906⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4006,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1481,Z2360,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z616,Z4120,Z616,Z616⟩,Z1746,Z2486,Z3427⟩,⟨Z878,(R Z1902 u69 69),(R u120 Z2674 120),Z3775⟩,⟨(R u70 Z1091 70),Z2188,Z2824,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1100 70),Z2201,(R u120 Z2835 120)⟩,⟨⟨Z315,(R Z4016 u26 26),Z315,Z315⟩,(R u126 Z1516 126),(R u126 Z2367 126),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4126,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1760,(R u121 Z2523 121),Z3437⟩,⟨Z889,(R u6 Z1918 6),(R u120 Z2679 120),Z3786⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3955,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),Z2258,(R u120 Z2892 120)⟩,⟨⟨Z450,Z4039,Z450,Z450⟩,(R (R Z1582 u91 91) u96 96),Z2393,(R u126 Z3293 126)⟩,⟨⟨(R u70 Z673 70),Z4148,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1798,Z2571,Z3579⟩,⟨(R Z948 u91 91),(R u7 Z1965 7),Z2700,Z3859⟩⟩,⟨⟨⟨Z187,Z3973,Z187,Z187⟩,Z1312,Z2274,(R u121 Z3028 121)⟩,⟨⟨(R Z496 u9 9),(R Z4060 u26 26),(R Z496 u9 9),(R Z496 u9 9)⟩,(R u65 Z1679 65),Z2421,Z3331⟩,⟨(R u71 Z726 71),Z1836,(R Z2619 u59 59),Z3663⟩,⟨Z1002,(R u71 Z2003 71),Z2759,Z3895⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3995,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1423 u91 91) u96 96),Z2329,Z3098⟩,⟨⟨Z566,Z4106,Z566,Z566⟩,Z1725,(R Z2459 u64 64),Z3385⟩,⟨(R u65 Z830 65),Z1880,Z2647,Z3722⟩,⟨Z1057,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u126 (R u120 Z2793 120) 126),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1110,(R Z2217 u105 105),(R u120 Z2839 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4022,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1528 u96 96),(R u126 Z2374 126),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4132,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1771,(R u121 Z2531 121),Z3456⟩,⟨Z897,(R u6 Z1925 6),Z2683,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1158,Z2262,(R u120 Z2902 120)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2398,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u70 Z679 70),Z4155,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1803,Z2586,Z3616⟩,⟨Z952,(R u7 Z1973 7),(R (R Z2726 u49 49) u61 61),Z3863⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3979,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2299 u41 41) u61 61),(R Z3050 u91 91)⟩,⟨⟨(R Z521 u91 91),(R Z4080 u29 29),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1695,Z2427,Z3339⟩,⟨(R u71 Z732 71),Z1841,Z2630,Z3691⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),Z2022,(R u120 Z2780 120),Z3899⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3999,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1462,Z2336,(R Z3104 u122 122)⟩,⟨⟨Z577,Z4112,Z577,Z577⟩,Z1733,Z2464,Z3412⟩,⟨Z845,Z1886,Z2655,Z3739⟩,⟨(R u6 Z1071 6),Z2156,Z2806,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),(R Z2222 u105 105),Z2844⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4027,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2384,Z3257⟩,⟨⟨(R u6 Z650 6),Z4137,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1778,Z2560,Z3505⟩,⟨(R u27 Z916 27),(R u70 Z1941 70),Z2687,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3963,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1186 u56 56),Z2266,(R u120 Z2908 120)⟩,⟨⟨Z468,(R Z4051 u26 26),Z468,Z468⟩,Z1640,Z2409,Z3318⟩,⟨⟨(R u7 Z701 7),Z4166,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1820 u44 44),(R Z2592 u122 122),Z3633⟩,⟨(R Z976 u28 28),(R u7 Z1978 7),Z2738,Z3875⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3983 u26 26),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u27 (R u25 Z1336 25) 27),Z2306,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z527,(R Z4084 u29 29),Z527,Z527⟩,Z1704,Z2432,Z3372⟩,⟨(R u32 Z755 32),Z1849,Z2638,Z3708⟩,⟨Z1037,(R u120 Z2045 120),(R u126 Z2784 126),Z3903⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4003,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1478 u125 125),Z2357,(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4116,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1743,Z2482,Z3420⟩,⟨Z873,Z1895,Z2662,Z3760⟩,⟨(R u6 Z1077 6),(R (R Z2167 u105 105) u122 122),Z2820,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3947 u26 26),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),Z2253,(R u120 Z2886 120)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4034 u29 29),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u27 Z1553 27),Z2388,(R Z3261 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4142,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1789,(R (R Z2566 u49 49) u58 58),Z3545⟩,⟨Z931,(R u70 Z1949 70),(R u120 Z2691 120),Z3825⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R Z1210 u96 96),Z2270,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z480 27),(R Z4055 u26 26),(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1661 u41 41) u49 49),Z2416,Z3323⟩,⟨(R u71 Z714 71),(R Z1825 u44 44),(R (R Z2615 u49 49) u59 59),Z3651⟩,⟨Z989,(R u71 Z1997 71),(R Z2750 u125 125),Z3883⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3991,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1416,(R (R Z2325 u105 105) u125 125),Z3086⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4102,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1715,Z2439,Z3378⟩,⟨(R Z791 u96 96),Z1860,Z2643,Z3716⟩,⟨Z1045,Z2059,(R u126 Z2788 126),(R Z3907 u26 26)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4009,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R Z1506 u26 26) u29 29) u62 62),(R u126 Z2361 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z619,Z4122,Z619,Z619⟩,Z1748,Z2487,Z3432⟩,⟨Z880,Z1905,Z2675,Z3776⟩,⟨(R u70 Z1093 70),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2829 u56 56),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1102 70),Z2202,(R u120 Z2836 120)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4018 u29 29),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u126 Z1517 126),(R u126 Z2369 126),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z630 u69 69),Z4127,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1763,(R u121 Z2525 121),Z3439⟩,⟨Z892,(R u6 Z1920 6),(R u120 Z2680 120),Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3956,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),Z2259,(R u120 Z2896 120)⟩,⟨⟨Z451,Z4040,Z451,Z451⟩,(R (R Z1583 u91 91) u96 96),Z2394,(R u120 Z3295 120)⟩,⟨⟨(R u70 Z674 70),Z4150,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1799,Z2573,Z3598⟩,⟨(R Z949 u91 91),(R u7 Z1967 7),(R (R Z2721 u49 49) u61 61),Z3860⟩⟩,⟨⟨⟨Z188,Z3974,Z188,Z188⟩,(R (R Z1317 u89 89) u122 122),Z2275,(R u121 Z3036 121)⟩,⟨⟨Z501,(R Z4062 u26 26),Z501,Z501⟩,(R u65 Z1682 65),Z2422,Z3333⟩,⟨(R u71 Z727 71),Z1837,Z2623,Z3670⟩,⟨Z1003,(R u71 Z2004 71),Z2760,Z3896⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3996,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1426 u91 91) u96 96),Z2330,(R Z3099 u122 122)⟩,⟨⟨Z569,Z4107,Z569,Z569⟩,Z1727,(R (R Z2460 u44 44) u64 64),Z3386⟩,⟨(R u65 Z834 65),Z1881,Z2649,Z3724⟩,⟨(R u6 Z1063 6),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 (R u120 Z2794 120) 126),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1118 7),(R Z2218 u105 105),(R u120 Z2840 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4023,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1534,Z2377,Z3247⟩,⟨⟨(R u6 Z644 6),Z4133,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1772,(R u121 Z2532 121),Z3469⟩,⟨Z898,(R u70 Z1935 70),(R u120 Z2684 120),Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3960,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,Z2263,(R u120 Z2903 120)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2399,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z686,Z4157,Z686,Z686⟩,Z1805,(R Z2588 u122 122),Z3619⟩,⟨(R Z972 u28 28),(R u7 Z1974 7),Z2727,Z3864⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3980,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1321 u122 122),(R Z2300 u61 61),Z3052⟩,⟨⟨(R Z524 u91 91),(R Z4081 u29 29),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1696,Z2429,Z3341⟩,⟨Z735,Z1846,Z2632,Z3694⟩,⟨Z1032,(R Z2034 u56 56),(R u126 (R u120 Z2781 120) 126),Z3900⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4000,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1468,Z2340,(R u126 Z3198 126)⟩,⟨⟨Z578,Z4113,Z578,Z578⟩,Z1736,Z2467,Z3413⟩,⟨Z858,Z1889,Z2656,Z3756⟩,⟨(R u6 Z1073 6),Z2161,Z2817,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1129 7),Z2250,Z2849⟩,⟨⟨(R u65 Z396 65),Z4029,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1543 32),Z2385,(R Z3258 u125 125)⟩,⟨⟨(R u6 Z651 6),Z4139,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1780,(R (R Z2562 u49 49) u58 58),Z3512⟩,⟨(R Z921 u17 17),(R u70 Z1944 70),Z2688,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u120 Z1193 120),Z2267,(R u120 Z2909 120)⟩,⟨⟨Z469,(R Z4052 u26 26),Z469,Z469⟩,(R u1 Z1644 1),Z2411,Z3319⟩,⟨(R u7 Z703 7),(R Z1821 u44 44),(R Z2593 u122 122),Z3641⟩,⟨(R Z977 u28 28),(R u71 Z1988 71),Z2745,Z3880⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3984 u26 26),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u27 Z1339 27),Z2311,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4085 u29 29),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1705,Z2433,Z3373⟩,⟨(R u32 Z758 32),Z1850,Z2640,Z3710⟩,⟨Z1039,(R u120 Z2049 120),Z2785,Z3904⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4004,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1479 u89 89) u125 125),(R u126 Z2358 126),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z610,Z4117,Z610,Z610⟩,Z1744,Z2483,Z3422⟩,⟨Z875,(R Z1900 u69 69),Z2663,Z3762⟩,⟨(R u70 Z1086 70),(R (R Z2168 u105 105) u122 122),Z2821,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3948 u26 26),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),Z2254,(R u120 Z2887 120)⟩,⟨⟨Z421,Z4036,Z421,Z421⟩,Z1575,Z2389,(R Z3263 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4144,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1794,(R Z2567 u58 58),Z3550⟩,⟨Z937,(R u70 Z1950 70),(R u120 Z2692 120),Z3830⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,Z1306,Z2271,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z481,(R Z4056 u26 26),Z481,Z481⟩,(R u65 Z1670 65),Z2418,Z3325⟩,⟨(R u71 Z717 71),Z1827,(R (R Z2616 u49 49) u59 59),Z3653⟩,⟨Z998,(R u71 Z1999 71),(R Z2751 u125 125),Z3884⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3992,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1417,(R Z2326 u125 125),Z3088⟩,⟨⟨Z556,Z4103,Z556,Z556⟩,Z1716,(R (R Z2456 u44 44) u64 64),Z3380⟩,⟨(R u65 Z821 65),Z1866,Z2644,Z3718⟩,⟨Z1048,Z2117,(R u126 (R u120 Z2790 120) 126),(R Z3908 u26 26)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4010,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1512,Z2362,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z622,Z4123,Z622,Z622⟩,Z1749,(R u121 Z2516 121),Z3433⟩,⟨Z882,(R u6 Z1909 6),Z2676,Z3778⟩,⟨(R u70 Z1095 70),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2830 u56 56),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3937,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1103 70),Z2206,(R u120 Z2837 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4020,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u126 Z1525 126),(R u126 Z2371 126),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4129,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1768,(R u121 Z2528 121),Z3443⟩,⟨Z894,(R u6 Z1921 6),Z2681,Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3957,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),Z2260,(R u120 Z2897 120)⟩,⟨⟨Z454,Z4041,Z454,Z454⟩,(R Z1584 u96 96),Z2395,Z3296⟩,⟨⟨(R u70 Z676 70),Z4152,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1800,Z2579,Z3602⟩,⟨(R Z950 u91 91),(R u7 Z1968 7),(R (R Z2722 u49 49) u61 61),Z3861⟩⟩,⟨⟨⟨Z189,Z3977,Z189,Z189⟩,(R (R Z1318 u89 89) u122 122),Z2276,(R u121 Z3037 121)⟩,⟨⟨Z504,(R Z4078 u29 29),Z504,Z504⟩,(R Z1687 u105 105),Z2424,Z3335⟩,⟨(R u71 Z729 71),Z1838,Z2625,Z3689⟩,⟨Z1004,Z2005,(R (R Z2777 u56 56) u62 62),Z3897⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3997,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1456,Z2333,(R Z3100 u122 122)⟩,⟨⟨Z574,Z4108,Z574,Z574⟩,Z1730,(R (R Z2461 u44 44) u64 64),Z3388⟩,⟨(R u65 Z837 65),Z1883,Z2650,Z3733⟩,⟨(R u6 Z1067 6),(R (R Z2143 u44 44) u58 58),(R u126 Z2796 126),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1120 7),(R Z2219 u105 105),(R u120 Z2841 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4024,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 (R u27 Z1539 27) 32),Z2382,Z3255⟩,⟨⟨(R u6 Z647 6),Z4134,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1774,Z2537,Z3491⟩,⟨Z905,(R u70 Z1938 70),(R u120 Z2685 120),Z3811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3961,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1168 32),Z2264,(R u120 Z2906 120)⟩,⟨⟨Z463,Z4047,Z463,Z463⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2401,(R u120 Z3307 120)⟩,⟨⟨(R u7 Z694 7),Z4159,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1806,(R Z2589 u122 122),Z3620⟩,⟨(R Z973 u28 28),(R u7 Z1976 7),Z2732,Z3866⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3981,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u27 (R u25 Z1333 25) 27),(R (R Z2301 u41 41) u61 61),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z525 u91 91),(R Z4082 u29 29),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1698,Z2430,Z3351⟩,⟨Z739,Z1847,Z2633,Z3696⟩,⟨Z1034,(R Z2035 u56 56),(R u120 Z2782 120),Z3901⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4001,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1476 u89 89) u125 125),Z2342,(R u126 Z3199 126)⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,Z1741,Z2472,Z3415⟩,⟨(R (R Z866 u17 17) u26 26),Z1890,Z2657,Z3757⟩,⟨(R u6 Z1074 6),(R (R Z2164 u105 105) u122 122),Z2818,Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,(R u7 Z1130 7),Z2251,Z2850⟩,⟨⟨(R u65 Z399 65),Z4031,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1544 32),Z2386,(R Z3259 u125 125)⟩,⟨⟨(R u6 Z653 6),Z4140,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1783,(R (R Z2563 u49 49) u58 58),Z3517⟩,⟨Z925,(R u70 Z1946 70),Z2689,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3965,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u120 Z1196 120),Z2268,(R u120 Z2910 120)⟩,⟨⟨Z472,(R Z4053 u26 26),Z472,Z472⟩,(R u1 Z1647 1),Z2412,Z3320⟩,⟨(R u7 Z704 7),(R Z1823 u44 44),Z2594,Z3642⟩,⟨Z979,(R u71 Z1993 71),(R Z2747 u125 125),Z3881⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3987 u29 29),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2317,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z4087 u29 29),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1707,Z2434,Z3375⟩,⟨Z761,Z1851,Z2641,Z3712⟩,⟨Z1041,(R u120 Z2051 120),Z2786,Z3905⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4005,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1480 u89 89) u125 125),Z2359,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z613,Z4118,Z613,Z613⟩,Z1745,Z2485,Z3425⟩,⟨Z876,(R Z1901 u69 69),Z2667,Z3763⟩,⟨(R u70 Z1089 70),Z2170,Z2823,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3951 u29 29),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),Z2255,(R u120 Z2888 120)⟩,⟨⟨Z434,Z4037,Z434,Z434⟩,Z1576,Z2390,(R u126 Z3291 126)⟩,⟨⟨(R u70 Z668 70),Z4146,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1795,Z2568,Z3572⟩,⟨(R Z945 u91 91),(R u70 Z1951 70),Z2693,Z3854⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,Z1307,Z2272,(R u121 Z3026 121)⟩,⟨⟨(R u27 Z484 27),(R Z4057 u26 26),(R u27 Z484 27),(R u27 Z484 27)⟩,(R u65 Z1673 65),Z2419,Z3327⟩,⟨(R u71 Z720 71),Z1828,(R Z2617 u49 49),Z3656⟩,⟨Z1000,(R u71 Z2000 71),(R Z2752 u125 125),Z3885⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3993,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1421,(R (R Z2327 u105 105) u125 125),Z3095⟩,⟨⟨Z561,Z4104,Z561,Z561⟩,Z1721,(R Z2457 u44 44),Z3382⟩,⟨(R u65 Z824 65),Z1869,Z2645,Z3719⟩,⟨(R Z1051 u69 69),Z2135,(R u120 Z2791 120),(R Z3911 u29 29)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4013,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1513,(R u126 Z2363 126),Z3211⟩,⟨⟨Z625,Z4124,Z625,Z625⟩,Z1752,(R u121 Z2519 121),Z3434⟩,⟨Z884,(R u6 Z1912 6),Z2677,Z3780⟩,⟨(R u70 Z1097 70),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2833 120),Z3929⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2104452 ok2104452)
